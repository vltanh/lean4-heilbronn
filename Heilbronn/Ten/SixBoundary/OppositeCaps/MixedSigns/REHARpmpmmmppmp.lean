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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmpmmmppm

/-! The scalar contradiction of the HA/RE route Rpmpmmmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmmppmp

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

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1216419907/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-1502771119/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-91399908207/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8684170911/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-31832902211/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-47035893063/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-1775026589/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-166477/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-254503493/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-9202438841/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-151837432159/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨189, false, (644648341571/1000000000000)⟩, ⟨158, false, (102696864283/125000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨145, false, (56496395947/125000000000)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨349, false, (811991850661/1000000000000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨123, false, (41101162263/62500000000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨89, false, (876373/1000000)⟩, ⟨17, false, (143509926/244140625)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨34, false, (51450566831/62500000000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (3395953209/15625000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨349, true, (309863469101/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (181244363277/500000000000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (644648341571/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((644648341571/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (102696864283/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((102696864283/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (23457/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((23457/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (56496395947/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((56496395947/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (184879/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((184879/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (109513/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((109513/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (811991850661/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((811991850661/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (874251/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((874251/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (218633731529/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((218633731529/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (237322598959/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((237322598959/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (823982485919/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((823982485919/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (824365705691/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((824365705691/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (2568846441/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((2568846441/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41101162263/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41101162263/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (47013/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((47013/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41101162263/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41101162263/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (876373/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((876373/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (143509926/244140625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((143509926/244140625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (162022963867/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((162022963867/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (876373/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((876373/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (2568846441/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((2568846441/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (399780443/488281250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((399780443/488281250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (23457/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((23457/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (826650356579/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((826650356579/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (2568846441/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((2568846441/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (109513/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((109513/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51450566831/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51450566831/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (234970639393/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((234970639393/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (3395953209/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-3395953209/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (125749/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-125749/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (545499/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-545499/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (309863469101/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-309863469101/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (68503604053/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-68503604053/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (15487/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-15487/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (181244363277/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-181244363277/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (340194588941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-340194588941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (556430046203/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-556430046203/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (175634294309/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-175634294309/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (11049433169/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-11049433169/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (545499/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-545499/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 4 7 9
def clause : Clause := [[(-1,[247, 89]), (-1,[479, 28]), (1,[279, 48]), (-1,[249, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 9 2 3 5 1
def clause : Clause := [[(-1,[235, 19]), (-1,[135, 29]), (1,[125, 39]), (-1,[123, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(-1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (1,[179, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 6 7 8 9
def clause : Clause := [[(-1,[678, 249]), (-1,[789, 246]), (-1,[689, 247]), (1,[679, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 7 0 2 8 9
def clause : Clause := [[(-1,[28, 479]), (1,[289, 47]), (-1,[89, 247]), (-1,[29, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 0 2 8 9
def clause : Clause := [[(-1,[28, 579]), (1,[289, 57]), (-1,[89, 257]), (-1,[29, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,2,3,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (9,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 6 0 2 8 9
def clause : Clause := [[(-1,[28, 569]), (-1,[289, 56]), (1,[89, 256]), (-1,[29, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 7 8 0 4 5 9
def clause : Clause := [[(-1,[45, 789]), (-1,[459, 78]), (-1,[59, 478]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by simpa [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [36, 34, 32], ⟨158, true, (403341/1000000)⟩⟩, ⟨.polynomial 1, [87, 77, 84, 83, 24], ⟨25, true, (215497/1000000)⟩⟩, ⟨.polynomial 2, [88, 71, 85, 83, 25], ⟨28, true, (13683/125000)⟩⟩, ⟨.polynomial 3, [65, 58, 63, 61, 12], ⟨246, true, (549/3125)⟩⟩, ⟨.polynomial 4, [44, 39, 43, 3, 7], ⟨589, true, (102129/1000000)⟩⟩, ⟨.polynomial 5, [67, 51, 63, 58, 18], ⟨146, true, (156191/1000000)⟩⟩, ⟨.polynomial 6, [65, 52, 64, 55, 19], ⟨156, true, (128407/1000000)⟩⟩, ⟨.polynomial 7, [73, 42, 63, 56, 18], ⟨139, true, (108047/500000)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (108047/500000)⟩, ⟨156, true, (128407/1000000)⟩, ⟨146, true, (156191/1000000)⟩, ⟨589, true, (102129/1000000)⟩, ⟨246, true, (549/3125)⟩, ⟨28, true, (13683/125000)⟩, ⟨25, true, (215497/1000000)⟩, ⟨158, true, (403341/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 43, 64, 50, 19], ⟨149, true, (105331/1000000)⟩⟩, ⟨.polynomial 9, [6, 52, 78, 73, 17], ⟨38, true, (108723/1000000)⟩⟩, ⟨.polynomial 10, [0, 41, 83, 53, 26], ⟨138, true, (61717/500000)⟩⟩, ⟨.polynomial 11, [90, 6, 80, 51, 30], ⟨489, true, (1327/12500)⟩⟩, ⟨.polynomial 12, [85, 40, 81, 44, 12], ⟨78, true, (140369/1000000)⟩⟩, ⟨.polynomial 13, [89, 1, 82, 52, 34], ⟨589, true, (23001/200000)⟩⟩, ⟨.polynomial 14, [80, 91, 60, 12, 72, 96, 34], ⟨236, true, (73537/500000)⟩⟩, ⟨.polynomial 15, [82, 90, 64, 99, 81, 92, 26], ⟨36, true, (12449/100000)⟩⟩]
def state1 : List Endpoint := [⟨36, true, (12449/100000)⟩, ⟨236, true, (73537/500000)⟩, ⟨589, true, (23001/200000)⟩, ⟨78, true, (140369/1000000)⟩, ⟨489, true, (1327/12500)⟩, ⟨138, true, (61717/500000)⟩, ⟨38, true, (108723/1000000)⟩, ⟨149, true, (105331/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [79, 91, 58, 100, 78, 93, 27], ⟨46, true, (96773/1000000)⟩⟩, ⟨.polynomial 17, [78, 86, 54, 14, 77, 4, 39], ⟨279, true, (40791/250000)⟩⟩, ⟨.polynomial 18, [85, 90, 67, 101, 84, 94, 29], ⟨39, true, (7763/25000)⟩⟩, ⟨.polynomial 19, [67, 79, 63, 82, 66, 80, 34], ⟨579, true, (28101/250000)⟩⟩, ⟨.polynomial 20, [52, 88, 65, 82, 9, 81, 32], ⟨137, true, (339/2500)⟩⟩, ⟨.polynomial 21, [53, 81, 49, 83, 52, 82, 33], ⟨179, true, (83127/500000)⟩⟩, ⟨.polynomial 22, [52, 82, 50, 18, 51, 83, 34], ⟨679, true, (112409/1000000)⟩⟩, ⟨.polynomial 23, [85, 71, 80, 77, 84, 72, 37], ⟨147, true, (11387/62500)⟩⟩]
def state2 : List Endpoint := [⟨147, true, (11387/62500)⟩, ⟨679, true, (112409/1000000)⟩, ⟨179, true, (83127/500000)⟩, ⟨137, true, (339/2500)⟩, ⟨579, true, (28101/250000)⟩, ⟨39, true, (7763/25000)⟩, ⟨279, true, (40791/250000)⟩, ⟨46, true, (96773/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [85, 71, 6, 78, 84, 72, 38], ⟨479, true, (103429/1000000)⟩⟩, ⟨.polynomial 25, [23, 71, 102, 91, 109, 74, 49], ⟨256, true, (73537/500000)⟩⟩, ⟨.polynomial 26, [9, 18, 96, 79, 104, 72, 50], ⟨469, true, (37189/250000)⟩⟩, ⟨.polynomial 27, [104, 19, 97, 76, 103, 73, 51], ⟨569, true, (73579/500000)⟩⟩, ⟨.polynomial 28, [91, 7, 69, 94, 89, 77, 35], ⟨257, true, (114949/1000000)⟩⟩, ⟨.polynomial 29, [26, 4, 98, 90, 112, 67, 37], ⟨47, true, (116417/1000000)⟩⟩, ⟨.polynomial 30, [16, 0, 99, 71, 106, 68, 49], ⟨479, true, (118531/1000000)⟩⟩, ⟨.polynomial 31, [28, 11, 100, 2, 114, 65, 39], ⟨57, true, (67479/500000)⟩⟩]
def state3 : List Endpoint := [⟨57, true, (67479/500000)⟩, ⟨479, true, (118531/1000000)⟩, ⟨47, true, (116417/1000000)⟩, ⟨257, true, (114949/1000000)⟩, ⟨569, true, (73579/500000)⟩, ⟨469, true, (37189/250000)⟩, ⟨256, true, (73537/500000)⟩, ⟨479, true, (103429/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [22, 65, 75, 107, 101, 78, 55], ⟨168, true, (3803/31250)⟩⟩, ⟨.polynomial 33, [23, 11, 76, 107, 14, 65, 49], ⟨137, true, (142399/1000000)⟩⟩, ⟨.polynomial 34, [102, 66, 96, 79, 100, 72, 41], ⟨278, true, (118549/1000000)⟩⟩, ⟨.polynomial 35, [19, 110, 81], ⟨13, true, (31049/100000)⟩⟩, ⟨.polynomial 36, [19, 106, 9], ⟨49, true, (338529/1000000)⟩⟩, ⟨.polynomial 37, [7, 24, 75], ⟨48, true, (174893/500000)⟩⟩, ⟨.polynomial 38, [115, 113, 31], ⟨15, true, (314407/1000000)⟩⟩, ⟨.polynomial 39, [116, 109, 11], ⟨59, true, (166579/500000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (166579/500000)⟩, ⟨15, true, (314407/1000000)⟩, ⟨48, true, (174893/500000)⟩, ⟨49, true, (338529/1000000)⟩, ⟨13, true, (31049/100000)⟩, ⟨278, true, (118549/1000000)⟩, ⟨137, true, (142399/1000000)⟩, ⟨168, true, (3803/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [8, 27, 74], ⟨58, true, (368327/1000000)⟩⟩, ⟨.polynomial 41, [112, 111, 18], ⟨79, true, (298409/1000000)⟩⟩, ⟨.polynomial 42, [29, 58, 70], ⟨79, false, (160751/250000)⟩⟩, ⟨.polynomial 43, [108, 14, 91], ⟨235, true, (300949/1000000)⟩⟩, ⟨.polynomial 44, [29, 102, 90], ⟨123, true, (166537/500000)⟩⟩, ⟨.polynomial 45, [19, 103, 38], ⟨125, true, (368481/1000000)⟩⟩, ⟨.polynomial 46, [17, 11, 80], ⟨258, true, (163249/500000)⟩⟩, ⟨.polynomial 47, [95, 91, 27], ⟨359, true, (74601/250000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (74601/250000)⟩, ⟨258, true, (163249/500000)⟩, ⟨125, true, (368481/1000000)⟩, ⟨123, true, (166537/500000)⟩, ⟨235, true, (300949/1000000)⟩, ⟨79, false, (160751/250000)⟩, ⟨79, true, (298409/1000000)⟩, ⟨58, true, (368327/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨359, true, (74601/250000)⟩, ⟨258, true, (163249/500000)⟩, ⟨125, true, (368481/1000000)⟩, ⟨123, true, (166537/500000)⟩, ⟨235, true, (300949/1000000)⟩, ⟨79, false, (160751/250000)⟩, ⟨79, true, (298409/1000000)⟩, ⟨58, true, (368327/1000000)⟩, ⟨59, true, (166579/500000)⟩, ⟨15, true, (314407/1000000)⟩, ⟨48, true, (174893/500000)⟩, ⟨49, true, (338529/1000000)⟩, ⟨13, true, (31049/100000)⟩, ⟨278, true, (118549/1000000)⟩, ⟨137, true, (142399/1000000)⟩, ⟨168, true, (3803/31250)⟩, ⟨57, true, (67479/500000)⟩, ⟨479, true, (118531/1000000)⟩, ⟨47, true, (116417/1000000)⟩, ⟨257, true, (114949/1000000)⟩, ⟨256, true, (73537/500000)⟩, ⟨147, true, (11387/62500)⟩, ⟨179, true, (83127/500000)⟩, ⟨46, true, (96773/1000000)⟩, ⟨36, true, (12449/100000)⟩, ⟨78, true, (140369/1000000)⟩, ⟨138, true, (61717/500000)⟩, ⟨38, true, (108723/1000000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨156, true, (128407/1000000)⟩, ⟨146, true, (156191/1000000)⟩, ⟨28, true, (13683/125000)⟩, ⟨25, true, (215497/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨158, false, (102696864283/125000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨349, false, (811991850661/1000000000000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨123, false, (41101162263/62500000000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨89, false, (876373/1000000)⟩, ⟨17, false, (143509926/244140625)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨34, false, (51450566831/62500000000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨349, true, (309863469101/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 26, 31, 32, 35, 37, 38, 39, 41, 42, 45, 46, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 80, 81, 82, 83, 86, 87, 88, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 116, 117, 118, 120, 123, 125, 128, 130, 131, 132, 133, 134] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [21, 65, 61], ⟨148, true, (5753/15625)⟩⟩, ⟨.polynomial 49, [62, 23, 61], ⟨189, true, (176127/500000)⟩⟩, ⟨.polynomial 50, [99, 7], ⟨27, true, (20727/200000)⟩⟩, ⟨.polynomial 51, [93, 62], ⟨289, true, (375193/1000000)⟩⟩, ⟨.polynomial 52, [16, 53], ⟨37, true, (66041/500000)⟩⟩, ⟨.polynomial 53, [4, 38], ⟨489, true, (68087/500000)⟩⟩, ⟨.polynomial 54, [15], ⟨13, true, (314407/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 87, 98, 105, 103, 11, 7], ⟨356, true, (347807/1000000)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (347807/1000000)⟩, ⟨13, true, (314407/1000000)⟩, ⟨489, true, (68087/500000)⟩, ⟨37, true, (66041/500000)⟩, ⟨289, true, (375193/1000000)⟩, ⟨27, true, (20727/200000)⟩, ⟨189, true, (176127/500000)⟩, ⟨148, true, (5753/15625)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [66, 85, 26, 3, 16, 8, 74], ⟨579, true, (149179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [66, 82, 25, 4, 19, 85, 76], ⟨478, true, (60129/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [66, 82, 103, 34, 105, 89, 78], ⟨456, true, (131727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [67, 83, 104, 35, 19, 11, 75], ⟨569, true, (15601/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [68, 84, 105, 36, 37, 83, 73], ⟨678, true, (49849/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [67, 3, 38, 31, 113, 102, 101], ⟨237, true, (63891/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [66, 43, 107, 108, 114, 18, 17], ⟨236, true, (78179/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [67, 44, 108, 109, 12, 34, 97], ⟨267, true, (65017/500000)⟩⟩]
def state7 : List Endpoint := [⟨267, true, (65017/500000)⟩, ⟨236, true, (78179/500000)⟩, ⟨237, true, (63891/500000)⟩, ⟨678, true, (49849/500000)⟩, ⟨569, true, (15601/100000)⟩, ⟨456, true, (131727/1000000)⟩, ⟨478, true, (60129/500000)⟩, ⟨579, true, (149179/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [66, 4, 107, 110, 23, 106], ⟨68, true, (152441/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [67, 5, 108, 111, 48, 18, 13], ⟨268, true, (178739/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [66, 78, 24, 43, 113, 85, 84], ⟨457, true, (101891/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [66, 96, 104, 5, 51, 115, 114], ⟨57, true, (234407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [67, 97, 105, 6, 22, 94, 88], ⟨157, true, (54859/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [68, 98, 106, 7, 41, 13, 10], ⟨567, true, (32891/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [67, 94, 105, 7, 106, 97, 50], ⟨469, true, (16747/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [67, 13, 36, 108, 121, 46, 6], ⟨67, true, (51043/500000)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (51043/500000)⟩, ⟨469, true, (16747/100000)⟩, ⟨567, true, (32891/200000)⟩, ⟨157, true, (54859/250000)⟩, ⟨57, true, (234407/1000000)⟩, ⟨457, true, (101891/1000000)⟩, ⟨268, true, (178739/1000000)⟩, ⟨68, true, (152441/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,9, true⟩, [68, 14, 37, 109, 121, 35, 114], ⟨79, true, (348419/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 1,9, true⟩, [69, 15, 38, 110, 106, 53, 23], ⟨179, true, (21501/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [67, 88, 106, 109, 115, 104, 101], ⟨346, true, (337759/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [68, 89, 107, 110, 115, 53, 96], ⟨368, true, (135407/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 45, 98, 105, 100, 58, 90], ⟨167, true, (100237/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [66, 8, 43, 102, 105, 96, 28], ⟨478, true, (30553/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [66, 21, 100, 103, 130, 62, 127], ⟨27, true, (26359/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [66, 92, 1, 52, 120, 34, 119], ⟨237, true, (38783/250000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (38783/250000)⟩, ⟨27, true, (26359/200000)⟩, ⟨478, true, (30553/250000)⟩, ⟨167, true, (100237/1000000)⟩, ⟨368, true, (135407/1000000)⟩, ⟨346, true, (337759/1000000)⟩, ⟨179, true, (21501/125000)⟩, ⟨79, true, (348419/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨237, true, (38783/250000)⟩, ⟨27, true, (26359/200000)⟩, ⟨478, true, (30553/250000)⟩, ⟨167, true, (100237/1000000)⟩, ⟨368, true, (135407/1000000)⟩, ⟨346, true, (337759/1000000)⟩, ⟨179, true, (21501/125000)⟩, ⟨79, true, (348419/1000000)⟩, ⟨67, true, (51043/500000)⟩, ⟨469, true, (16747/100000)⟩, ⟨567, true, (32891/200000)⟩, ⟨157, true, (54859/250000)⟩, ⟨57, true, (234407/1000000)⟩, ⟨457, true, (101891/1000000)⟩, ⟨268, true, (178739/1000000)⟩, ⟨68, true, (152441/1000000)⟩, ⟨267, true, (65017/500000)⟩, ⟨236, true, (78179/500000)⟩, ⟨678, true, (49849/500000)⟩, ⟨569, true, (15601/100000)⟩, ⟨579, true, (149179/1000000)⟩, ⟨13, true, (314407/1000000)⟩, ⟨489, true, (68087/500000)⟩, ⟨59, true, (166579/500000)⟩, ⟨168, true, (3803/31250)⟩, ⟨47, true, (116417/1000000)⟩, ⟨147, true, (11387/62500)⟩, ⟨46, true, (96773/1000000)⟩, ⟨38, true, (108723/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨158, false, (102696864283/125000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨89, false, (876373/1000000)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨34, false, (51450566831/62500000000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 25, 26, 40, 47, 50, 53, 55, 59, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [31, 52, 2, 26, 5, 62, 4], ⟨367, true, (133617/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [31, 53, 55, 12, 84, 22, 29], ⟨37, true, (181447/1000000)⟩⟩, ⟨.polynomial 55, [25, 52], ⟨259, true, (24851/100000)⟩⟩, ⟨.polynomial 56, [80, 53], ⟨289, true, (110319/250000)⟩⟩, ⟨.polynomial 57, [12, 22], ⟨89, true, (354317/500000)⟩⟩, ⟨.polynomial 58, [32, 83, 14], ⟨49, true, (357243/1000000)⟩⟩, ⟨.polynomial 59, [87, 84, 25], ⟨59, true, (34201/100000)⟩⟩, ⟨.polynomial 60, [87, 22, 31], ⟨18, true, (367137/1000000)⟩⟩]
def state10 : List Endpoint := [⟨18, true, (367137/1000000)⟩, ⟨59, true, (34201/100000)⟩, ⟨49, true, (357243/1000000)⟩, ⟨89, true, (354317/500000)⟩, ⟨289, true, (110319/250000)⟩, ⟨259, true, (24851/100000)⟩, ⟨37, true, (181447/1000000)⟩, ⟨367, true, (133617/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [8, 81, 74], ⟨234, true, (85283/250000)⟩⟩, ⟨.polynomial 62, [26, 80, 71], ⟨123, true, (171179/500000)⟩⟩, ⟨.polynomial 63, [81, 26, 13], ⟨127, true, (323271/1000000)⟩⟩, ⟨.polynomial 64, [82, 25, 35], ⟨128, true, (78687/200000)⟩⟩, ⟨.polynomial 65, [75, 11, 22], ⟨356, true, (12221/31250)⟩⟩, ⟨.polynomial 66, [76, 73, 33], ⟨359, true, (335179/1000000)⟩⟩, ⟨.polynomial 67, [24, 68, 32], ⟨568, true, (357153/1000000)⟩⟩, ⟨.polynomial 68, [67, 21, 66], ⟨189, true, (44751/125000)⟩⟩]
def state11 : List Endpoint := [⟨189, true, (44751/125000)⟩, ⟨568, true, (357153/1000000)⟩, ⟨359, true, (335179/1000000)⟩, ⟨356, true, (12221/31250)⟩, ⟨128, true, (78687/200000)⟩, ⟨127, true, (323271/1000000)⟩, ⟨123, true, (171179/500000)⟩, ⟨234, true, (85283/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [103, 9, 100, 99, 62], ⟨25, true, (111293/500000)⟩⟩, ⟨.polynomial 2, [104, 12, 101, 45, 63], ⟨28, true, (116417/1000000)⟩⟩, ⟨.polynomial 7, [8, 73, 88, 82, 55], ⟨139, true, (111621/500000)⟩⟩, ⟨.polynomial 9, [1, 78, 14, 95, 53], ⟨38, true, (112497/1000000)⟩⟩, ⟨.polynomial 12, [12, 71, 15, 72, 49], ⟨78, true, (31039/200000)⟩⟩, ⟨.polynomial 69, [97, 5, 9, 80, 55], ⟨138, true, (163587/1000000)⟩⟩, ⟨.polynomial 13, [15, 44, 17, 78, 67], ⟨589, true, (1099/8000)⟩⟩, ⟨.polynomial 14, [13, 104, 85, 6, 94, 106, 67], ⟨236, true, (39259/250000)⟩⟩]
def state12 : List Endpoint := [⟨236, true, (39259/250000)⟩, ⟨589, true, (1099/8000)⟩, ⟨138, true, (163587/1000000)⟩, ⟨78, true, (31039/200000)⟩, ⟨38, true, (112497/1000000)⟩, ⟨139, true, (111621/500000)⟩, ⟨28, true, (116417/1000000)⟩, ⟨25, true, (111293/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [88, 102, 86, 17, 11, 103, 70], ⟨156, true, (143843/1000000)⟩⟩, ⟨.polynomial 20, [77, 16, 86, 99, 3, 98, 63], ⟨137, true, (30013/200000)⟩⟩, ⟨.polynomial 21, [78, 98, 77, 100, 10, 99, 64], ⟨179, true, (177427/1000000)⟩⟩, ⟨.polynomial 71, [110, 98, 14, 113, 108, 17, 64], ⟨36, true, (144281/1000000)⟩⟩, ⟨.polynomial 72, [53, 14, 35, 96, 22, 91, 76], ⟨479, true, (131733/1000000)⟩⟩, ⟨.polynomial 23, [103, 92, 18, 97, 102, 93, 68], ⟨147, true, (47371/250000)⟩⟩, ⟨.polynomial 27, [111, 11, 108, 94, 23, 92, 77], ⟨569, true, (3927/25000)⟩⟩, ⟨.polynomial 28, [106, 5, 44, 21, 104, 95, 64], ⟨257, true, (32019/250000)⟩⟩]
def state13 : List Endpoint := [⟨257, true, (32019/250000)⟩, ⟨569, true, (3927/25000)⟩, ⟨147, true, (47371/250000)⟩, ⟨479, true, (131733/1000000)⟩, ⟨36, true, (144281/1000000)⟩, ⟨179, true, (177427/1000000)⟩, ⟨137, true, (30013/200000)⟩, ⟨156, true, (143843/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨257, true, (32019/250000)⟩, ⟨569, true, (3927/25000)⟩, ⟨147, true, (47371/250000)⟩, ⟨479, true, (131733/1000000)⟩, ⟨36, true, (144281/1000000)⟩, ⟨179, true, (177427/1000000)⟩, ⟨156, true, (143843/1000000)⟩, ⟨236, true, (39259/250000)⟩, ⟨589, true, (1099/8000)⟩, ⟨138, true, (163587/1000000)⟩, ⟨78, true, (31039/200000)⟩, ⟨38, true, (112497/1000000)⟩, ⟨28, true, (116417/1000000)⟩, ⟨25, true, (111293/500000)⟩, ⟨568, true, (357153/1000000)⟩, ⟨359, true, (335179/1000000)⟩, ⟨356, true, (12221/31250)⟩, ⟨127, true, (323271/1000000)⟩, ⟨123, true, (171179/500000)⟩, ⟨234, true, (85283/250000)⟩, ⟨59, true, (34201/100000)⟩, ⟨89, true, (354317/500000)⟩, ⟨289, true, (110319/250000)⟩, ⟨259, true, (24851/100000)⟩, ⟨37, true, (181447/1000000)⟩, ⟨237, true, (38783/250000)⟩, ⟨27, true, (26359/200000)⟩, ⟨478, true, (30553/250000)⟩, ⟨167, true, (100237/1000000)⟩, ⟨57, true, (234407/1000000)⟩, ⟨457, true, (101891/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨158, false, (102696864283/125000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨89, false, (876373/1000000)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨34, false, (51450566831/62500000000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 21, 22, 23, 25, 27, 28, 29, 30, 32, 33, 34, 35, 44, 45, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [57, 7, 72, 16, 23, 64, 39], ⟨369, true, (89053/500000)⟩⟩, ⟨.polynomial 29, [13, 4, 22, 76, 85, 28, 37], ⟨47, true, (65941/500000)⟩⟩, ⟨.polynomial 30, [10, 0, 23, 32, 22, 29, 47], ⟨479, true, (30151/200000)⟩⟩, ⟨.polynomial 74, [15, 4, 25, 84, 87, 17, 46], ⟨256, true, (45349/250000)⟩⟩, ⟨.polynomial 32, [15, 59, 65, 84, 25, 68, 52], ⟨168, true, (123767/1000000)⟩⟩, ⟨.polynomial 34, [24, 59, 81, 68, 23, 32, 40], ⟨278, true, (71669/500000)⟩⟩, ⟨.polynomial 35, [10, 86, 70], ⟨13, true, (330281/1000000)⟩⟩, ⟨.polynomial 75, [11, 85, 6], ⟨39, true, (415387/1000000)⟩⟩]
def state14 : List Endpoint := [⟨39, true, (415387/1000000)⟩, ⟨13, true, (330281/1000000)⟩, ⟨278, true, (71669/500000)⟩, ⟨168, true, (123767/1000000)⟩, ⟨256, true, (45349/250000)⟩, ⟨479, true, (30151/200000)⟩, ⟨47, true, (65941/500000)⟩, ⟨369, true, (89053/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [6, 18, 35], ⟨48, true, (409289/1000000)⟩⟩, ⟨.polynomial 39, [90, 87, 10], ⟨59, true, (8577/25000)⟩⟩, ⟨.polynomial 40, [39, 20, 66], ⟨58, true, (241301/500000)⟩⟩, ⟨.polynomial 43, [36, 11, 76], ⟨235, true, (23513/62500)⟩⟩, ⟨.polynomial 44, [19, 85, 76], ⟨123, true, (85759/250000)⟩⟩, ⟨.polynomial 46, [13, 7, 69], ⟨258, true, (182207/500000)⟩⟩, ⟨.polynomial 76, [82, 76, 11], ⟨349, true, (67351/200000)⟩⟩, ⟨.polynomial 48, [17, 42, 69], ⟨148, true, (50587/125000)⟩⟩]
def state15 : List Endpoint := [⟨148, true, (50587/125000)⟩, ⟨349, true, (67351/200000)⟩, ⟨258, true, (182207/500000)⟩, ⟨123, true, (85759/250000)⟩, ⟨235, true, (23513/62500)⟩, ⟨58, true, (241301/500000)⟩, ⟨59, true, (8577/25000)⟩, ⟨48, true, (409289/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 49, [70, 21, 69], ⟨189, true, (363427/1000000)⟩⟩, ⟨.polynomial 53, [1, 48], ⟨489, true, (74837/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [69, 86, 16, 42, 8, 33, 76], ⟨579, true, (3201/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [69, 84, 48, 43, 10, 86, 78], ⟨478, true, (63287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [69, 84, 100, 24, 102, 90, 80], ⟨456, true, (65891/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [70, 85, 101, 25, 11, 36, 78], ⟨569, true, (81307/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [71, 86, 102, 26, 32, 85, 76], ⟨678, true, (20359/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [69, 29, 103, 104, 110, 11, 10], ⟨236, true, (16841/100000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (16841/100000)⟩, ⟨678, true, (20359/200000)⟩, ⟨569, true, (81307/500000)⟩, ⟨456, true, (65891/500000)⟩, ⟨478, true, (63287/500000)⟩, ⟨579, true, (3201/20000)⟩, ⟨489, true, (74837/500000)⟩, ⟨189, true, (363427/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [70, 30, 104, 105, 50, 24, 41], ⟨267, true, (156493/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [69, 3, 103, 106, 14, 46], ⟨68, true, (8547/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [70, 4, 104, 107, 38, 12, 48], ⟨268, true, (9931/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [69, 95, 102, 52, 40, 110, 109], ⟨57, true, (235409/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [70, 96, 103, 53, 24, 44, 7], ⟨567, true, (175467/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [67, 85, 23, 29, 114, 110, 3], ⟨67, true, (52557/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [67, 85, 101, 103, 49, 99, 15], ⟨346, true, (5922/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [68, 86, 102, 104, 108, 40, 92], ⟨368, true, (71637/500000)⟩⟩]
def state17 : List Endpoint := [⟨368, true, (71637/500000)⟩, ⟨346, true, (5922/15625)⟩, ⟨67, true, (52557/500000)⟩, ⟨567, true, (175467/1000000)⟩, ⟨57, true, (235409/1000000)⟩, ⟨268, true, (9931/50000)⟩, ⟨68, true, (8547/50000)⟩, ⟨267, true, (156493/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨368, true, (71637/500000)⟩, ⟨346, true, (5922/15625)⟩, ⟨67, true, (52557/500000)⟩, ⟨567, true, (175467/1000000)⟩, ⟨57, true, (235409/1000000)⟩, ⟨268, true, (9931/50000)⟩, ⟨68, true, (8547/50000)⟩, ⟨267, true, (156493/1000000)⟩, ⟨236, true, (16841/100000)⟩, ⟨678, true, (20359/200000)⟩, ⟨569, true, (81307/500000)⟩, ⟨478, true, (63287/500000)⟩, ⟨579, true, (3201/20000)⟩, ⟨489, true, (74837/500000)⟩, ⟨189, true, (363427/1000000)⟩, ⟨123, true, (85759/250000)⟩, ⟨59, true, (8577/25000)⟩, ⟨39, true, (415387/1000000)⟩, ⟨13, true, (330281/1000000)⟩, ⟨168, true, (123767/1000000)⟩, ⟨479, true, (30151/200000)⟩, ⟨147, true, (47371/250000)⟩, ⟨179, true, (177427/1000000)⟩, ⟨38, true, (112497/1000000)⟩, ⟨25, true, (111293/500000)⟩, ⟨234, true, (85283/250000)⟩, ⟨89, true, (354317/500000)⟩, ⟨167, true, (100237/1000000)⟩, ⟨457, true, (101891/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨158, false, (102696864283/125000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨89, false, (876373/1000000)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨34, false, (51450566831/62500000000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 19, 22, 24, 25, 27, 29, 34, 37, 43, 45, 51, 53, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [32, 12, 60, 63, 84, 24, 81], ⟨27, true, (132687/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [32, 53, 12, 22, 26, 16, 75], ⟨237, true, (33181/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [33, 54, 13, 23, 3, 64, 2], ⟨367, true, (70563/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [32, 54, 25, 55, 21, 26, 20], ⟨37, true, (187611/1000000)⟩⟩, ⟨.polynomial 55, [20, 54], ⟨259, true, (255911/1000000)⟩⟩, ⟨.polynomial 56, [31, 55], ⟨289, true, (22529/50000)⟩⟩, ⟨.polynomial 57, [8, 15], ⟨89, true, (713759/1000000)⟩⟩, ⟨.polynomial 59, [85, 82, 17], ⟨59, true, (174307/500000)⟩⟩]
def state18 : List Endpoint := [⟨59, true, (174307/500000)⟩, ⟨89, true, (713759/1000000)⟩, ⟨289, true, (22529/50000)⟩, ⟨259, true, (255911/1000000)⟩, ⟨37, true, (187611/1000000)⟩, ⟨367, true, (70563/500000)⟩, ⟨237, true, (33181/200000)⟩, ⟨27, true, (132687/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 60, [85, 14, 27], ⟨18, true, (387707/1000000)⟩⟩, ⟨.polynomial 61, [7, 81, 75], ⟨234, true, (70381/200000)⟩⟩, ⟨.polynomial 62, [18, 80, 72], ⟨123, true, (35441/100000)⟩⟩, ⟨.polynomial 63, [81, 18, 38], ⟨127, true, (34973/100000)⟩⟩, ⟨.polynomial 64, [82, 17, 31], ⟨128, true, (415387/1000000)⟩⟩, ⟨.polynomial 65, [76, 10, 16], ⟨356, true, (409593/1000000)⟩⟩, ⟨.polynomial 66, [77, 74, 26], ⟨359, true, (6921/20000)⟩⟩, ⟨.polynomial 67, [18, 69, 24], ⟨568, true, (185131/500000)⟩⟩]
def state19 : List Endpoint := [⟨568, true, (185131/500000)⟩, ⟨359, true, (6921/20000)⟩, ⟨356, true, (409593/1000000)⟩, ⟨128, true, (415387/1000000)⟩, ⟨127, true, (34973/100000)⟩, ⟨123, true, (35441/100000)⟩, ⟨234, true, (70381/200000)⟩, ⟨18, true, (387707/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 1, [100, 8, 97, 96, 62], ⟨25, true, (223329/1000000)⟩⟩, ⟨.polynomial 2, [101, 10, 98, 40, 63], ⟨28, true, (118267/1000000)⟩⟩, ⟨.polynomial 9, [0, 77, 11, 92, 52], ⟨38, true, (113633/1000000)⟩⟩, ⟨.polynomial 12, [10, 70, 12, 71, 48], ⟨78, true, (79451/500000)⟩⟩, ⟨.polynomial 69, [94, 34, 7, 79, 54], ⟨138, true, (171167/1000000)⟩⟩, ⟨.polynomial 13, [13, 34, 14, 77, 66], ⟨589, true, (144803/1000000)⟩⟩, ⟨.polynomial 70, [86, 97, 84, 14, 8, 98, 68], ⟨156, true, (146669/1000000)⟩⟩, ⟨.polynomial 21, [75, 94, 74, 96, 37, 95, 61], ⟨179, true, (89097/500000)⟩⟩]
def state20 : List Endpoint := [⟨179, true, (89097/500000)⟩, ⟨156, true, (146669/1000000)⟩, ⟨589, true, (144803/1000000)⟩, ⟨138, true, (171167/1000000)⟩, ⟨78, true, (79451/500000)⟩, ⟨38, true, (113633/1000000)⟩, ⟨28, true, (118267/1000000)⟩, ⟨25, true, (223329/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 71, [104, 94, 10, 107, 102, 13, 61], ⟨36, true, (14773/100000)⟩⟩, ⟨.polynomial 77, [92, 13, 83, 23, 89, 97, 58], ⟨257, true, (65727/500000)⟩⟩, ⟨.polynomial 23, [99, 89, 14, 93, 98, 90, 65], ⟨147, true, (96921/500000)⟩⟩, ⟨.polynomial 73, [82, 35, 96, 13, 22, 89, 64], ⟨369, true, (46623/250000)⟩⟩, ⟨.polynomial 29, [10, 48, 21, 100, 109, 39, 62], ⟨47, true, (13667/100000)⟩⟩, ⟨.polynomial 30, [7, 0, 22, 57, 21, 40, 72], ⟨479, true, (38979/250000)⟩⟩, ⟨.polynomial 74, [12, 40, 24, 108, 111, 14, 71], ⟨256, true, (37527/200000)⟩⟩, ⟨.polynomial 32, [12, 84, 90, 108, 24, 93, 77], ⟨168, true, (124471/1000000)⟩⟩]
def state21 : List Endpoint := [⟨168, true, (124471/1000000)⟩, ⟨256, true, (37527/200000)⟩, ⟨479, true, (38979/250000)⟩, ⟨47, true, (13667/100000)⟩, ⟨369, true, (46623/250000)⟩, ⟨147, true, (96921/500000)⟩, ⟨257, true, (65727/500000)⟩, ⟨36, true, (14773/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 34, [22, 84, 105, 93, 21, 43, 65], ⟨278, true, (147937/1000000)⟩⟩, ⟨.polynomial 35, [8, 110, 95], ⟨13, true, (33373/100000)⟩⟩, ⟨.polynomial 75, [9, 109, 6], ⟨39, true, (213611/500000)⟩⟩, ⟨.polynomial 37, [6, 15, 46], ⟨48, true, (211073/500000)⟩⟩, ⟨.polynomial 40, [40, 16, 90], ⟨58, true, (487311/1000000)⟩⟩, ⟨.polynomial 43, [35, 11, 100], ⟨235, true, (390359/1000000)⟩⟩, ⟨.polynomial 45, [7, 108, 15], ⟨125, true, (53413/125000)⟩⟩, ⟨.polynomial 46, [13, 6, 93], ⟨258, true, (372391/1000000)⟩⟩]
def state22 : List Endpoint := [⟨258, true, (372391/1000000)⟩, ⟨125, true, (53413/125000)⟩, ⟨235, true, (390359/1000000)⟩, ⟨58, true, (487311/1000000)⟩, ⟨48, true, (211073/500000)⟩, ⟨39, true, (213611/500000)⟩, ⟨13, true, (33373/100000)⟩, ⟨278, true, (147937/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨258, true, (372391/1000000)⟩, ⟨125, true, (53413/125000)⟩, ⟨235, true, (390359/1000000)⟩, ⟨58, true, (487311/1000000)⟩, ⟨48, true, (211073/500000)⟩, ⟨39, true, (213611/500000)⟩, ⟨13, true, (33373/100000)⟩, ⟨278, true, (147937/1000000)⟩, ⟨168, true, (124471/1000000)⟩, ⟨256, true, (37527/200000)⟩, ⟨479, true, (38979/250000)⟩, ⟨47, true, (13667/100000)⟩, ⟨147, true, (96921/500000)⟩, ⟨257, true, (65727/500000)⟩, ⟨36, true, (14773/100000)⟩, ⟨179, true, (89097/500000)⟩, ⟨156, true, (146669/1000000)⟩, ⟨138, true, (171167/1000000)⟩, ⟨78, true, (79451/500000)⟩, ⟨38, true, (113633/1000000)⟩, ⟨28, true, (118267/1000000)⟩, ⟨25, true, (223329/1000000)⟩, ⟨359, true, (6921/20000)⟩, ⟨356, true, (409593/1000000)⟩, ⟨127, true, (34973/100000)⟩, ⟨123, true, (35441/100000)⟩, ⟨234, true, (70381/200000)⟩, ⟨59, true, (174307/500000)⟩, ⟨89, true, (713759/1000000)⟩, ⟨289, true, (22529/50000)⟩, ⟨37, true, (187611/1000000)⟩, ⟨237, true, (33181/200000)⟩, ⟨27, true, (132687/1000000)⟩, ⟨57, true, (235409/1000000)⟩, ⟨478, true, (63287/500000)⟩, ⟨167, true, (100237/1000000)⟩, ⟨457, true, (101891/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨158, false, (102696864283/125000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨89, false, (876373/1000000)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨34, false, (51450566831/62500000000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 32, 33, 34, 36, 38, 39, 44, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 48, [12, 34, 60], ⟨148, true, (51677/125000)⟩⟩, ⟨.polynomial 49, [61, 16, 60], ⟨189, true, (182097/500000)⟩⟩, ⟨.polynomial 53, [1, 39], ⟨489, true, (152899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [60, 77, 14, 33, 30, 25, 67], ⟨579, true, (10243/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [60, 75, 37, 34, 8, 77, 69], ⟨478, true, (127939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [60, 75, 90, 19, 92, 80, 71], ⟨456, true, (8237/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [61, 76, 91, 20, 33, 28, 69], ⟨569, true, (82467/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [62, 77, 92, 21, 25, 76, 67], ⟨678, true, (102319/1000000)⟩⟩]
def state23 : List Endpoint := [⟨678, true, (102319/1000000)⟩, ⟨569, true, (82467/500000)⟩, ⟨456, true, (8237/62500)⟩, ⟨478, true, (127939/1000000)⟩, ⟨579, true, (10243/62500)⟩, ⟨489, true, (152899/1000000)⟩, ⟨189, true, (182097/500000)⟩, ⟨148, true, (51677/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [60, 24, 93, 94, 100, 10, 33], ⟨236, true, (8601/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [61, 25, 94, 95, 41, 22, 33], ⟨267, true, (162597/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [60, 3, 93, 96, 13, 38], ⟨68, true, (172351/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [61, 4, 94, 97, 31, 11, 40], ⟨268, true, (202419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [60, 86, 92, 43, 33, 100, 99], ⟨57, true, (117757/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [61, 87, 93, 44, 14, 85, 79], ⟨157, true, (45551/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [62, 88, 94, 45, 23, 37, 8], ⟨567, true, (7159/40000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [59, 77, 22, 28, 105, 101, 4], ⟨67, true, (105659/1000000)⟩⟩]
def state24 : List Endpoint := [⟨67, true, (105659/1000000)⟩, ⟨567, true, (7159/40000)⟩, ⟨157, true, (45551/200000)⟩, ⟨57, true, (117757/500000)⟩, ⟨268, true, (202419/1000000)⟩, ⟨68, true, (172351/1000000)⟩, ⟨267, true, (162597/1000000)⟩, ⟨236, true, (8601/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [59, 77, 92, 94, 98, 33, 83], ⟨368, true, (144759/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [57, 13, 85, 88, 109, 38, 106], ⟨27, true, (6639/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [57, 78, 13, 30, 44, 43, 100], ⟨237, true, (169633/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [57, 79, 81, 5, 42, 89, 2], ⟨367, true, (28637/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [57, 79, 35, 80, 26, 39, 25], ⟨37, true, (61/320)⟩⟩, ⟨.polynomial 55, [48, 79], ⟨259, true, (260039/1000000)⟩⟩, ⟨.polynomial 56, [50, 80], ⟨289, true, (453839/1000000)⟩⟩, ⟨.polynomial 57, [7, 15], ⟨89, true, (178707/250000)⟩⟩]
def state25 : List Endpoint := [⟨89, true, (178707/250000)⟩, ⟨289, true, (453839/1000000)⟩, ⟨259, true, (260039/1000000)⟩, ⟨37, true, (61/320)⟩, ⟨367, true, (28637/200000)⟩, ⟨237, true, (169633/1000000)⟩, ⟨27, true, (6639/50000)⟩, ⟨368, true, (144759/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨89, true, (178707/250000)⟩, ⟨289, true, (453839/1000000)⟩, ⟨259, true, (260039/1000000)⟩, ⟨37, true, (61/320)⟩, ⟨367, true, (28637/200000)⟩, ⟨237, true, (169633/1000000)⟩, ⟨27, true, (6639/50000)⟩, ⟨567, true, (7159/40000)⟩, ⟨57, true, (117757/500000)⟩, ⟨268, true, (202419/1000000)⟩, ⟨68, true, (172351/1000000)⟩, ⟨267, true, (162597/1000000)⟩, ⟨236, true, (8601/50000)⟩, ⟨678, true, (102319/1000000)⟩, ⟨569, true, (82467/500000)⟩, ⟨478, true, (127939/1000000)⟩, ⟨579, true, (10243/62500)⟩, ⟨489, true, (152899/1000000)⟩, ⟨189, true, (182097/500000)⟩, ⟨168, true, (124471/1000000)⟩, ⟨479, true, (38979/250000)⟩, ⟨38, true, (113633/1000000)⟩, ⟨167, true, (100237/1000000)⟩, ⟨457, true, (101891/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨158, false, (102696864283/125000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨89, false, (876373/1000000)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨34, false, (51450566831/62500000000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 32, 34, 43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 59, [73, 70, 14], ⟨59, true, (175467/500000)⟩⟩, ⟨.polynomial 60, [73, 11, 20], ⟨18, true, (194911/500000)⟩⟩, ⟨.polynomial 61, [7, 69, 63], ⟨234, true, (355633/1000000)⟩⟩, ⟨.polynomial 62, [15, 68, 60], ⟨123, true, (17901/50000)⟩⟩, ⟨.polynomial 63, [69, 15, 26], ⟨127, true, (177917/500000)⟩⟩, ⟨.polynomial 64, [70, 14, 24], ⟨128, true, (41989/100000)⟩⟩, ⟨.polynomial 65, [64, 10, 13], ⟨356, true, (10379/25000)⟩⟩, ⟨.polynomial 66, [65, 62, 23], ⟨359, true, (5467/15625)⟩⟩]
def state26 : List Endpoint := [⟨359, true, (5467/15625)⟩, ⟨356, true, (10379/25000)⟩, ⟨128, true, (41989/100000)⟩, ⟨127, true, (177917/500000)⟩, ⟨123, true, (17901/50000)⟩, ⟨234, true, (355633/1000000)⟩, ⟨18, true, (194911/500000)⟩, ⟨59, true, (175467/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 67, [15, 57, 21], ⟨568, true, (187147/500000)⟩⟩, ⟨.polynomial 1, [88, 8, 85, 84, 50], ⟨25, true, (22359/100000)⟩⟩, ⟨.polynomial 2, [89, 10, 86, 31, 51], ⟨28, true, (118771/1000000)⟩⟩, ⟨.polynomial 9, [0, 65, 11, 80, 40], ⟨38, true, (113907/1000000)⟩⟩, ⟨.polynomial 12, [10, 58, 12, 59, 36], ⟨78, true, (79681/500000)⟩⟩, ⟨.polynomial 69, [82, 31, 7, 67, 42], ⟨138, true, (34537/200000)⟩⟩, ⟨.polynomial 13, [13, 31, 14, 65, 54], ⟨589, true, (146731/1000000)⟩⟩, ⟨.polynomial 70, [74, 85, 72, 14, 8, 86, 56], ⟨156, true, (147557/1000000)⟩⟩]
def state27 : List Endpoint := [⟨156, true, (147557/1000000)⟩, ⟨589, true, (146731/1000000)⟩, ⟨138, true, (34537/200000)⟩, ⟨78, true, (79681/500000)⟩, ⟨38, true, (113907/1000000)⟩, ⟨28, true, (118771/1000000)⟩, ⟨25, true, (22359/100000)⟩, ⟨568, true, (187147/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 21, [63, 82, 62, 84, 34, 83, 49], ⟨179, true, (89151/500000)⟩⟩, ⟨.polynomial 71, [92, 82, 10, 95, 90, 13, 49], ⟨36, true, (29753/200000)⟩⟩, ⟨.polynomial 77, [80, 13, 71, 23, 77, 85, 46], ⟨257, true, (26571/200000)⟩⟩, ⟨.polynomial 23, [87, 77, 14, 81, 86, 78, 53], ⟨147, true, (194847/1000000)⟩⟩, ⟨.polynomial 73, [70, 32, 84, 13, 22, 77, 52], ⟨369, true, (189249/1000000)⟩⟩, ⟨.polynomial 29, [10, 41, 21, 88, 97, 36, 50], ⟨47, true, (138007/1000000)⟩⟩, ⟨.polynomial 30, [7, 0, 22, 45, 21, 37, 60], ⟨479, true, (157447/1000000)⟩⟩, ⟨.polynomial 74, [12, 37, 24, 96, 99, 14, 59], ⟨256, true, (189673/1000000)⟩⟩]
def state28 : List Endpoint := [⟨256, true, (189673/1000000)⟩, ⟨479, true, (157447/1000000)⟩, ⟨47, true, (138007/1000000)⟩, ⟨369, true, (189249/1000000)⟩, ⟨147, true, (194847/1000000)⟩, ⟨257, true, (26571/200000)⟩, ⟨36, true, (29753/200000)⟩, ⟨179, true, (89151/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [12, 72, 78, 96, 24, 81, 65], ⟨168, true, (62311/500000)⟩⟩, ⟨.polynomial 78, [99, 71, 76, 12, 24, 40, 65], ⟨578, true, (4651/50000)⟩⟩, ⟨.polynomial 34, [23, 73, 94, 82, 22, 41, 54], ⟨278, true, (29883/200000)⟩⟩, ⟨.polynomial 35, [9, 99, 84], ⟨13, true, (66953/200000)⟩⟩, ⟨.polynomial 75, [10, 98, 7], ⟨39, true, (215507/500000)⟩⟩, ⟨.polynomial 37, [7, 16, 44], ⟨48, true, (106327/250000)⟩⟩, ⟨.polynomial 40, [38, 17, 4], ⟨58, true, (60987/125000)⟩⟩, ⟨.polynomial 43, [36, 12, 89], ⟨235, true, (12359/31250)⟩⟩]
def state29 : List Endpoint := [⟨235, true, (12359/31250)⟩, ⟨58, true, (60987/125000)⟩, ⟨48, true, (106327/250000)⟩, ⟨39, true, (215507/500000)⟩, ⟨13, true, (66953/200000)⟩, ⟨278, true, (29883/200000)⟩, ⟨578, true, (4651/50000)⟩, ⟨168, true, (62311/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 45, [8, 97, 16], ⟨125, true, (43023/100000)⟩⟩, ⟨.polynomial 46, [14, 6, 7], ⟨258, true, (37529/100000)⟩⟩, ⟨.polynomial 48, [14, 49, 81], ⟨148, true, (207893/500000)⟩⟩, ⟨.polynomial 49, [82, 18, 81], ⟨189, true, (182151/500000)⟩⟩, ⟨.polynomial 53, [1, 60], ⟨489, true, (9611/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [81, 98, 15, 40, 36, 29, 88], ⟨579, true, (33041/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [81, 96, 46, 41, 8, 98, 90], ⟨478, true, (5131/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [81, 96, 111, 21, 113, 101, 92], ⟨456, true, (26359/200000)⟩⟩]
def state30 : List Endpoint := [⟨456, true, (26359/200000)⟩, ⟨478, true, (5131/40000)⟩, ⟨579, true, (33041/200000)⟩, ⟨489, true, (9611/62500)⟩, ⟨189, true, (182151/500000)⟩, ⟨148, true, (207893/500000)⟩, ⟨258, true, (37529/100000)⟩, ⟨125, true, (43023/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [82, 97, 112, 22, 39, 32, 90], ⟨569, true, (33161/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [83, 98, 113, 23, 28, 97, 88], ⟨678, true, (6399/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [81, 26, 114, 115, 121, 10, 38], ⟨236, true, (34651/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [82, 27, 115, 116, 49, 24, 38], ⟨267, true, (82167/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [81, 3, 114, 117, 13, 44], ⟨68, true, (43147/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [82, 4, 115, 118, 34, 11, 46], ⟨268, true, (101831/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [81, 107, 113, 51, 36, 121, 120], ⟨57, true, (235551/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [82, 108, 114, 52, 14, 106, 100], ⟨157, true, (228169/1000000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (228169/1000000)⟩, ⟨57, true, (235551/1000000)⟩, ⟨268, true, (101831/500000)⟩, ⟨68, true, (43147/250000)⟩, ⟨267, true, (82167/500000)⟩, ⟨236, true, (34651/200000)⟩, ⟨678, true, (6399/62500)⟩, ⟨569, true, (33161/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨157, true, (228169/1000000)⟩, ⟨57, true, (235551/1000000)⟩, ⟨268, true, (101831/500000)⟩, ⟨68, true, (43147/250000)⟩, ⟨267, true, (82167/500000)⟩, ⟨236, true, (34651/200000)⟩, ⟨678, true, (6399/62500)⟩, ⟨569, true, (33161/200000)⟩, ⟨456, true, (26359/200000)⟩, ⟨478, true, (5131/40000)⟩, ⟨579, true, (33041/200000)⟩, ⟨489, true, (9611/62500)⟩, ⟨189, true, (182151/500000)⟩, ⟨39, true, (215507/500000)⟩, ⟨13, true, (66953/200000)⟩, ⟨278, true, (29883/200000)⟩, ⟨578, true, (4651/50000)⟩, ⟨168, true, (62311/500000)⟩, ⟨256, true, (189673/1000000)⟩, ⟨479, true, (157447/1000000)⟩, ⟨147, true, (194847/1000000)⟩, ⟨257, true, (26571/200000)⟩, ⟨179, true, (89151/500000)⟩, ⟨138, true, (34537/200000)⟩, ⟨38, true, (113907/1000000)⟩, ⟨25, true, (22359/100000)⟩, ⟨356, true, (10379/25000)⟩, ⟨123, true, (17901/50000)⟩, ⟨234, true, (355633/1000000)⟩, ⟨59, true, (175467/500000)⟩, ⟨89, true, (178707/250000)⟩, ⟨237, true, (169633/1000000)⟩, ⟨167, true, (100237/1000000)⟩, ⟨457, true, (101891/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨158, false, (102696864283/125000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨89, false, (876373/1000000)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨34, false, (51450566831/62500000000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21, 22, 23, 24, 25, 28, 29, 31, 34, 36, 38, 41, 44, 45, 47, 48, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [45, 70, 76, 31, 18, 26, 8], ⟨567, true, (180053/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [42, 17, 16, 22, 87, 83, 4], ⟨67, true, (13229/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [42, 60, 74, 76, 80, 25, 65], ⟨368, true, (145057/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [40, 13, 67, 70, 91, 28, 88], ⟨27, true, (132813/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [40, 61, 13, 24, 32, 31, 82], ⟨237, true, (42707/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 62, 21, 5, 31, 71, 2], ⟨367, true, (35981/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [40, 62, 28, 63, 20, 30, 19], ⟨37, true, (47879/250000)⟩⟩, ⟨.polynomial 55, [36, 62], ⟨259, true, (261769/1000000)⟩⟩]
def state32 : List Endpoint := [⟨259, true, (261769/1000000)⟩, ⟨37, true, (47879/250000)⟩, ⟨367, true, (35981/250000)⟩, ⟨237, true, (42707/250000)⟩, ⟨27, true, (132813/1000000)⟩, ⟨368, true, (145057/1000000)⟩, ⟨67, true, (13229/125000)⟩, ⟨567, true, (180053/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 56, [38, 63], ⟨289, true, (454519/1000000)⟩⟩, ⟨.polynomial 57, [7, 15], ⟨89, true, (357533/500000)⟩⟩, ⟨.polynomial 59, [92, 89, 17], ⟨59, true, (70361/200000)⟩⟩, ⟨.polynomial 60, [92, 14, 28], ⟨18, true, (39021/100000)⟩⟩, ⟨.polynomial 61, [7, 88, 82], ⟨234, true, (89207/250000)⟩⟩, ⟨.polynomial 62, [18, 87, 79], ⟨123, true, (71851/200000)⟩⟩, ⟨.polynomial 63, [88, 18, 46], ⟨127, true, (357571/1000000)⟩⟩, ⟨.polynomial 64, [89, 17, 32], ⟨128, true, (105321/250000)⟩⟩]
def state33 : List Endpoint := [⟨128, true, (105321/250000)⟩, ⟨127, true, (357571/1000000)⟩, ⟨123, true, (71851/200000)⟩, ⟨234, true, (89207/250000)⟩, ⟨18, true, (39021/100000)⟩, ⟨59, true, (70361/200000)⟩, ⟨89, true, (357533/500000)⟩, ⟨289, true, (454519/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 65, [83, 10, 15], ⟨356, true, (416977/1000000)⟩⟩, ⟨.polynomial 66, [84, 81, 27], ⟨359, true, (70241/200000)⟩⟩, ⟨.polynomial 67, [17, 34, 24], ⟨568, true, (375457/1000000)⟩⟩, ⟨.polynomial 1, [107, 8, 104, 103, 70], ⟨25, true, (27961/125000)⟩⟩, ⟨.polynomial 2, [108, 10, 105, 44, 71], ⟨28, true, (11889/100000)⟩⟩, ⟨.polynomial 9, [0, 84, 11, 99, 60], ⟨38, true, (11397/100000)⟩⟩, ⟨.polynomial 12, [10, 78, 12, 79, 56], ⟨78, true, (39863/250000)⟩⟩, ⟨.polynomial 69, [101, 35, 7, 86, 62], ⟨138, true, (173141/1000000)⟩⟩]
def state34 : List Endpoint := [⟨138, true, (173141/1000000)⟩, ⟨78, true, (39863/250000)⟩, ⟨38, true, (11397/100000)⟩, ⟨28, true, (11889/100000)⟩, ⟨25, true, (27961/125000)⟩, ⟨568, true, (375457/1000000)⟩, ⟨359, true, (70241/200000)⟩, ⟨356, true, (416977/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 13, [13, 35, 14, 84, 74], ⟨589, true, (73649/500000)⟩⟩, ⟨.polynomial 70, [93, 104, 91, 14, 8, 105, 76], ⟨156, true, (147859/1000000)⟩⟩, ⟨.polynomial 21, [83, 101, 82, 103, 38, 102, 69], ⟨179, true, (178317/1000000)⟩⟩, ⟨.polynomial 71, [111, 101, 10, 114, 109, 13, 69], ⟨36, true, (149109/1000000)⟩⟩, ⟨.polynomial 77, [99, 13, 90, 23, 96, 104, 66], ⟨257, true, (133273/1000000)⟩⟩, ⟨.polynomial 23, [106, 96, 14, 100, 105, 97, 73], ⟨147, true, (195133/1000000)⟩⟩, ⟨.polynomial 73, [89, 35, 103, 13, 22, 96, 72], ⟨369, true, (190199/1000000)⟩⟩, ⟨.polynomial 29, [10, 50, 21, 107, 116, 40, 70], ⟨47, true, (138369/1000000)⟩⟩]
def state35 : List Endpoint := [⟨47, true, (138369/1000000)⟩, ⟨369, true, (190199/1000000)⟩, ⟨147, true, (195133/1000000)⟩, ⟨257, true, (133273/1000000)⟩, ⟨36, true, (149109/1000000)⟩, ⟨179, true, (178317/1000000)⟩, ⟨156, true, (147859/1000000)⟩, ⟨589, true, (73649/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨47, true, (138369/1000000)⟩, ⟨369, true, (190199/1000000)⟩, ⟨147, true, (195133/1000000)⟩, ⟨257, true, (133273/1000000)⟩, ⟨36, true, (149109/1000000)⟩, ⟨179, true, (178317/1000000)⟩, ⟨156, true, (147859/1000000)⟩, ⟨589, true, (73649/500000)⟩, ⟨138, true, (173141/1000000)⟩, ⟨78, true, (39863/250000)⟩, ⟨38, true, (11397/100000)⟩, ⟨28, true, (11889/100000)⟩, ⟨25, true, (27961/125000)⟩, ⟨568, true, (375457/1000000)⟩, ⟨359, true, (70241/200000)⟩, ⟨356, true, (416977/1000000)⟩, ⟨127, true, (357571/1000000)⟩, ⟨123, true, (71851/200000)⟩, ⟨234, true, (89207/250000)⟩, ⟨59, true, (70361/200000)⟩, ⟨89, true, (357533/500000)⟩, ⟨289, true, (454519/1000000)⟩, ⟨37, true, (47879/250000)⟩, ⟨237, true, (42707/250000)⟩, ⟨27, true, (132813/1000000)⟩, ⟨57, true, (235551/1000000)⟩, ⟨569, true, (33161/200000)⟩, ⟨478, true, (5131/40000)⟩, ⟨167, true, (100237/1000000)⟩, ⟨457, true, (101891/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨158, false, (102696864283/125000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨89, false, (876373/1000000)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨34, false, (51450566831/62500000000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 27, 28, 33, 39, 41, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 30, [7, 0, 20, 29, 19, 27, 44], ⟨479, true, (157887/1000000)⟩⟩, ⟨.polynomial 74, [12, 27, 22, 79, 82, 14, 43], ⟨256, true, (11891/62500)⟩⟩, ⟨.polynomial 32, [12, 56, 61, 79, 22, 64, 49], ⟨168, true, (7791/62500)⟩⟩, ⟨.polynomial 78, [82, 55, 59, 12, 22, 30, 49], ⟨578, true, (9331/100000)⟩⟩, ⟨.polynomial 34, [22, 57, 77, 65, 21, 31, 38], ⟨278, true, (149861/1000000)⟩⟩, ⟨.polynomial 35, [9, 82, 67], ⟨13, true, (335109/1000000)⟩⟩, ⟨.polynomial 75, [10, 81, 7], ⟨39, true, (108077/250000)⟩⟩, ⟨.polynomial 37, [7, 16, 34], ⟨48, true, (26631/62500)⟩⟩]
def state36 : List Endpoint := [⟨48, true, (26631/62500)⟩, ⟨39, true, (108077/250000)⟩, ⟨13, true, (335109/1000000)⟩, ⟨278, true, (149861/1000000)⟩, ⟨578, true, (9331/100000)⟩, ⟨168, true, (7791/62500)⟩, ⟨256, true, (11891/62500)⟩, ⟨479, true, (157887/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 40, [33, 17, 4], ⟨58, true, (488313/1000000)⟩⟩, ⟨.polynomial 43, [32, 12, 72], ⟨235, true, (397101/1000000)⟩⟩, ⟨.polynomial 45, [8, 80, 16], ⟨125, true, (86223/200000)⟩⟩, ⟨.polynomial 46, [14, 6, 7], ⟨258, true, (94111/250000)⟩⟩, ⟨.polynomial 48, [14, 39, 65], ⟨148, true, (52051/125000)⟩⟩, ⟨.polynomial 49, [66, 18, 65], ⟨189, true, (364317/1000000)⟩⟩, ⟨.polynomial 53, [1, 44], ⟨489, true, (77003/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [65, 81, 15, 37, 34, 29, 71], ⟨579, true, (82819/500000)⟩⟩]
def state37 : List Endpoint := [⟨579, true, (82819/500000)⟩, ⟨489, true, (77003/500000)⟩, ⟨189, true, (364317/1000000)⟩, ⟨148, true, (52051/125000)⟩, ⟨258, true, (94111/250000)⟩, ⟨125, true, (86223/200000)⟩, ⟨235, true, (397101/1000000)⟩, ⟨58, true, (488313/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [65, 79, 41, 38, 8, 81, 73], ⟨478, true, (64179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [65, 79, 94, 21, 96, 84, 75], ⟨456, true, (32949/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [66, 80, 95, 22, 37, 32, 73], ⟨569, true, (83057/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 81, 96, 23, 28, 80, 72], ⟨678, true, (102397/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [65, 26, 97, 98, 104, 10, 37], ⟨236, true, (86829/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [66, 27, 98, 99, 45, 24, 37], ⟨267, true, (82331/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [65, 3, 97, 100, 13, 42], ⟨68, true, (86341/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [66, 4, 98, 101, 34, 11, 44], ⟨268, true, (20401/100000)⟩⟩]
def state38 : List Endpoint := [⟨268, true, (20401/100000)⟩, ⟨68, true, (86341/500000)⟩, ⟨267, true, (82331/500000)⟩, ⟨236, true, (86829/500000)⟩, ⟨678, true, (102397/1000000)⟩, ⟨569, true, (83057/500000)⟩, ⟨456, true, (32949/250000)⟩, ⟨478, true, (64179/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [65, 90, 96, 47, 36, 104, 103], ⟨57, true, (47113/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [66, 91, 97, 48, 14, 89, 83], ⟨157, true, (114147/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [67, 92, 98, 49, 24, 41, 8], ⟨567, true, (180393/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [64, 23, 22, 30, 109, 105, 4], ⟨67, true, (105887/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [64, 82, 96, 98, 102, 36, 87], ⟨368, true, (72573/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [62, 13, 89, 92, 113, 41, 110], ⟨27, true, (66413/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [62, 83, 13, 32, 48, 47, 104], ⟨237, true, (171217/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [62, 84, 27, 5, 46, 93, 2], ⟨367, true, (144163/1000000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (144163/1000000)⟩, ⟨237, true, (171217/1000000)⟩, ⟨27, true, (66413/500000)⟩, ⟨368, true, (72573/500000)⟩, ⟨67, true, (105887/1000000)⟩, ⟨567, true, (180393/1000000)⟩, ⟨157, true, (114147/500000)⟩, ⟨57, true, (47113/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨367, true, (144163/1000000)⟩, ⟨237, true, (171217/1000000)⟩, ⟨27, true, (66413/500000)⟩, ⟨67, true, (105887/1000000)⟩, ⟨567, true, (180393/1000000)⟩, ⟨57, true, (47113/200000)⟩, ⟨268, true, (20401/100000)⟩, ⟨68, true, (86341/500000)⟩, ⟨267, true, (82331/500000)⟩, ⟨236, true, (86829/500000)⟩, ⟨678, true, (102397/1000000)⟩, ⟨569, true, (83057/500000)⟩, ⟨456, true, (32949/250000)⟩, ⟨478, true, (64179/500000)⟩, ⟨579, true, (82819/500000)⟩, ⟨489, true, (77003/500000)⟩, ⟨189, true, (364317/1000000)⟩, ⟨39, true, (108077/250000)⟩, ⟨13, true, (335109/1000000)⟩, ⟨578, true, (9331/100000)⟩, ⟨168, true, (7791/62500)⟩, ⟨479, true, (157887/1000000)⟩, ⟨179, true, (178317/1000000)⟩, ⟨38, true, (11397/100000)⟩, ⟨59, true, (70361/200000)⟩, ⟨89, true, (357533/500000)⟩, ⟨167, true, (100237/1000000)⟩, ⟨457, true, (101891/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨158, false, (102696864283/125000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨89, false, (876373/1000000)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨34, false, (51450566831/62500000000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 25, 26, 28, 29, 31, 37, 42, 51, 52, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [28, 50, 22, 51, 18, 23, 17], ⟨37, true, (191797/1000000)⟩⟩, ⟨.polynomial 55, [25, 50], ⟨259, true, (262419/1000000)⟩⟩, ⟨.polynomial 56, [27, 51], ⟨289, true, (45467/100000)⟩⟩, ⟨.polynomial 57, [6, 13], ⟨89, true, (357567/500000)⟩⟩, ⟨.polynomial 59, [80, 77, 15], ⟨59, true, (176057/500000)⟩⟩, ⟨.polynomial 60, [80, 12, 25], ⟨18, true, (195169/500000)⟩⟩, ⟨.polynomial 61, [7, 76, 70], ⟨234, true, (357217/1000000)⟩⟩, ⟨.polynomial 62, [16, 75, 67], ⟨123, true, (179829/500000)⟩⟩]
def state40 : List Endpoint := [⟨123, true, (179829/500000)⟩, ⟨234, true, (357217/1000000)⟩, ⟨18, true, (195169/500000)⟩, ⟨59, true, (176057/500000)⟩, ⟨89, true, (357567/500000)⟩, ⟨289, true, (45467/100000)⟩, ⟨259, true, (262419/1000000)⟩, ⟨37, true, (191797/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 63, [76, 16, 34], ⟨127, true, (357899/1000000)⟩⟩, ⟨.polynomial 64, [77, 15, 29], ⟨128, true, (210833/500000)⟩⟩, ⟨.polynomial 65, [71, 10, 14], ⟨356, true, (104389/250000)⟩⟩, ⟨.polynomial 66, [72, 69, 25], ⟨359, true, (175819/500000)⟩⟩, ⟨.polynomial 67, [16, 31, 22], ⟨568, true, (3761/10000)⟩⟩, ⟨.polynomial 1, [95, 8, 92, 91, 58], ⟨25, true, (223723/1000000)⟩⟩, ⟨.polynomial 2, [96, 10, 93, 37, 59], ⟨28, true, (118919/1000000)⟩⟩, ⟨.polynomial 9, [0, 72, 11, 87, 48], ⟨38, true, (113987/1000000)⟩⟩]
def state41 : List Endpoint := [⟨38, true, (113987/1000000)⟩, ⟨28, true, (118919/1000000)⟩, ⟨25, true, (223723/1000000)⟩, ⟨568, true, (3761/10000)⟩, ⟨359, true, (175819/500000)⟩, ⟨356, true, (104389/250000)⟩, ⟨128, true, (210833/500000)⟩, ⟨127, true, (357899/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 12, [10, 66, 12, 67, 44], ⟨78, true, (3987/25000)⟩⟩, ⟨.polynomial 69, [89, 33, 7, 74, 50], ⟨138, true, (34653/200000)⟩⟩, ⟨.polynomial 13, [13, 33, 14, 72, 62], ⟨589, true, (73731/500000)⟩⟩, ⟨.polynomial 70, [81, 92, 79, 14, 8, 93, 64], ⟨156, true, (147959/1000000)⟩⟩, ⟨.polynomial 21, [71, 89, 70, 91, 36, 90, 57], ⟨179, true, (178319/1000000)⟩⟩, ⟨.polynomial 71, [99, 89, 10, 102, 97, 13, 57], ⟨36, true, (7461/50000)⟩⟩, ⟨.polynomial 77, [87, 13, 78, 23, 84, 92, 54], ⟨257, true, (1067/8000)⟩⟩, ⟨.polynomial 23, [94, 84, 14, 88, 93, 85, 61], ⟨147, true, (195187/1000000)⟩⟩]
def state42 : List Endpoint := [⟨147, true, (195187/1000000)⟩, ⟨257, true, (1067/8000)⟩, ⟨36, true, (7461/50000)⟩, ⟨179, true, (178319/1000000)⟩, ⟨156, true, (147959/1000000)⟩, ⟨589, true, (73731/500000)⟩, ⟨138, true, (34653/200000)⟩, ⟨78, true, (3987/25000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 73, [77, 33, 91, 13, 22, 84, 60], ⟨369, true, (95257/500000)⟩⟩, ⟨.polynomial 29, [10, 46, 21, 95, 104, 38, 58], ⟨47, true, (34617/250000)⟩⟩, ⟨.polynomial 30, [7, 0, 22, 53, 21, 39, 68], ⟨479, true, (2469/15625)⟩⟩, ⟨.polynomial 74, [12, 38, 24, 103, 106, 14, 67], ⟨256, true, (47631/250000)⟩⟩, ⟨.polynomial 32, [12, 80, 85, 103, 24, 88, 73], ⟨168, true, (62333/500000)⟩⟩, ⟨.polynomial 78, [106, 79, 83, 12, 24, 42, 73], ⟨578, true, (46699/500000)⟩⟩, ⟨.polynomial 34, [23, 81, 101, 89, 22, 43, 62], ⟨278, true, (37499/250000)⟩⟩, ⟨.polynomial 35, [9, 106, 91], ⟨13, true, (16761/50000)⟩⟩]
def state43 : List Endpoint := [⟨13, true, (16761/50000)⟩, ⟨278, true, (37499/250000)⟩, ⟨578, true, (46699/500000)⟩, ⟨168, true, (62333/500000)⟩, ⟨256, true, (47631/250000)⟩, ⟨479, true, (2469/15625)⟩, ⟨47, true, (34617/250000)⟩, ⟨369, true, (95257/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 75, [10, 105, 7], ⟨39, true, (216367/500000)⟩⟩, ⟨.polynomial 37, [7, 16, 46], ⟨48, true, (213153/500000)⟩⟩, ⟨.polynomial 40, [39, 17, 4], ⟨58, true, (488443/1000000)⟩⟩, ⟨.polynomial 43, [36, 12, 96], ⟨235, true, (49699/125000)⟩⟩, ⟨.polynomial 45, [8, 104, 16], ⟨125, true, (431483/1000000)⟩⟩, ⟨.polynomial 46, [14, 6, 7], ⟨258, true, (376769/1000000)⟩⟩, ⟨.polynomial 48, [14, 51, 89], ⟨148, true, (83309/200000)⟩⟩, ⟨.polynomial 49, [90, 18, 89], ⟨189, true, (364319/1000000)⟩⟩]
def state44 : List Endpoint := [⟨189, true, (364319/1000000)⟩, ⟨148, true, (83309/200000)⟩, ⟨258, true, (376769/1000000)⟩, ⟨125, true, (431483/1000000)⟩, ⟨235, true, (49699/125000)⟩, ⟨58, true, (488443/1000000)⟩, ⟨48, true, (213153/500000)⟩, ⟨39, true, (216367/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 53, [1, 68], ⟨489, true, (154057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [89, 105, 15, 40, 36, 29, 95], ⟨579, true, (165777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [89, 103, 47, 41, 8, 105, 97], ⟨478, true, (128381/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [89, 103, 118, 21, 38, 31, 96], ⟨569, true, (166219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [90, 104, 119, 22, 27, 103, 95], ⟨678, true, (102401/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [88, 25, 120, 121, 127, 9, 37], ⟨236, true, (34757/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [89, 26, 121, 122, 48, 23, 37], ⟨267, true, (164733/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [88, 3, 120, 123, 12, 43], ⟨68, true, (172711/1000000)⟩⟩]
def state45 : List Endpoint := [⟨68, true, (172711/1000000)⟩, ⟨267, true, (164733/1000000)⟩, ⟨236, true, (34757/200000)⟩, ⟨678, true, (102401/1000000)⟩, ⟨569, true, (166219/1000000)⟩, ⟨478, true, (128381/1000000)⟩, ⟨579, true, (165777/1000000)⟩, ⟨489, true, (154057/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨68, true, (172711/1000000)⟩, ⟨267, true, (164733/1000000)⟩, ⟨236, true, (34757/200000)⟩, ⟨678, true, (102401/1000000)⟩, ⟨569, true, (166219/1000000)⟩, ⟨478, true, (128381/1000000)⟩, ⟨579, true, (165777/1000000)⟩, ⟨489, true, (154057/1000000)⟩, ⟨189, true, (364319/1000000)⟩, ⟨258, true, (376769/1000000)⟩, ⟨125, true, (431483/1000000)⟩, ⟨39, true, (216367/500000)⟩, ⟨13, true, (16761/50000)⟩, ⟨278, true, (37499/250000)⟩, ⟨578, true, (46699/500000)⟩, ⟨168, true, (62333/500000)⟩, ⟨256, true, (47631/250000)⟩, ⟨479, true, (2469/15625)⟩, ⟨147, true, (195187/1000000)⟩, ⟨257, true, (1067/8000)⟩, ⟨179, true, (178319/1000000)⟩, ⟨138, true, (34653/200000)⟩, ⟨38, true, (113987/1000000)⟩, ⟨28, true, (118919/1000000)⟩, ⟨25, true, (223723/1000000)⟩, ⟨356, true, (104389/250000)⟩, ⟨123, true, (179829/500000)⟩, ⟨234, true, (357217/1000000)⟩, ⟨59, true, (176057/500000)⟩, ⟨89, true, (357567/500000)⟩, ⟨289, true, (45467/100000)⟩, ⟨237, true, (171217/1000000)⟩, ⟨456, true, (32949/250000)⟩, ⟨167, true, (100237/1000000)⟩, ⟨457, true, (101891/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨158, false, (102696864283/125000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨89, false, (876373/1000000)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨34, false, (51450566831/62500000000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15, 16, 17, 18, 19, 20, 21, 24, 25, 27, 30, 32, 33, 34, 37, 40, 41, 43, 44, 45, 49, 60, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [48, 4, 80, 83, 23, 9, 30], ⟨268, true, (204099/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [47, 72, 78, 32, 25, 86, 85], ⟨57, true, (23557/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [48, 73, 79, 33, 12, 71, 65], ⟨157, true, (114173/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [49, 74, 80, 34, 19, 28, 35], ⟨567, true, (180513/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [46, 18, 17, 23, 91, 87, 4], ⟨67, true, (52951/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [46, 64, 78, 80, 84, 26, 69], ⟨368, true, (14517/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [44, 12, 71, 74, 95, 30, 92], ⟨27, true, (13283/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [44, 65, 12, 25, 34, 33, 86], ⟨237, true, (85671/500000)⟩⟩]
def state46 : List Endpoint := [⟨237, true, (85671/500000)⟩, ⟨27, true, (13283/100000)⟩, ⟨368, true, (14517/100000)⟩, ⟨67, true, (52951/500000)⟩, ⟨567, true, (180513/1000000)⟩, ⟨157, true, (114173/500000)⟩, ⟨57, true, (23557/100000)⟩, ⟨268, true, (204099/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [44, 66, 22, 5, 33, 75, 2], ⟨367, true, (72119/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [44, 66, 29, 67, 21, 31, 20], ⟨37, true, (191887/1000000)⟩⟩, ⟨.polynomial 55, [38, 66], ⟨259, true, (262649/1000000)⟩⟩, ⟨.polynomial 56, [40, 67], ⟨289, true, (454713/1000000)⟩⟩, ⟨.polynomial 57, [7, 15], ⟨89, true, (715153/1000000)⟩⟩, ⟨.polynomial 59, [96, 93, 17], ⟨59, true, (352219/1000000)⟩⟩, ⟨.polynomial 60, [96, 14, 29], ⟨18, true, (390377/1000000)⟩⟩, ⟨.polynomial 61, [7, 92, 86], ⟨234, true, (178671/500000)⟩⟩]
def state47 : List Endpoint := [⟨234, true, (178671/500000)⟩, ⟨18, true, (390377/1000000)⟩, ⟨59, true, (352219/1000000)⟩, ⟨89, true, (715153/1000000)⟩, ⟨289, true, (454713/1000000)⟩, ⟨259, true, (262649/1000000)⟩, ⟨37, true, (191887/1000000)⟩, ⟨367, true, (72119/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 62, [18, 91, 83], ⟨123, true, (71957/200000)⟩⟩, ⟨.polynomial 63, [92, 18, 50], ⟨127, true, (35797/100000)⟩⟩, ⟨.polynomial 64, [93, 17, 33], ⟨128, true, (84353/200000)⟩⟩, ⟨.polynomial 65, [87, 10, 15], ⟨356, true, (417751/1000000)⟩⟩, ⟨.polynomial 66, [88, 85, 26], ⟨359, true, (351777/1000000)⟩⟩, ⟨.polynomial 67, [17, 35, 24], ⟨568, true, (47039/125000)⟩⟩, ⟨.polynomial 1, [111, 8, 108, 107, 74], ⟨25, true, (111867/500000)⟩⟩, ⟨.polynomial 2, [112, 10, 109, 45, 75], ⟨28, true, (118927/1000000)⟩⟩]
def state48 : List Endpoint := [⟨28, true, (118927/1000000)⟩, ⟨25, true, (111867/500000)⟩, ⟨568, true, (47039/125000)⟩, ⟨359, true, (351777/1000000)⟩, ⟨356, true, (417751/1000000)⟩, ⟨128, true, (84353/200000)⟩, ⟨127, true, (35797/100000)⟩, ⟨123, true, (71957/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨28, true, (118927/1000000)⟩, ⟨25, true, (111867/500000)⟩, ⟨568, true, (47039/125000)⟩, ⟨359, true, (351777/1000000)⟩, ⟨356, true, (417751/1000000)⟩, ⟨128, true, (84353/200000)⟩, ⟨127, true, (35797/100000)⟩, ⟨123, true, (71957/200000)⟩, ⟨234, true, (178671/500000)⟩, ⟨18, true, (390377/1000000)⟩, ⟨59, true, (352219/1000000)⟩, ⟨89, true, (715153/1000000)⟩, ⟨289, true, (454713/1000000)⟩, ⟨259, true, (262649/1000000)⟩, ⟨37, true, (191887/1000000)⟩, ⟨237, true, (85671/500000)⟩, ⟨27, true, (13283/100000)⟩, ⟨57, true, (23557/100000)⟩, ⟨236, true, (34757/200000)⟩, ⟨569, true, (166219/1000000)⟩, ⟨478, true, (128381/1000000)⟩, ⟨489, true, (154057/1000000)⟩, ⟨189, true, (364319/1000000)⟩, ⟨479, true, (2469/15625)⟩, ⟨456, true, (32949/250000)⟩, ⟨167, true, (100237/1000000)⟩, ⟨457, true, (101891/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨158, false, (102696864283/125000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨89, false, (876373/1000000)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨34, false, (51450566831/62500000000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 22, 26, 28, 29, 31, 32, 41, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 9, [0, 56, 11, 71, 32], ⟨38, true, (113991/1000000)⟩⟩, ⟨.polynomial 12, [10, 50, 12, 51, 28], ⟨78, true, (2492/15625)⟩⟩, ⟨.polynomial 69, [73, 24, 7, 58, 34], ⟨138, true, (10831/62500)⟩⟩, ⟨.polynomial 13, [13, 24, 14, 56, 46], ⟨589, true, (73753/500000)⟩⟩, ⟨.polynomial 70, [65, 76, 63, 14, 8, 77, 48], ⟨156, true, (147993/1000000)⟩⟩, ⟨.polynomial 21, [55, 73, 54, 75, 27, 74, 41], ⟨179, true, (2229/12500)⟩⟩, ⟨.polynomial 71, [83, 73, 10, 86, 81, 13, 41], ⟨36, true, (18657/125000)⟩⟩, ⟨.polynomial 77, [71, 13, 62, 22, 68, 76, 38], ⟨257, true, (133403/1000000)⟩⟩]
def state49 : List Endpoint := [⟨257, true, (133403/1000000)⟩, ⟨36, true, (18657/125000)⟩, ⟨179, true, (2229/12500)⟩, ⟨156, true, (147993/1000000)⟩, ⟨589, true, (73753/500000)⟩, ⟨138, true, (10831/62500)⟩, ⟨78, true, (2492/15625)⟩, ⟨38, true, (113991/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 23, [78, 68, 14, 72, 77, 69, 45], ⟨147, true, (195199/1000000)⟩⟩, ⟨.polynomial 73, [61, 27, 75, 13, 22, 68, 44], ⟨369, true, (9531/50000)⟩⟩, ⟨.polynomial 29, [10, 33, 21, 79, 88, 30, 42], ⟨47, true, (2164/15625)⟩⟩, ⟨.polynomial 30, [7, 0, 22, 37, 21, 31, 52], ⟨479, true, (79027/500000)⟩⟩, ⟨.polynomial 74, [12, 31, 24, 87, 90, 14, 51], ⟨256, true, (47653/250000)⟩⟩, ⟨.polynomial 32, [12, 64, 69, 87, 24, 72, 57], ⟨168, true, (31167/250000)⟩⟩, ⟨.polynomial 78, [90, 63, 67, 12, 24, 34, 57], ⟨578, true, (3737/40000)⟩⟩, ⟨.polynomial 34, [23, 65, 85, 73, 22, 35, 46], ⟨278, true, (150037/1000000)⟩⟩]
def state50 : List Endpoint := [⟨278, true, (150037/1000000)⟩, ⟨578, true, (3737/40000)⟩, ⟨168, true, (31167/250000)⟩, ⟨256, true, (47653/250000)⟩, ⟨479, true, (79027/500000)⟩, ⟨47, true, (2164/15625)⟩, ⟨369, true, (9531/50000)⟩, ⟨147, true, (195199/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 35, [9, 90, 75], ⟨13, true, (41907/125000)⟩⟩, ⟨.polynomial 75, [10, 89, 7], ⟨39, true, (108219/250000)⟩⟩, ⟨.polynomial 37, [7, 16, 38], ⟨48, true, (85273/200000)⟩⟩, ⟨.polynomial 40, [36, 17, 4], ⟨58, true, (488483/1000000)⟩⟩, ⟨.polynomial 43, [35, 12, 80], ⟨235, true, (79549/200000)⟩⟩, ⟨.polynomial 45, [8, 88, 16], ⟨125, true, (86321/200000)⟩⟩, ⟨.polynomial 46, [14, 6, 7], ⟨258, true, (75373/200000)⟩⟩, ⟨.polynomial 48, [14, 43, 73], ⟨148, true, (20829/50000)⟩⟩]
def state51 : List Endpoint := [⟨148, true, (20829/50000)⟩, ⟨258, true, (75373/200000)⟩, ⟨125, true, (86321/200000)⟩, ⟨235, true, (79549/200000)⟩, ⟨58, true, (488483/1000000)⟩, ⟨48, true, (85273/200000)⟩, ⟨39, true, (108219/250000)⟩, ⟨13, true, (41907/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 49, [74, 18, 73], ⟨189, true, (2277/6250)⟩⟩, ⟨.polynomial 53, [1, 52], ⟨489, true, (15407/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [73, 89, 15, 40, 36, 29, 79], ⟨579, true, (165821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [73, 87, 44, 41, 8, 89, 81], ⟨478, true, (128387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [73, 87, 102, 21, 38, 31, 80], ⟨569, true, (166253/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [74, 88, 103, 22, 27, 87, 79], ⟨678, true, (51201/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [72, 25, 104, 105, 111, 9, 37], ⟨236, true, (2716/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [73, 26, 105, 106, 47, 23, 37], ⟨267, true, (164749/1000000)⟩⟩]
def state52 : List Endpoint := [⟨267, true, (164749/1000000)⟩, ⟨236, true, (2716/15625)⟩, ⟨678, true, (51201/500000)⟩, ⟨569, true, (166253/1000000)⟩, ⟨478, true, (128387/1000000)⟩, ⟨579, true, (165821/1000000)⟩, ⟨489, true, (15407/100000)⟩, ⟨189, true, (2277/6250)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [72, 3, 104, 107, 12, 43], ⟨68, true, (172719/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [73, 4, 105, 108, 33, 10, 45], ⟨268, true, (1633/8000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [72, 97, 103, 49, 35, 111, 110], ⟨57, true, (58893/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [73, 98, 104, 50, 13, 96, 90], ⟨157, true, (228363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [74, 99, 105, 51, 23, 40, 60], ⟨567, true, (180553/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [71, 22, 21, 29, 116, 112, 4], ⟨67, true, (52953/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [71, 89, 103, 105, 109, 35, 94], ⟨368, true, (18147/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [69, 12, 96, 99, 120, 40, 117], ⟨27, true, (132831/1000000)⟩⟩]
def state53 : List Endpoint := [⟨27, true, (132831/1000000)⟩, ⟨368, true, (18147/125000)⟩, ⟨67, true, (52953/500000)⟩, ⟨567, true, (180553/1000000)⟩, ⟨157, true, (228363/1000000)⟩, ⟨57, true, (58893/250000)⟩, ⟨268, true, (1633/8000)⟩, ⟨68, true, (172719/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨27, true, (132831/1000000)⟩, ⟨368, true, (18147/125000)⟩, ⟨67, true, (52953/500000)⟩, ⟨567, true, (180553/1000000)⟩, ⟨157, true, (228363/1000000)⟩, ⟨57, true, (58893/250000)⟩, ⟨268, true, (1633/8000)⟩, ⟨68, true, (172719/1000000)⟩, ⟨267, true, (164749/1000000)⟩, ⟨236, true, (2716/15625)⟩, ⟨678, true, (51201/500000)⟩, ⟨569, true, (166253/1000000)⟩, ⟨478, true, (128387/1000000)⟩, ⟨579, true, (165821/1000000)⟩, ⟨489, true, (15407/100000)⟩, ⟨189, true, (2277/6250)⟩, ⟨39, true, (108219/250000)⟩, ⟨13, true, (41907/125000)⟩, ⟨578, true, (3737/40000)⟩, ⟨168, true, (31167/250000)⟩, ⟨479, true, (79027/500000)⟩, ⟨147, true, (195199/1000000)⟩, ⟨179, true, (2229/12500)⟩, ⟨38, true, (113991/1000000)⟩, ⟨356, true, (417751/1000000)⟩, ⟨123, true, (71957/200000)⟩, ⟨234, true, (178671/500000)⟩, ⟨89, true, (715153/1000000)⟩, ⟨456, true, (32949/250000)⟩, ⟨167, true, (100237/1000000)⟩, ⟨457, true, (101891/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨158, false, (102696864283/125000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨89, false, (876373/1000000)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨34, false, (51450566831/62500000000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 25, 26, 28, 31, 34, 39, 44, 47, 48, 51, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [33, 52, 12, 21, 26, 25, 72], ⟨237, true, (85691/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [33, 53, 19, 5, 25, 62, 2], ⟨367, true, (144263/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [33, 53, 24, 54, 19, 25, 18], ⟨37, true, (38383/200000)⟩⟩, ⟨.polynomial 56, [30, 53], ⟨289, true, (227363/500000)⟩⟩, ⟨.polynomial 57, [6, 14], ⟨89, true, (357579/500000)⟩⟩, ⟨.polynomial 59, [81, 78, 16], ⟨59, true, (352253/1000000)⟩⟩, ⟨.polynomial 60, [81, 13, 25], ⟨18, true, (390387/1000000)⟩⟩, ⟨.polynomial 61, [6, 77, 72], ⟨234, true, (178691/500000)⟩⟩]
def state54 : List Endpoint := [⟨234, true, (178691/500000)⟩, ⟨18, true, (390387/1000000)⟩, ⟨59, true, (352253/1000000)⟩, ⟨89, true, (357579/500000)⟩, ⟨289, true, (227363/500000)⟩, ⟨37, true, (38383/200000)⟩, ⟨367, true, (144263/1000000)⟩, ⟨237, true, (85691/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 62, [17, 77, 69], ⟨123, true, (22489/62500)⟩⟩, ⟨.polynomial 63, [78, 17, 38], ⟨127, true, (178993/500000)⟩⟩, ⟨.polynomial 64, [79, 16, 29], ⟨128, true, (421793/1000000)⟩⟩, ⟨.polynomial 65, [73, 9, 14], ⟨356, true, (52227/125000)⟩⟩, ⟨.polynomial 66, [74, 71, 25], ⟨359, true, (351821/1000000)⟩⟩, ⟨.polynomial 67, [16, 31, 23], ⟨568, true, (18819/50000)⟩⟩, ⟨.polynomial 2, [96, 9, 93, 37, 60], ⟨28, true, (118929/1000000)⟩⟩, ⟨.polynomial 9, [0, 73, 10, 87, 50], ⟨38, true, (113993/1000000)⟩⟩]
def state55 : List Endpoint := [⟨38, true, (113993/1000000)⟩, ⟨28, true, (118929/1000000)⟩, ⟨568, true, (18819/50000)⟩, ⟨359, true, (351821/1000000)⟩, ⟨356, true, (52227/125000)⟩, ⟨128, true, (421793/1000000)⟩, ⟨127, true, (178993/500000)⟩, ⟨123, true, (22489/62500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 12, [9, 67, 11, 68, 47], ⟨78, true, (159491/1000000)⟩⟩, ⟨.polynomial 69, [89, 32, 6, 75, 52], ⟨138, true, (34661/200000)⟩⟩, ⟨.polynomial 13, [12, 32, 13, 73, 63], ⟨589, true, (147519/1000000)⟩⟩, ⟨.polynomial 70, [82, 92, 80, 13, 7, 93, 65], ⟨156, true, (37001/250000)⟩⟩, ⟨.polynomial 71, [98, 89, 8, 101, 96, 11, 58], ⟨36, true, (37317/250000)⟩⟩, ⟨.polynomial 77, [87, 11, 78, 20, 84, 91, 55], ⟨257, true, (133411/1000000)⟩⟩, ⟨.polynomial 23, [93, 84, 12, 88, 92, 85, 61], ⟨147, true, (195201/1000000)⟩⟩, ⟨.polynomial 29, [8, 43, 18, 93, 102, 35, 58], ⟨47, true, (17313/125000)⟩⟩]
def state56 : List Endpoint := [⟨47, true, (17313/125000)⟩, ⟨147, true, (195201/1000000)⟩, ⟨257, true, (133411/1000000)⟩, ⟨36, true, (37317/250000)⟩, ⟨156, true, (37001/250000)⟩, ⟨589, true, (147519/1000000)⟩, ⟨138, true, (34661/200000)⟩, ⟨78, true, (159491/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 30, [5, 0, 19, 54, 18, 36, 67], ⟨479, true, (79033/500000)⟩⟩, ⟨.polynomial 74, [10, 36, 21, 101, 104, 11, 66], ⟨256, true, (2383/12500)⟩⟩, ⟨.polynomial 32, [10, 79, 84, 101, 21, 87, 72], ⟨168, true, (124669/1000000)⟩⟩, ⟨.polynomial 78, [104, 78, 82, 10, 21, 39, 72], ⟨578, true, (93433/1000000)⟩⟩, ⟨.polynomial 34, [20, 80, 99, 88, 19, 40, 62], ⟨278, true, (150049/1000000)⟩⟩, ⟨.polynomial 37, [5, 12, 41], ⟨48, true, (213191/500000)⟩⟩, ⟨.polynomial 40, [35, 13, 2], ⟨58, true, (30531/62500)⟩⟩, ⟨.polynomial 43, [30, 9, 93], ⟨235, true, (397793/1000000)⟩⟩]
def state57 : List Endpoint := [⟨235, true, (397793/1000000)⟩, ⟨58, true, (30531/62500)⟩, ⟨48, true, (213191/500000)⟩, ⟨278, true, (150049/1000000)⟩, ⟨578, true, (93433/1000000)⟩, ⟨168, true, (124669/1000000)⟩, ⟨256, true, (2383/12500)⟩, ⟨479, true, (79033/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨235, true, (397793/1000000)⟩, ⟨58, true, (30531/62500)⟩, ⟨48, true, (213191/500000)⟩, ⟨278, true, (150049/1000000)⟩, ⟨578, true, (93433/1000000)⟩, ⟨168, true, (124669/1000000)⟩, ⟨256, true, (2383/12500)⟩, ⟨479, true, (79033/500000)⟩, ⟨47, true, (17313/125000)⟩, ⟨147, true, (195201/1000000)⟩, ⟨257, true, (133411/1000000)⟩, ⟨36, true, (37317/250000)⟩, ⟨156, true, (37001/250000)⟩, ⟨138, true, (34661/200000)⟩, ⟨78, true, (159491/1000000)⟩, ⟨38, true, (113993/1000000)⟩, ⟨359, true, (351821/1000000)⟩, ⟨356, true, (52227/125000)⟩, ⟨127, true, (178993/500000)⟩, ⟨123, true, (22489/62500)⟩, ⟨234, true, (178691/500000)⟩, ⟨59, true, (352253/1000000)⟩, ⟨89, true, (357579/500000)⟩, ⟨37, true, (38383/200000)⟩, ⟨237, true, (85691/500000)⟩, ⟨27, true, (132831/1000000)⟩, ⟨57, true, (58893/250000)⟩, ⟨478, true, (128387/1000000)⟩, ⟨456, true, (32949/250000)⟩, ⟨167, true, (100237/1000000)⟩, ⟨457, true, (101891/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨158, false, (102696864283/125000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨34, false, (51450566831/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 22, 23, 24, 26, 27, 29, 31, 32, 37, 44, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 45, [6, 67, 12], ⟨125, true, (107911/250000)⟩⟩, ⟨.polynomial 48, [10, 28, 51], ⟨148, true, (104147/250000)⟩⟩, ⟨.polynomial 53, [0, 33], ⟨489, true, (154073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [51, 66, 11, 26, 24, 19, 56], ⟨579, true, (82917/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [51, 64, 30, 27, 6, 66, 58], ⟨478, true, (128389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [51, 64, 78, 16, 26, 21, 57], ⟨569, true, (33253/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [52, 65, 79, 17, 20, 64, 56], ⟨678, true, (102403/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [50, 19, 80, 81, 87, 7, 26], ⟨236, true, (43459/250000)⟩⟩]
def state58 : List Endpoint := [⟨236, true, (43459/250000)⟩, ⟨678, true, (102403/1000000)⟩, ⟨569, true, (33253/200000)⟩, ⟨478, true, (128389/1000000)⟩, ⟨579, true, (82917/500000)⟩, ⟨489, true, (154073/1000000)⟩, ⟨148, true, (104147/250000)⟩, ⟨125, true, (107911/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [51, 20, 81, 82, 33, 18, 26], ⟨267, true, (82377/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [50, 3, 80, 83, 10, 31], ⟨68, true, (86361/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [50, 73, 78, 34, 9, 71, 65], ⟨157, true, (228369/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [51, 74, 79, 35, 17, 28, 39], ⟨567, true, (90283/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [49, 16, 15, 22, 90, 86, 2], ⟨67, true, (105907/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [49, 64, 78, 80, 83, 26, 69], ⟨368, true, (72589/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [47, 64, 9, 23, 34, 33, 84], ⟨237, true, (85697/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [47, 65, 19, 4, 32, 74, 1], ⟨367, true, (144271/1000000)⟩⟩]
def state59 : List Endpoint := [⟨367, true, (144271/1000000)⟩, ⟨237, true, (85697/500000)⟩, ⟨368, true, (72589/500000)⟩, ⟨67, true, (105907/1000000)⟩, ⟨567, true, (90283/500000)⟩, ⟨157, true, (228369/1000000)⟩, ⟨68, true, (86361/500000)⟩, ⟨267, true, (82377/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨367, true, (144271/1000000)⟩, ⟨237, true, (85697/500000)⟩, ⟨67, true, (105907/1000000)⟩, ⟨567, true, (90283/500000)⟩, ⟨68, true, (86361/500000)⟩, ⟨267, true, (82377/500000)⟩, ⟨236, true, (43459/250000)⟩, ⟨678, true, (102403/1000000)⟩, ⟨569, true, (33253/200000)⟩, ⟨478, true, (128389/1000000)⟩, ⟨579, true, (82917/500000)⟩, ⟨489, true, (154073/1000000)⟩, ⟨168, true, (124669/1000000)⟩, ⟨479, true, (79033/500000)⟩, ⟨78, true, (159491/1000000)⟩, ⟨38, true, (113993/1000000)⟩, ⟨167, true, (100237/1000000)⟩, ⟨457, true, (101891/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨258, false, (823982485919/1000000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨235, false, (47013/62500)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨49, false, (399780443/488281250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 21, 23, 30, 31, 45, 46, 47, 49, 50, 51, 53, 54, 55, 58, 59, 60, 61, 62, 65, 66, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 57, [2, 7], ⟨89, true, (17879/25000)⟩⟩, ⟨.polynomial 59, [53, 50, 9], ⟨59, true, (70453/200000)⟩⟩, ⟨.polynomial 60, [53, 6, 14], ⟨18, true, (390391/1000000)⟩⟩, ⟨.polynomial 61, [4, 49, 44], ⟨234, true, (178697/500000)⟩⟩, ⟨.polynomial 62, [10, 49, 41], ⟨123, true, (89959/250000)⟩⟩, ⟨.polynomial 63, [50, 10, 21], ⟨127, true, (357991/1000000)⟩⟩, ⟨.polynomial 65, [44, 6, 9], ⟨356, true, (417837/1000000)⟩⟩, ⟨.polynomial 66, [45, 42, 17], ⟨359, true, (175917/500000)⟩⟩]
def state60 : List Endpoint := [⟨359, true, (175917/500000)⟩, ⟨356, true, (417837/1000000)⟩, ⟨127, true, (357991/1000000)⟩, ⟨123, true, (89959/250000)⟩, ⟨234, true, (178697/500000)⟩, ⟨18, true, (390391/1000000)⟩, ⟨59, true, (70453/200000)⟩, ⟨89, true, (17879/25000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 2, [66, 7, 63, 23, 36], ⟨28, true, (11893/100000)⟩⟩, ⟨.polynomial 13, [7, 20, 8, 42, 36], ⟨589, true, (73761/500000)⟩⟩, ⟨.polynomial 70, [49, 59, 47, 8, 3, 60, 38], ⟨156, true, (18501/125000)⟩⟩, ⟨.polynomial 71, [65, 56, 4, 68, 63, 6, 34], ⟨36, true, (18659/125000)⟩⟩, ⟨.polynomial 77, [54, 6, 46, 13, 51, 58, 32], ⟨257, true, (66707/500000)⟩⟩, ⟨.polynomial 23, [60, 51, 7, 55, 59, 52, 37], ⟨147, true, (97601/500000)⟩⟩, ⟨.polynomial 29, [5, 27, 13, 60, 69, 23, 35], ⟨47, true, (69253/500000)⟩⟩, ⟨.polynomial 30, [5, 0, 14, 32, 13, 24, 40], ⟨479, true, (158069/1000000)⟩⟩]
def state61 : List Endpoint := [⟨479, true, (158069/1000000)⟩, ⟨47, true, (69253/500000)⟩, ⟨147, true, (97601/500000)⟩, ⟨257, true, (66707/500000)⟩, ⟨36, true, (18659/125000)⟩, ⟨156, true, (18501/125000)⟩, ⟨589, true, (73761/500000)⟩, ⟨28, true, (11893/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 78, [69, 46, 49, 30, 14, 25, 43], ⟨578, true, (23359/250000)⟩⟩, ⟨.polynomial 34, [13, 48, 64, 53, 12, 26, 37], ⟨278, true, (150053/1000000)⟩⟩, ⟨.polynomial 43, [19, 5, 56], ⟨235, true, (24863/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [48, 56, 70, 7, 17, 11, 51], ⟨569, true, (41567/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [46, 9, 71, 72, 78, 1, 15], ⟨236, true, (2173/12500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [43, 4, 3, 8, 77, 73, 25], ⟨67, true, (26477/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [41, 53, 31, 8, 18, 17, 70], ⟨237, true, (85699/500000)⟩⟩, ⟨.polynomial 57, [1, 30], ⟨89, true, (715161/1000000)⟩⟩]
def state62 : List Endpoint := [⟨89, true, (715161/1000000)⟩, ⟨237, true, (85699/500000)⟩, ⟨67, true, (26477/250000)⟩, ⟨236, true, (2173/12500)⟩, ⟨569, true, (41567/250000)⟩, ⟨235, true, (24863/62500)⟩, ⟨278, true, (150053/1000000)⟩, ⟨578, true, (23359/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨89, true, (715161/1000000)⟩, ⟨237, true, (85699/500000)⟩, ⟨236, true, (2173/12500)⟩, ⟨569, true, (41567/250000)⟩, ⟨479, true, (158069/1000000)⟩, ⟨28, true, (11893/100000)⟩, ⟨18, true, (390391/1000000)⟩, ⟨678, true, (102403/1000000)⟩, ⟨478, true, (128389/1000000)⟩, ⟨189, false, (644648341571/1000000000000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨289, false, (218633731529/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 3, 4, 8, 15, 21, 31, 33, 42, 44, 45, 54, 55, 56, 60, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 79, 82] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 59, [28, 26, 3], ⟨59, true, (88067/250000)⟩⟩, ⟨.polynomial 61, [2, 24, 20], ⟨234, true, (178699/500000)⟩⟩, ⟨.polynomial 62, [4, 24, 18], ⟨123, true, (2249/6250)⟩⟩, ⟨.polynomial 12, [9, 15, 3, 16, 12], ⟨78, true, (39873/250000)⟩⟩, ⟨.polynomial 29, [9, 8, 4, 27, 33, 12, 15], ⟨47, true, (138507/1000000)⟩⟩, ⟨.polynomial 34, [3, 18, 29, 20, 2, 13, 15], ⟨278, true, (75027/500000)⟩⟩, ⟨.polynomial 37, [1, 2, 14], ⟨48, true, (106597/250000)⟩⟩, ⟨.polynomial 79, [30, 1, 15], ⟨248, true, (371443/1000000)⟩⟩]
def state63 : List Endpoint := [⟨248, true, (371443/1000000)⟩, ⟨48, true, (106597/250000)⟩, ⟨278, true, (75027/500000)⟩, ⟨47, true, (138507/1000000)⟩, ⟨78, true, (39873/250000)⟩, ⟨123, true, (2249/6250)⟩, ⟨234, true, (178699/500000)⟩, ⟨59, true, (88067/250000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-106597/250000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-715161/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-88067/250000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-2249/6250),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-39873/250000),[])]
def factor8 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor13 : Polynomial := [(1,[4]),(-1,[3])]
def factor14 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor15 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-371443/1000000),[])]
def factor17 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-102403/1000000),[])]
def factor20 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [((10539972169/13689125000),[]), (-1,[6]), (-1,[7])]
def factor31 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-178699/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (106597/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((106597/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (715161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((715161/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (88067/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((88067/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (2249/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((2249/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (39873/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((39873/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.lower_support_cost
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (371443/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((371443/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (102403/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((102403/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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
  · have hh : h ≤ ((109513/125000) : ℝ) := by
      have hbnd := (hbox 5).2
      norm_num [Box.upper,BoundsRpmpmmmppm.Stage1.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have hc : c ≤ ((109513/125000) : ℝ) := by
      have hbnd := (hbox 2).2
      norm_num [Box.upper,BoundsRpmpmmmppm.Stage1.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have he := (p.sum_separation hh hc).1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (178699/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((178699/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((15639/125000),(429099/1000000)), ((131667/1000000),(461033/1000000)), ((311997/500000),(21873/25000)), ((17277/31250),(217151/250000)), ((283621/500000),(21873/25000)), ((619489/1000000),(217151/250000)), ((143343/1000000),(187617/500000)), ((73211/200000),(62661/100000)), ((105017/200000),(19551/25000)), ((14333/50000),(272407/500000)), ((204309/250000),1), ((15639/125000),(422539/1000000)), ((167137/1000000),(47249/100000)), ((840079/1000000),1)]

def box0 : Box := [((123627/1000000),(107833/250000)), ((15487/125000),(232253/500000)), ((545499/1000000),(109513/125000)), ((110003/200000),(874251/1000000)), ((545499/1000000),(109513/125000)), ((282959/500000),(874251/1000000)), ((15487/125000),(189511/500000)), ((353709/1000000),(644469/1000000)), ((60347/125000),(12236/15625)), ((25197/100000),(275831/500000)), ((408023/500000),1), ((123627/1000000),(447863/1000000)), ((136709/1000000),(474143/1000000)), ((209697/250000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(110003/200000)⟩, ⟨0,11,false,(447863/1000000)⟩, ⟨1,0,false,(107833/250000)⟩, ⟨1,10,true,(408023/500000)⟩, ⟨1,13,true,(209697/250000)⟩, ⟨2,12,false,(474143/1000000)⟩, ⟨3,1,false,(232253/500000)⟩, ⟨4,12,true,(136709/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmpmmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123627/1000000),(107833/250000)), ((15487/125000),(232253/500000)), ((38749/62500),(109513/125000)), ((110003/200000),(437111/500000)), ((545499/1000000),(109513/125000)), ((282959/500000),(437111/500000)), ((15487/125000),(377717/1000000)), ((353709/1000000),(644441/1000000)), ((513991/1000000),(12236/15625)), ((283119/1000000),(275831/500000)), ((408023/500000),1), ((123627/1000000),(86461/200000)), ((136709/1000000),(474143/1000000)), ((209697/250000),1)]
def cutGroup1 : List Cut := [⟨5,5,false,(437111/500000)⟩, ⟨6,7,false,(644441/1000000)⟩, ⟨7,9,true,(283119/1000000)⟩, ⟨8,8,true,(513991/1000000)⟩, ⟨9,6,false,(377717/1000000)⟩, ⟨10,11,false,(86461/200000)⟩, ⟨11,3,false,(437111/500000)⟩, ⟨12,2,true,(38749/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123627/1000000),(215099/500000)), ((16373/125000),(464493/1000000)), ((38749/62500),(109513/125000)), ((552241/1000000),(437111/500000)), ((110003/200000),(109513/125000)), ((154663/250000),(437111/500000)), ((15487/125000),(377717/1000000)), ((353709/1000000),(644441/1000000)), ((513991/1000000),(12236/15625)), ((283119/1000000),(275831/500000)), ((408023/500000),1), ((31203/250000),(86461/200000)), ((82329/500000),(474143/1000000)), ((209697/250000),1)]
def cutGroup2 : List Cut := [⟨12,5,true,(154663/250000)⟩, ⟨13,4,true,(110003/200000)⟩, ⟨14,1,true,(16373/125000)⟩, ⟨1,0,false,(215099/500000)⟩, ⟨15,11,true,(31203/250000)⟩, ⟨3,1,false,(464493/1000000)⟩, ⟨16,3,true,(552241/1000000)⟩, ⟨4,12,true,(82329/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123627/1000000),(215099/500000)), ((16373/125000),(464493/1000000)), ((38749/62500),(875903/1000000)), ((552241/1000000),(437111/500000)), ((110003/200000),(109513/125000)), ((154663/250000),(869281/1000000)), ((62361/500000),(377717/1000000)), ((354539/1000000),(319663/500000)), ((259759/500000),(12236/15625)), ((70961/250000),(275831/500000)), ((408023/500000),1), ((31203/250000),(86461/200000)), ((82329/500000),(474143/1000000)), ((209697/250000),1)]
def cutGroup3 : List Cut := [⟨17,2,false,(875903/1000000)⟩, ⟨5,5,false,(869281/1000000)⟩, ⟨18,6,true,(62361/500000)⟩, ⟨6,7,false,(319663/500000)⟩, ⟨7,9,true,(17733/62500)⟩, ⟨19,9,true,(70961/250000)⟩, ⟨20,7,true,(354539/1000000)⟩, ⟨8,8,true,(259759/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((24969/200000),(215099/500000)), ((16373/125000),(464493/1000000)), ((38749/62500),(875903/1000000)), ((552241/1000000),(869281/1000000)), ((110003/200000),(875903/1000000)), ((154663/250000),(869281/1000000)), ((33701/250000),(377663/1000000)), ((354539/1000000),(319663/500000)), ((259759/500000),(391507/500000)), ((70961/250000),(54901/100000)), ((408023/500000),1), ((31203/250000),(427301/1000000)), ((82329/500000),(474143/1000000)), ((209697/250000),1)]
def cutGroup4 : List Cut := [⟨8,9,false,(54901/100000)⟩, ⟨21,6,true,(33701/250000)⟩, ⟨9,6,false,(377663/1000000)⟩, ⟨22,8,false,(391507/500000)⟩, ⟨10,11,false,(427301/1000000)⟩, ⟨11,3,false,(869281/1000000)⟩, ⟨23,4,false,(875903/1000000)⟩, ⟨24,0,true,(24969/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((24969/200000),(215099/500000)), ((16373/125000),(464493/1000000)), ((155911/250000),(437537/500000)), ((552241/1000000),(869091/1000000)), ((110003/200000),(437537/500000)), ((30969/50000),(869091/1000000)), ((33701/250000),(377663/1000000)), ((354539/1000000),(635149/1000000)), ((259759/500000),(391507/500000)), ((70961/250000),(54901/100000)), ((408023/500000),1), ((24969/200000),(427301/1000000)), ((82329/500000),(474143/1000000)), ((209697/250000),1)]
def cutGroup5 : List Cut := [⟨25,11,true,(24969/200000)⟩, ⟨26,2,false,(437537/500000)⟩, ⟨27,4,false,(437537/500000)⟩, ⟨28,3,false,(869091/1000000)⟩, ⟨29,5,false,(869091/1000000)⟩, ⟨12,2,true,(155911/250000)⟩, ⟨12,5,true,(30969/50000)⟩, ⟨30,7,false,(635149/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((15623/125000),(429099/1000000)), ((131667/1000000),(464493/1000000)), ((155911/250000),(437537/500000)), ((552241/1000000),(869091/1000000)), ((283621/500000),(437537/500000)), ((30969/50000),(869091/1000000)), ((33701/250000),(377663/1000000)), ((354539/1000000),(635149/1000000)), ((259759/500000),(391507/500000)), ((70961/250000),(54901/100000)), ((204309/250000),1), ((24969/200000),(427301/1000000)), ((82329/500000),(47249/100000)), ((840079/1000000),1)]
def cutGroup6 : List Cut := [⟨13,4,true,(552241/1000000)⟩, ⟨31,0,true,(15623/125000)⟩, ⟨14,1,true,(131667/1000000)⟩, ⟨1,0,false,(429099/1000000)⟩, ⟨1,10,true,(204309/250000)⟩, ⟨1,13,true,(840079/1000000)⟩, ⟨2,4,true,(283621/500000)⟩, ⟨2,12,false,(47249/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((15623/125000),(429099/1000000)), ((131667/1000000),(461033/1000000)), ((155911/250000),(874999/1000000)), ((17277/31250),(869091/1000000)), ((283621/500000),(437537/500000)), ((30969/50000),(868633/1000000)), ((33701/250000),(377663/1000000)), ((354539/1000000),(157131/250000)), ((259759/500000),(391507/500000)), ((70961/250000),(54901/100000)), ((204309/250000),1), ((125099/1000000),(427301/1000000)), ((167137/1000000),(47249/100000)), ((840079/1000000),1)]
def cutGroup7 : List Cut := [⟨15,11,true,(125099/1000000)⟩, ⟨32,1,false,(463843/1000000)⟩, ⟨3,1,false,(461033/1000000)⟩, ⟨16,3,true,(17277/31250)⟩, ⟨4,12,true,(167137/1000000)⟩, ⟨17,2,false,(874999/1000000)⟩, ⟨5,5,false,(868633/1000000)⟩, ⟨6,7,false,(157131/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((15623/125000),(429099/1000000)), ((131667/1000000),(461033/1000000)), ((155911/250000),(874999/1000000)), ((17277/31250),(869091/1000000)), ((283621/500000),(437537/500000)), ((30969/50000),(868633/1000000)), ((143343/1000000),(187617/500000)), ((73211/200000),(157131/250000)), ((105017/200000),(19551/25000)), ((14333/50000),(272407/500000)), ((204309/250000),1), ((125099/1000000),(427301/1000000)), ((167137/1000000),(47249/100000)), ((840079/1000000),1)]
def cutGroup8 : List Cut := [⟨7,9,true,(56907/200000)⟩, ⟨19,9,true,(14333/50000)⟩, ⟨20,7,true,(73211/200000)⟩, ⟨8,8,true,(105017/200000)⟩, ⟨8,9,false,(272407/500000)⟩, ⟨21,6,true,(143343/1000000)⟩, ⟨9,6,false,(187617/500000)⟩, ⟨22,8,false,(19551/25000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((15639/125000),(429099/1000000)), ((131667/1000000),(461033/1000000)), ((155911/250000),(21873/25000)), ((17277/31250),(217151/250000)), ((283621/500000),(21873/25000)), ((30969/50000),(868633/1000000)), ((143343/1000000),(187617/500000)), ((73211/200000),(157131/250000)), ((105017/200000),(19551/25000)), ((14333/50000),(272407/500000)), ((204309/250000),1), ((15639/125000),(422539/1000000)), ((167137/1000000),(47249/100000)), ((840079/1000000),1)]
def cutGroup9 : List Cut := [⟨10,11,false,(422539/1000000)⟩, ⟨11,3,false,(868633/1000000)⟩, ⟨23,4,false,(874999/1000000)⟩, ⟨24,0,true,(15639/125000)⟩, ⟨25,11,true,(15639/125000)⟩, ⟨26,2,false,(21873/25000)⟩, ⟨27,4,false,(21873/25000)⟩, ⟨28,3,false,(217151/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨29,5,false,(217151/250000)⟩, ⟨12,2,true,(311997/500000)⟩, ⟨12,5,true,(619489/1000000)⟩, ⟨30,7,false,(62661/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hbox hs hb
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  exact coordinate_bounds p hbox hs hstate63


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-20138143707/200000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-2304622291/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-3222505059/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-106294365847/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((672980747/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-21479903651/125000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-141124373653/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((78282747507/1000000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-4756680611/100000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1332491433/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((7729311273/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-20643622803/200000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-668478369/10000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-51055597837/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((3706521187/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((625406523/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb19 := (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨359, false, (707783/1000000)⟩, ⟨135, false, (21873/25000)⟩, ⟨349, false, (193208454407/250000000000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨128, false, (161974391929/200000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨248, false, (161399659709/250000000000)⟩, ⟨124, false, (217151/250000)⟩, ⟨239, false, (743253/1000000)⟩, ⟨123, false, (161398132203/250000000000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨78, false, (209851/500000)⟩, ⟨17, false, (3634003023/6250000000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨48, false, (185873/250000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨34, false, (4068153573/5000000000)⟩, ⟨29, false, (465949187243/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (20643622803/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨349, true, (8189153521/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (112239491/200000000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (141124373653/1000000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (16060036847/40000000000)⟩, ⟨249, true, (86685619443/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨245, true, (44865774063/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (56845642341/125000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨39, true, (328167373683/1000000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (22679102823/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (61409918873/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((61409918873/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (20326283121/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((20326283121/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (185873/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((185873/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (707783/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((707783/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (21873/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((21873/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (193208454407/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((193208454407/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (217151/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((217151/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (10798690967/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((10798690967/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (117746149007/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((117746149007/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (161974391929/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((161974391929/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (4069186703/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((4069186703/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (205134225937/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((205134225937/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (161399659709/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((161399659709/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (217151/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((217151/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (743253/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((743253/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (161398132203/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((161398132203/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (743253/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((743253/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (161398132203/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((161398132203/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (109361/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((109361/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (209851/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((209851/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (3634003023/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((3634003023/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (77403856663/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((77403856663/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (109361/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((109361/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (4065600129/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((4065600129/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (100424351747/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((100424351747/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (185873/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((185873/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (10307139723/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10307139723/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (4065600129/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((4065600129/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (21873/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((21873/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (4068153573/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((4068153573/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (465949187243/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((465949187243/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (48431882957/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-48431882957/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (20643622803/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-20643622803/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (32849/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-32849/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (8979671653/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-8979671653/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (8189153521/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-8189153521/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (112239491/200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-112239491/200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (3127/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-3127/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (141124373653/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-141124373653/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (16060036847/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-16060036847/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (86685619443/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-86685619443/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (4710181411/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-4710181411/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (44865774063/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-44865774063/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (56845642341/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-56845642341/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (931846427/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-931846427/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (328167373683/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-328167373683/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (37477610847/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-37477610847/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (22679102823/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-22679102823/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [[(1,[234, 479]), (-1,[247, 349]), (-1,[249, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 5 1 7 8
def clause : Clause := [[(-1,[157, 38]), (-1,[178, 35]), (-1,[578, 13]), (1,[158, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 3 4 7
def clause : Clause := [[(1,[234, 57]), (-1,[347, 25]), (-1,[247, 35]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 4 7 9
def clause : Clause := [[(-1,[247, 89]), (-1,[479, 28]), (1,[279, 48]), (-1,[249, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 3 1 7 8 9
def clause : Clause := [[(-1,[178, 239]), (-1,[789, 123]), (1,[189, 237]), (-1,[179, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(-1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (1,[179, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 4 6 7 8 9
def clause : Clause := [[(-1,[678, 249]), (-1,[789, 246]), (-1,[689, 247]), (1,[679, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 7 0 2 8 9
def clause : Clause := [[(-1,[28, 479]), (1,[289, 47]), (-1,[89, 247]), (-1,[29, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,2,3,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (-1,[239, 56]), (1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 7 8 0 4 5 9
def clause : Clause := [[(-1,[45, 789]), (-1,[459, 78]), (-1,[59, 478]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (1,[68, 569]), (-1,[69, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 6 9 2 3 1 8
def clause : Clause := [[(-1,[123, 689]), (-1,[138, 269]), (1,[128, 369]), (-1,[238, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 5 6 0 2 8 9
def clause : Clause := [[(-1,[28, 569]), (-1,[289, 56]), (1,[89, 256]), (-1,[29, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C58.terms (by simpa [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [85, 76, 43], ⟨49, true, (144609/500000)⟩⟩, ⟨.polynomial 1, [65, 62, 38], ⟨128, true, (81781/250000)⟩⟩, ⟨.polynomial 2, [97, 84, 93, 92, 28], ⟨25, true, (5859/25000)⟩⟩, ⟨.polynomial 3, [98, 77, 94, 91, 29], ⟨28, true, (5487/50000)⟩⟩, ⟨.polynomial 4, [94, 80, 91, 88, 25], ⟨36, true, (8709/62500)⟩⟩, ⟨.polynomial 5, [89, 79, 88, 81, 26], ⟨68, true, (10783/62500)⟩⟩, ⟨.polynomial 6, [79, 68, 78, 72, 19], ⟨239, true, (45767/200000)⟩⟩, ⟨.polynomial 7, [75, 67, 73, 71, 15], ⟨246, true, (100921/500000)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (100921/500000)⟩, ⟨239, true, (45767/200000)⟩, ⟨68, true, (10783/62500)⟩, ⟨36, true, (8709/62500)⟩, ⟨28, true, (5487/50000)⟩, ⟨25, true, (5859/25000)⟩, ⟨128, true, (81781/250000)⟩, ⟨49, true, (144609/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 63, 74, 65, 25], ⟨479, true, (13703/125000)⟩⟩, ⟨.polynomial 9, [77, 60, 73, 67, 24], ⟨146, true, (165657/1000000)⟩⟩, ⟨.polynomial 10, [75, 61, 74, 64, 25], ⟨156, true, (9/64)⟩⟩, ⟨.polynomial 11, [83, 51, 73, 65, 22], ⟨139, true, (227031/1000000)⟩⟩, ⟨.polynomial 12, [80, 52, 74, 59, 23], ⟨149, true, (111409/1000000)⟩⟩, ⟨.polynomial 13, [93, 44, 88, 48, 32], ⟨179, true, (30911/250000)⟩⟩, ⟨.polynomial 14, [10, 62, 88, 84, 21], ⟨38, true, (110151/1000000)⟩⟩, ⟨.polynomial 15, [94, 46, 89, 50, 15], ⟨78, true, (18419/125000)⟩⟩]
def state1 : List Endpoint := [⟨78, true, (18419/125000)⟩, ⟨38, true, (110151/1000000)⟩, ⟨179, true, (30911/250000)⟩, ⟨149, true, (111409/1000000)⟩, ⟨139, true, (227031/1000000)⟩, ⟨156, true, (9/64)⟩, ⟨146, true, (165657/1000000)⟩, ⟨479, true, (13703/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [86, 50, 14, 64, 23], ⟨138, true, (135681/1000000)⟩⟩, ⟨.polynomial 17, [58, 2, 52, 107, 56, 106, 18], ⟨37, true, (133309/1000000)⟩⟩, ⟨.polynomial 18, [75, 15, 85, 108, 89, 104, 35], ⟨57, true, (36747/250000)⟩⟩, ⟨.polynomial 19, [91, 103, 70, 16, 83, 109, 42], ⟨236, true, (159123/1000000)⟩⟩, ⟨.polynomial 20, [84, 1, 58, 17, 83, 104, 43], ⟨267, true, (11801/125000)⟩⟩, ⟨.polynomial 21, [90, 102, 68, 113, 89, 105, 32], ⟨46, true, (25491/250000)⟩⟩, ⟨.polynomial 22, [89, 96, 13, 18, 88, 6, 47], ⟨279, true, (18889/100000)⟩⟩, ⟨.polynomial 23, [58, 16, 54, 95, 9, 93, 23], ⟨237, true, (5977/62500)⟩⟩]
def state2 : List Endpoint := [⟨237, true, (5977/62500)⟩, ⟨279, true, (18889/100000)⟩, ⟨46, true, (25491/250000)⟩, ⟨267, true, (11801/125000)⟩, ⟨236, true, (159123/1000000)⟩, ⟨57, true, (36747/250000)⟩, ⟨37, true, (133309/1000000)⟩, ⟨138, true, (135681/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [114, 91, 77, 118, 6, 93, 41], ⟨57, true, (74787/500000)⟩⟩, ⟨.polynomial 25, [78, 91, 74, 94, 77, 92, 42], ⟨579, true, (803/6250)⟩⟩, ⟨.polynomial 26, [61, 99, 76, 94, 9, 93, 38], ⟨137, true, (144549/1000000)⟩⟩, ⟨.polynomial 27, [62, 93, 58, 95, 61, 94, 39], ⟨179, true, (187441/1000000)⟩⟩, ⟨.polynomial 28, [61, 94, 59, 20, 60, 95, 40], ⟨679, true, (65851/500000)⟩⟩, ⟨.polynomial 29, [119, 91, 81, 122, 111, 101, 40], ⟨39, true, (165189/500000)⟩⟩, ⟨.polynomial 30, [98, 83, 93, 89, 97, 84, 46], ⟨147, true, (48133/250000)⟩⟩, ⟨.polynomial 31, [98, 83, 8, 90, 97, 84, 47], ⟨479, true, (12093/100000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (12093/100000)⟩, ⟨147, true, (48133/250000)⟩, ⟨39, true, (165189/500000)⟩, ⟨679, true, (65851/500000)⟩, ⟨179, true, (187441/1000000)⟩, ⟨137, true, (144549/1000000)⟩, ⟨579, true, (803/6250)⟩, ⟨57, true, (74787/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [29, 83, 116, 104, 124, 86, 59], ⟨256, true, (155557/1000000)⟩⟩, ⟨.polynomial 33, [11, 21, 109, 91, 32, 84, 60], ⟨469, true, (9823/62500)⟩⟩, ⟨.polynomial 34, [118, 22, 110, 88, 116, 85, 61], ⟨569, true, (154509/1000000)⟩⟩, ⟨.polynomial 35, [104, 8, 81, 107, 102, 89, 41], ⟨257, true, (121269/1000000)⟩⟩, ⟨.polynomial 36, [32, 4, 110, 103, 127, 78, 43], ⟨47, true, (60053/500000)⟩⟩, ⟨.polynomial 37, [22, 73, 85, 118, 111, 88, 63], ⟨168, true, (30541/250000)⟩⟩, ⟨.polynomial 38, [23, 10, 86, 118, 8, 73, 56], ⟨137, true, (14769/100000)⟩⟩, ⟨.polynomial 39, [112, 74, 107, 89, 111, 81, 45], ⟨278, true, (122783/1000000)⟩⟩]
def state4 : List Endpoint := [⟨278, true, (122783/1000000)⟩, ⟨137, true, (14769/100000)⟩, ⟨168, true, (30541/250000)⟩, ⟨47, true, (60053/500000)⟩, ⟨257, true, (121269/1000000)⟩, ⟨569, true, (154509/1000000)⟩, ⟨469, true, (9823/62500)⟩, ⟨256, true, (155557/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨278, true, (122783/1000000)⟩, ⟨137, true, (14769/100000)⟩, ⟨168, true, (30541/250000)⟩, ⟨47, true, (60053/500000)⟩, ⟨257, true, (121269/1000000)⟩, ⟨569, true, (154509/1000000)⟩, ⟨469, true, (9823/62500)⟩, ⟨256, true, (155557/1000000)⟩, ⟨479, true, (12093/100000)⟩, ⟨147, true, (48133/250000)⟩, ⟨679, true, (65851/500000)⟩, ⟨179, true, (187441/1000000)⟩, ⟨579, true, (803/6250)⟩, ⟨57, true, (74787/500000)⟩, ⟨237, true, (5977/62500)⟩, ⟨46, true, (25491/250000)⟩, ⟨267, true, (11801/125000)⟩, ⟨236, true, (159123/1000000)⟩, ⟨138, true, (135681/1000000)⟩, ⟨78, true, (18419/125000)⟩, ⟨38, true, (110151/1000000)⟩, ⟨149, true, (111409/1000000)⟩, ⟨156, true, (9/64)⟩, ⟨146, true, (165657/1000000)⟩, ⟨68, true, (10783/62500)⟩, ⟨36, true, (8709/62500)⟩, ⟨25, true, (5859/25000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨359, false, (707783/1000000)⟩, ⟨135, false, (21873/25000)⟩, ⟨349, false, (193208454407/250000000000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨128, false, (161974391929/200000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨248, false, (161399659709/250000000000)⟩, ⟨124, false, (217151/250000)⟩, ⟨239, false, (743253/1000000)⟩, ⟨123, false, (161398132203/250000000000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨17, false, (3634003023/6250000000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨48, false, (185873/250000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨34, false, (4068153573/5000000000)⟩, ⟨29, false, (465949187243/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨349, true, (8189153521/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (86685619443/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨245, true, (44865774063/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 18, 19, 20, 23, 24, 25, 27, 29, 30, 34, 35, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 75, 76, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 99, 100, 102, 104, 106, 107, 108, 109, 110, 114, 116, 117, 118, 121, 124, 126, 130, 131, 132, 133, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [25, 90, 71], ⟨13, true, (10167/31250)⟩⟩, ⟨.polynomial 41, [16, 88, 7], ⟨49, true, (88033/250000)⟩⟩, ⟨.polynomial 42, [5, 21, 66], ⟨48, true, (180229/500000)⟩⟩, ⟨.polynomial 43, [94, 93, 25], ⟨15, true, (2613/8000)⟩⟩, ⟨.polynomial 44, [95, 91, 9], ⟨59, true, (340509/1000000)⟩⟩, ⟨.polynomial 45, [95, 29, 7], ⟨18, true, (96923/250000)⟩⟩, ⟨.polynomial 46, [94, 93, 16], ⟨79, true, (158851/500000)⟩⟩, ⟨.polynomial 47, [26, 52, 64], ⟨79, false, (79317/125000)⟩⟩]
def state5 : List Endpoint := [⟨79, false, (79317/125000)⟩, ⟨79, true, (158851/500000)⟩, ⟨18, true, (96923/250000)⟩, ⟨59, true, (340509/1000000)⟩, ⟨15, true, (2613/8000)⟩, ⟨48, true, (180229/500000)⟩, ⟨49, true, (88033/250000)⟩, ⟨13, true, (10167/31250)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [22, 90, 84], ⟨234, true, (8801/31250)⟩⟩, ⟨.polynomial 49, [23, 13, 81], ⟨235, true, (309901/1000000)⟩⟩, ⟨.polynomial 50, [27, 90, 81], ⟨123, true, (345123/1000000)⟩⟩, ⟨.polynomial 51, [91, 27, 71], ⟨127, true, (35051/125000)⟩⟩, ⟨.polynomial 52, [84, 81, 24], ⟨359, true, (3931/12500)⟩⟩, ⟨.polynomial 53, [22, 77, 71], ⟨148, true, (94633/250000)⟩⟩, ⟨.polynomial 54, [72, 25, 71], ⟨189, true, (373441/1000000)⟩⟩, ⟨.polynomial 55, [109, 7], ⟨27, true, (13243/125000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (13243/125000)⟩, ⟨189, true, (373441/1000000)⟩, ⟨148, true, (94633/250000)⟩, ⟨359, true, (3931/12500)⟩, ⟨127, true, (35051/125000)⟩, ⟨123, true, (345123/1000000)⟩, ⟨235, true, (309901/1000000)⟩, ⟨234, true, (8801/31250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [15, 62], ⟨37, true, (35107/250000)⟩⟩, ⟨.polynomial 57, [3, 44], ⟨489, true, (75651/500000)⟩⟩, ⟨.polynomial 58, [14], ⟨13, true, (2613/8000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 97, 106, 114, 112, 9, 6], ⟨356, true, (73729/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [75, 96, 23, 3, 15, 7, 85], ⟨579, true, (30797/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [75, 93, 34, 4, 18, 96, 87], ⟨478, true, (121429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [75, 93, 112, 47, 114, 99, 89], ⟨456, true, (27039/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [76, 94, 113, 48, 18, 10, 85], ⟨569, true, (3201/20000)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (3201/20000)⟩, ⟨456, true, (27039/200000)⟩, ⟨478, true, (121429/1000000)⟩, ⟨579, true, (30797/200000)⟩, ⟨356, true, (73729/200000)⟩, ⟨13, true, (2613/8000)⟩, ⟨489, true, (75651/500000)⟩, ⟨37, true, (35107/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [77, 95, 114, 49, 43, 94, 82], ⟨678, true, (10077/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [76, 3, 44, 28, 122, 16, 110], ⟨237, true, (8149/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [75, 48, 116, 117, 123, 16, 15], ⟨236, true, (32011/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [76, 49, 117, 118, 11, 31, 15], ⟨267, true, (133077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [73, 85, 21, 47, 120, 94, 93], ⟨457, true, (4117/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [73, 105, 111, 3, 55, 122, 121], ⟨57, true, (50563/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [74, 106, 112, 4, 37, 10, 7], ⟨567, true, (171757/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [73, 102, 111, 4, 112, 105, 52], ⟨469, true, (37787/200000)⟩⟩]
def state8 : List Endpoint := [⟨469, true, (37787/200000)⟩, ⟨567, true, (171757/1000000)⟩, ⟨57, true, (50563/200000)⟩, ⟨457, true, (4117/40000)⟩, ⟨267, true, (133077/1000000)⟩, ⟨236, true, (32011/200000)⟩, ⟨237, true, (8149/62500)⟩, ⟨678, true, (10077/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨469, true, (37787/200000)⟩, ⟨567, true, (171757/1000000)⟩, ⟨57, true, (50563/200000)⟩, ⟨457, true, (4117/40000)⟩, ⟨267, true, (133077/1000000)⟩, ⟨236, true, (32011/200000)⟩, ⟨678, true, (10077/100000)⟩, ⟨569, true, (3201/20000)⟩, ⟨456, true, (27039/200000)⟩, ⟨478, true, (121429/1000000)⟩, ⟨579, true, (30797/200000)⟩, ⟨356, true, (73729/200000)⟩, ⟨13, true, (2613/8000)⟩, ⟨489, true, (75651/500000)⟩, ⟨189, true, (373441/1000000)⟩, ⟨148, true, (94633/250000)⟩, ⟨123, true, (345123/1000000)⟩, ⟨234, true, (8801/31250)⟩, ⟨18, true, (96923/250000)⟩, ⟨59, true, (340509/1000000)⟩, ⟨49, true, (88033/250000)⟩, ⟨278, true, (122783/1000000)⟩, ⟨137, true, (14769/100000)⟩, ⟨479, true, (12093/100000)⟩, ⟨147, true, (48133/250000)⟩, ⟨46, true, (25491/250000)⟩, ⟨138, true, (135681/1000000)⟩, ⟨38, true, (110151/1000000)⟩, ⟨146, true, (165657/1000000)⟩, ⟨68, true, (10783/62500)⟩, ⟨25, true, (5859/25000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨359, false, (707783/1000000)⟩, ⟨135, false, (21873/25000)⟩, ⟨349, false, (193208454407/250000000000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨128, false, (161974391929/200000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨248, false, (161399659709/250000000000)⟩, ⟨124, false, (217151/250000)⟩, ⟨239, false, (743253/1000000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨48, false, (185873/250000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨34, false, (4068153573/5000000000)⟩, ⟨29, false, (465949187243/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (86685619443/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨245, true, (44865774063/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 23, 26, 27, 30, 32, 33, 40, 41, 47, 50, 52, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [43, 9, 21, 81, 93, 25, 29], ⟨67, true, (106161/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,9, true⟩, [44, 10, 22, 82, 93, 21, 86], ⟨79, true, (35269/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [41, 63, 79, 81, 86, 28, 70], ⟨368, true, (27631/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [39, 26, 72, 78, 74, 31, 64], ⟨167, true, (101743/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [39, 68, 26, 76, 78, 70, 19], ⟨478, true, (2467/20000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [39, 15, 74, 77, 100, 35, 97], ⟨27, true, (136013/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [39, 66, 1, 30, 23, 22, 90], ⟨237, true, (158423/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 67, 69, 71, 98, 19, 34], ⟨37, true, (95451/500000)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (95451/500000)⟩, ⟨237, true, (158423/1000000)⟩, ⟨27, true, (136013/1000000)⟩, ⟨478, true, (2467/20000)⟩, ⟨167, true, (101743/1000000)⟩, ⟨368, true, (27631/200000)⟩, ⟨79, true, (35269/100000)⟩, ⟨67, true, (106161/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 68, 70, 72, 19, 79, 5], ⟨367, true, (68989/500000)⟩⟩, ⟨.polynomial 59, [28, 67], ⟨259, true, (31841/125000)⟩⟩, ⟨.polynomial 60, [9, 16], ⟨89, true, (713781/1000000)⟩⟩, ⟨.polynomial 0, [36, 97, 11], ⟨49, true, (383899/1000000)⟩⟩, ⟨.polynomial 61, [101, 98, 19], ⟨59, true, (6921/20000)⟩⟩, ⟨.polynomial 62, [6, 94, 88], ⟨234, true, (344423/1000000)⟩⟩, ⟨.polynomial 63, [19, 93, 85], ⟨123, true, (69211/200000)⟩⟩, ⟨.polynomial 64, [94, 19, 11], ⟨127, true, (16391/50000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (16391/50000)⟩, ⟨123, true, (69211/200000)⟩, ⟨234, true, (344423/1000000)⟩, ⟨59, true, (6921/20000)⟩, ⟨49, true, (383899/1000000)⟩, ⟨89, true, (713781/1000000)⟩, ⟨259, true, (31841/125000)⟩, ⟨367, true, (68989/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 65, [88, 7, 17], ⟨356, true, (80547/200000)⟩⟩, ⟨.polynomial 66, [89, 86, 27], ⟨359, true, (67997/200000)⟩⟩, ⟨.polynomial 2, [113, 5, 110, 109, 72], ⟨25, true, (120961/500000)⟩⟩, ⟨.polynomial 3, [114, 8, 111, 46, 73], ⟨28, true, (58887/500000)⟩⟩, ⟨.polynomial 67, [115, 100, 112, 6, 65], ⟨24, true, (183521/1000000)⟩⟩, ⟨.polynomial 6, [7, 99, 6, 101, 65], ⟨239, true, (283309/1000000)⟩⟩, ⟨.polynomial 11, [7, 85, 100, 95, 64], ⟨139, true, (234631/1000000)⟩⟩, ⟨.polynomial 14, [3, 91, 12, 107, 61], ⟨38, true, (919/8000)⟩⟩]
def state11 : List Endpoint := [⟨38, true, (919/8000)⟩, ⟨139, true, (234631/1000000)⟩, ⟨239, true, (283309/1000000)⟩, ⟨24, true, (183521/1000000)⟩, ⟨28, true, (58887/500000)⟩, ⟨25, true, (120961/500000)⟩, ⟨359, true, (67997/200000)⟩, ⟨356, true, (80547/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨38, true, (919/8000)⟩, ⟨139, true, (234631/1000000)⟩, ⟨239, true, (283309/1000000)⟩, ⟨24, true, (183521/1000000)⟩, ⟨28, true, (58887/500000)⟩, ⟨25, true, (120961/500000)⟩, ⟨359, true, (67997/200000)⟩, ⟨356, true, (80547/200000)⟩, ⟨127, true, (16391/50000)⟩, ⟨123, true, (69211/200000)⟩, ⟨234, true, (344423/1000000)⟩, ⟨59, true, (6921/20000)⟩, ⟨49, true, (383899/1000000)⟩, ⟨89, true, (713781/1000000)⟩, ⟨259, true, (31841/125000)⟩, ⟨37, true, (95451/500000)⟩, ⟨237, true, (158423/1000000)⟩, ⟨27, true, (136013/1000000)⟩, ⟨478, true, (2467/20000)⟩, ⟨167, true, (101743/1000000)⟩, ⟨79, true, (35269/100000)⟩, ⟨57, true, (50563/200000)⟩, ⟨457, true, (4117/40000)⟩, ⟨456, true, (27039/200000)⟩, ⟨489, true, (75651/500000)⟩, ⟨189, true, (373441/1000000)⟩, ⟨18, true, (96923/250000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨359, false, (707783/1000000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨128, false, (161974391929/200000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨248, false, (161399659709/250000000000)⟩, ⟨124, false, (217151/250000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨48, false, (185873/250000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨34, false, (4068153573/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (86685619443/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨245, true, (44865774063/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 26, 27, 32, 37, 38, 42, 55, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 68, [0, 25, 26, 59, 41], ⟨138, true, (172667/1000000)⟩⟩, ⟨.polynomial 15, [27, 52, 14, 53, 28], ⟨78, true, (20851/125000)⟩⟩, ⟨.polynomial 69, [13, 26, 15, 58, 47], ⟨589, true, (147797/1000000)⟩⟩, ⟨.polynomial 19, [12, 82, 65, 8, 73, 84, 47], ⟨236, true, (169791/1000000)⟩⟩, ⟨.polynomial 70, [68, 80, 66, 15, 11, 81, 51], ⟨156, true, (14927/100000)⟩⟩, ⟨.polynomial 26, [57, 15, 66, 78, 4, 77, 42], ⟨137, true, (79651/500000)⟩⟩, ⟨.polynomial 27, [58, 77, 57, 79, 31, 78, 43], ⟨179, true, (40209/200000)⟩⟩, ⟨.polynomial 71, [88, 77, 14, 91, 86, 16, 43], ⟨36, true, (152831/1000000)⟩⟩]
def state12 : List Endpoint := [⟨36, true, (152831/1000000)⟩, ⟨179, true, (40209/200000)⟩, ⟨137, true, (79651/500000)⟩, ⟨156, true, (14927/100000)⟩, ⟨236, true, (169791/1000000)⟩, ⟨589, true, (147797/1000000)⟩, ⟨78, true, (20851/125000)⟩, ⟨138, true, (172667/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [88, 78, 31, 92, 87, 81, 44], ⟨46, true, (103177/1000000)⟩⟩, ⟨.polynomial 73, [12, 72, 81, 90, 26, 76, 48], ⟨47, true, (60441/500000)⟩⟩, ⟨.polynomial 74, [0, 16, 30, 77, 22, 73, 59], ⟨479, true, (138201/1000000)⟩⟩, ⟨.polynomial 30, [84, 74, 19, 78, 83, 75, 50], ⟨147, true, (50187/250000)⟩⟩, ⟨.polynomial 34, [91, 13, 88, 76, 23, 74, 60], ⟨569, true, (82591/500000)⟩⟩, ⟨.polynomial 35, [87, 7, 35, 22, 85, 77, 44], ⟨257, true, (135451/1000000)⟩⟩, ⟨.polynomial 75, [68, 10, 83, 21, 28, 76, 50], ⟨369, true, (185053/1000000)⟩⟩, ⟨.polynomial 36, [19, 4, 28, 87, 97, 33, 47], ⟨47, true, (135517/1000000)⟩⟩]
def state13 : List Endpoint := [⟨47, true, (135517/1000000)⟩, ⟨369, true, (185053/1000000)⟩, ⟨257, true, (135451/1000000)⟩, ⟨569, true, (82591/500000)⟩, ⟨147, true, (50187/250000)⟩, ⟨479, true, (138201/1000000)⟩, ⟨47, true, (60441/500000)⟩, ⟨46, true, (103177/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [13, 0, 29, 38, 27, 34, 59], ⟨479, true, (77827/500000)⟩⟩, ⟨.polynomial 77, [102, 4, 19, 96, 99, 24, 64], ⟨256, true, (186851/1000000)⟩⟩, ⟨.polynomial 37, [18, 71, 77, 96, 31, 80, 65], ⟨168, true, (124927/1000000)⟩⟩, ⟨.polynomial 78, [99, 70, 75, 17, 30, 37, 64], ⟨578, true, (47007/500000)⟩⟩, ⟨.polynomial 39, [30, 72, 93, 81, 29, 38, 51], ⟨278, true, (74529/500000)⟩⟩, ⟨.polynomial 40, [13, 99, 83], ⟨13, true, (338831/1000000)⟩⟩, ⟨.polynomial 79, [14, 98, 7], ⟨39, true, (107721/250000)⟩⟩, ⟨.polynomial 42, [7, 21, 41], ⟨48, true, (17027/40000)⟩⟩]
def state14 : List Endpoint := [⟨48, true, (17027/40000)⟩, ⟨39, true, (107721/250000)⟩, ⟨13, true, (338831/1000000)⟩, ⟨278, true, (74529/500000)⟩, ⟨578, true, (47007/500000)⟩, ⟨168, true, (124927/1000000)⟩, ⟨256, true, (186851/1000000)⟩, ⟨479, true, (77827/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [103, 100, 11], ⟨59, true, (175591/500000)⟩⟩, ⟨.polynomial 80, [46, 23, 5], ⟨58, true, (513637/1000000)⟩⟩, ⟨.polynomial 49, [42, 12, 89], ⟨235, true, (193437/500000)⟩⟩, ⟨.polynomial 50, [23, 97, 89], ⟨123, true, (355791/1000000)⟩⟩, ⟨.polynomial 53, [16, 46, 80], ⟨148, true, (208549/500000)⟩⟩, ⟨.polynomial 54, [81, 22, 80], ⟨189, true, (77409/200000)⟩⟩, ⟨.polynomial 57, [1, 57], ⟨489, true, (166717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [81, 97, 15, 46, 6, 37, 87], ⟨579, true, (2557/15625)⟩⟩]
def state15 : List Endpoint := [⟨579, true, (2557/15625)⟩, ⟨489, true, (166717/1000000)⟩, ⟨189, true, (77409/200000)⟩, ⟨148, true, (208549/500000)⟩, ⟨123, true, (355791/1000000)⟩, ⟨235, true, (193437/500000)⟩, ⟨58, true, (513637/1000000)⟩, ⟨59, true, (175591/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [81, 95, 53, 47, 8, 97, 89], ⟨478, true, (128361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [81, 95, 111, 25, 113, 100, 91], ⟨456, true, (67663/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [82, 96, 112, 26, 9, 40, 88], ⟨569, true, (82611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [83, 97, 113, 27, 33, 96, 87], ⟨678, true, (1618/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [84, 98, 114, 28, 49, 95, 6], ⟨689, true, (22909/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [81, 32, 115, 116, 122, 10, 9], ⟨236, true, (34517/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [82, 33, 116, 117, 55, 24, 46], ⟨267, true, (81541/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [81, 4, 115, 118, 13, 52], ⟨68, true, (184341/1000000)⟩⟩]
def state16 : List Endpoint := [⟨68, true, (184341/1000000)⟩, ⟨267, true, (81541/500000)⟩, ⟨236, true, (34517/200000)⟩, ⟨689, true, (22909/62500)⟩, ⟨678, true, (1618/15625)⟩, ⟨569, true, (82611/500000)⟩, ⟨456, true, (67663/500000)⟩, ⟨478, true, (128361/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨68, true, (184341/1000000)⟩, ⟨267, true, (81541/500000)⟩, ⟨236, true, (34517/200000)⟩, ⟨689, true, (22909/62500)⟩, ⟨678, true, (1618/15625)⟩, ⟨569, true, (82611/500000)⟩, ⟨456, true, (67663/500000)⟩, ⟨478, true, (128361/1000000)⟩, ⟨579, true, (2557/15625)⟩, ⟨489, true, (166717/1000000)⟩, ⟨189, true, (77409/200000)⟩, ⟨123, true, (355791/1000000)⟩, ⟨39, true, (107721/250000)⟩, ⟨13, true, (338831/1000000)⟩, ⟨278, true, (74529/500000)⟩, ⟨578, true, (47007/500000)⟩, ⟨168, true, (124927/1000000)⟩, ⟨256, true, (186851/1000000)⟩, ⟨479, true, (77827/500000)⟩, ⟨147, true, (50187/250000)⟩, ⟨46, true, (103177/1000000)⟩, ⟨179, true, (40209/200000)⟩, ⟨138, true, (172667/1000000)⟩, ⟨38, true, (919/8000)⟩, ⟨25, true, (120961/500000)⟩, ⟨356, true, (80547/200000)⟩, ⟨234, true, (344423/1000000)⟩, ⟨237, true, (158423/1000000)⟩, ⟨167, true, (101743/1000000)⟩, ⟨457, true, (4117/40000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨359, false, (707783/1000000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨128, false, (161974391929/200000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨248, false, (161399659709/250000000000)⟩, ⟨124, false, (217151/250000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨48, false, (185873/250000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨34, false, (4068153573/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (86685619443/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 17, 18, 19, 20, 21, 22, 23, 28, 31, 33, 39, 40, 45, 47, 50, 56, 59, 62, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [44, 3, 78, 0, 44], ⟨68, false, (25959/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [44, 70, 76, 28, 25, 84, 83], ⟨57, true, (50781/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [45, 71, 77, 29, 19, 27, 8], ⟨567, true, (181269/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [43, 10, 17, 78, 88, 23, 3], ⟨67, true, (108507/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [40, 60, 75, 77, 81, 26, 66], ⟨368, true, (72729/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [38, 13, 68, 71, 92, 29, 89], ⟨27, true, (137007/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [38, 61, 13, 25, 32, 17, 83], ⟨237, true, (169819/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [38, 62, 22, 65, 32, 72, 2], ⟨367, true, (36013/250000)⟩⟩]
def state17 : List Endpoint := [⟨367, true, (36013/250000)⟩, ⟨237, true, (169819/1000000)⟩, ⟨27, true, (137007/1000000)⟩, ⟨368, true, (72729/500000)⟩, ⟨67, true, (108507/1000000)⟩, ⟨567, true, (181269/1000000)⟩, ⟨57, true, (50781/200000)⟩, ⟨68, false, (25959/62500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [38, 62, 29, 63, 21, 31, 20], ⟨37, true, (24581/125000)⟩⟩, ⟨.polynomial 60, [5, 13], ⟨89, true, (718909/1000000)⟩⟩, ⟨.polynomial 61, [91, 88, 15], ⟨59, true, (175611/500000)⟩⟩, ⟨.polynomial 81, [91, 11, 27], ⟨18, true, (100567/250000)⟩⟩, ⟨.polynomial 62, [5, 87, 81], ⟨234, true, (355819/1000000)⟩⟩, ⟨.polynomial 63, [15, 86, 78], ⟨123, true, (71717/200000)⟩⟩, ⟨.polynomial 64, [87, 15, 42], ⟨127, true, (14313/40000)⟩⟩, ⟨.polynomial 65, [81, 7, 12], ⟨356, true, (418321/1000000)⟩⟩]
def state18 : List Endpoint := [⟨356, true, (418321/1000000)⟩, ⟨127, true, (14313/40000)⟩, ⟨123, true, (71717/200000)⟩, ⟨234, true, (355819/1000000)⟩, ⟨18, true, (100567/250000)⟩, ⟨59, true, (175611/500000)⟩, ⟨89, true, (718909/1000000)⟩, ⟨37, true, (24581/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 66, [82, 79, 24], ⟨359, true, (21853/62500)⟩⟩, ⟨.polynomial 82, [14, 32, 21], ⟨568, true, (75767/200000)⟩⟩, ⟨.polynomial 2, [105, 7, 102, 101, 68], ⟨25, true, (121253/500000)⟩⟩, ⟨.polynomial 3, [106, 9, 103, 42, 69], ⟨28, true, (119951/1000000)⟩⟩, ⟨.polynomial 6, [7, 92, 6, 94, 61], ⟨239, true, (146611/500000)⟩⟩, ⟨.polynomial 83, [102, 24, 99, 3, 20], ⟨569, true, (83449/500000)⟩⟩, ⟨.polynomial 14, [2, 84, 12, 99, 57], ⟨38, true, (11613/100000)⟩⟩, ⟨.polynomial 68, [0, 33, 11, 85, 67], ⟨138, true, (179657/1000000)⟩⟩]
def state19 : List Endpoint := [⟨138, true, (179657/1000000)⟩, ⟨38, true, (11613/100000)⟩, ⟨569, true, (83449/500000)⟩, ⟨239, true, (146611/500000)⟩, ⟨28, true, (119951/1000000)⟩, ⟨25, true, (121253/500000)⟩, ⟨568, true, (75767/200000)⟩, ⟨359, true, (21853/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 15, [12, 78, 14, 79, 54], ⟨78, true, (2653/15625)⟩⟩, ⟨.polynomial 69, [14, 34, 15, 84, 73], ⟨589, true, (19513/125000)⟩⟩, ⟨.polynomial 22, [101, 16, 44, 6, 100, 1, 75], ⟨279, true, (214019/1000000)⟩⟩, ⟨.polynomial 70, [94, 105, 92, 16, 11, 106, 77], ⟨156, true, (151611/1000000)⟩⟩, ⟨.polynomial 27, [83, 102, 82, 104, 38, 103, 68], ⟨179, true, (40601/200000)⟩⟩, ⟨.polynomial 71, [112, 102, 13, 115, 110, 15, 68], ⟨36, true, (78009/500000)⟩⟩, ⟨.polynomial 84, [100, 15, 91, 23, 97, 105, 64], ⟨257, true, (34687/250000)⟩⟩, ⟨.polynomial 30, [107, 97, 16, 101, 106, 98, 73], ⟨147, true, (205797/1000000)⟩⟩]
def state20 : List Endpoint := [⟨147, true, (205797/1000000)⟩, ⟨257, true, (34687/250000)⟩, ⟨36, true, (78009/500000)⟩, ⟨179, true, (40601/200000)⟩, ⟨156, true, (151611/1000000)⟩, ⟨279, true, (214019/1000000)⟩, ⟨589, true, (19513/125000)⟩, ⟨78, true, (2653/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨147, true, (205797/1000000)⟩, ⟨257, true, (34687/250000)⟩, ⟨36, true, (78009/500000)⟩, ⟨179, true, (40601/200000)⟩, ⟨156, true, (151611/1000000)⟩, ⟨279, true, (214019/1000000)⟩, ⟨589, true, (19513/125000)⟩, ⟨78, true, (2653/15625)⟩, ⟨138, true, (179657/1000000)⟩, ⟨38, true, (11613/100000)⟩, ⟨569, true, (83449/500000)⟩, ⟨239, true, (146611/500000)⟩, ⟨28, true, (119951/1000000)⟩, ⟨25, true, (121253/500000)⟩, ⟨359, true, (21853/62500)⟩, ⟨356, true, (418321/1000000)⟩, ⟨127, true, (14313/40000)⟩, ⟨123, true, (71717/200000)⟩, ⟨234, true, (355819/1000000)⟩, ⟨59, true, (175611/500000)⟩, ⟨89, true, (718909/1000000)⟩, ⟨37, true, (24581/125000)⟩, ⟨237, true, (169819/1000000)⟩, ⟨27, true, (137007/1000000)⟩, ⟨57, true, (50781/200000)⟩, ⟨689, true, (22909/62500)⟩, ⟨478, true, (128361/1000000)⟩, ⟨479, true, (77827/500000)⟩, ⟨167, true, (101743/1000000)⟩, ⟨457, true, (4117/40000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨359, false, (707783/1000000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨128, false, (161974391929/200000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨248, false, (161399659709/250000000000)⟩, ⟨124, false, (217151/250000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨48, false, (185873/250000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨34, false, (4068153573/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (86685619443/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 30, 35, 39, 50, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 36, [12, 27, 20, 75, 84, 26, 35], ⟨47, true, (140459/1000000)⟩⟩, ⟨.polynomial 76, [7, 0, 21, 30, 20, 27, 47], ⟨479, true, (161167/1000000)⟩⟩, ⟨.polynomial 77, [89, 12, 13, 83, 86, 17, 52], ⟨256, true, (193437/1000000)⟩⟩, ⟨.polynomial 37, [12, 59, 65, 83, 23, 68, 53], ⟨168, true, (125647/1000000)⟩⟩, ⟨.polynomial 85, [21, 29, 12, 75, 81, 60, 41], ⟨369, true, (193603/1000000)⟩⟩, ⟨.polynomial 78, [87, 59, 64, 12, 24, 31, 53], ⟨578, true, (1521/15625)⟩⟩, ⟨.polynomial 39, [24, 61, 82, 70, 23, 32, 40], ⟨278, true, (154127/1000000)⟩⟩, ⟨.polynomial 40, [9, 87, 72], ⟨13, true, (171009/500000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (171009/500000)⟩, ⟨278, true, (154127/1000000)⟩, ⟨578, true, (1521/15625)⟩, ⟨369, true, (193603/1000000)⟩, ⟨168, true, (125647/1000000)⟩, ⟨256, true, (193437/1000000)⟩, ⟨479, true, (161167/1000000)⟩, ⟨47, true, (140459/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 79, [10, 86, 3], ⟨39, true, (442621/1000000)⟩⟩, ⟨.polynomial 42, [8, 16, 35], ⟨48, true, (109653/250000)⟩⟩, ⟨.polynomial 44, [91, 88, 20], ⟨59, true, (176449/500000)⟩⟩, ⟨.polynomial 80, [35, 18, 5], ⟨58, true, (521041/1000000)⟩⟩, ⟨.polynomial 49, [34, 13, 78], ⟨235, true, (401567/1000000)⟩⟩, ⟨.polynomial 86, [14, 6, 7], ⟨258, true, (390219/1000000)⟩⟩, ⟨.polynomial 87, [7, 19, 68], ⟨289, true, (230573/500000)⟩⟩, ⟨.polynomial 53, [15, 41, 70], ⟨148, true, (213579/500000)⟩⟩]
def state22 : List Endpoint := [⟨148, true, (213579/500000)⟩, ⟨289, true, (230573/500000)⟩, ⟨258, true, (390219/1000000)⟩, ⟨235, true, (401567/1000000)⟩, ⟨58, true, (521041/1000000)⟩, ⟨59, true, (176449/500000)⟩, ⟨48, true, (109653/250000)⟩, ⟨39, true, (442621/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 54, [71, 19, 70], ⟨189, true, (77801/200000)⟩⟩, ⟨.polynomial 57, [1, 47], ⟨489, true, (85369/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [71, 87, 17, 39, 7, 32, 77], ⟨579, true, (41753/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [71, 85, 43, 40, 9, 87, 79], ⟨478, true, (16217/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [71, 85, 100, 22, 102, 90, 81], ⟨456, true, (135357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 86, 101, 23, 28, 85, 76], ⟨678, true, (51989/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [73, 87, 102, 24, 42, 84, 5], ⟨689, true, (92069/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [70, 27, 103, 104, 110, 10, 40], ⟨236, true, (35017/200000)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (35017/200000)⟩, ⟨689, true, (92069/250000)⟩, ⟨678, true, (51989/500000)⟩, ⟨456, true, (135357/1000000)⟩, ⟨478, true, (16217/125000)⟩, ⟨579, true, (41753/250000)⟩, ⟨489, true, (85369/500000)⟩, ⟨189, true, (77801/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [71, 28, 104, 105, 47, 25, 40], ⟨267, true, (6753/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [70, 35, 103, 106, 13, 45], ⟨68, true, (186223/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [71, 36, 104, 107, 38, 12, 11], ⟨268, true, (26473/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [71, 4, 105, 1, 71], ⟨68, false, (103403/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [71, 97, 103, 50, 41, 111, 110], ⟨57, true, (253989/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [72, 98, 104, 51, 26, 44, 8], ⟨567, true, (36897/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [68, 24, 23, 31, 115, 111, 4], ⟨67, true, (108893/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [67, 87, 102, 104, 108, 39, 93], ⟨368, true, (73419/500000)⟩⟩]
def state24 : List Endpoint := [⟨368, true, (73419/500000)⟩, ⟨67, true, (108893/1000000)⟩, ⟨567, true, (36897/200000)⟩, ⟨57, true, (253989/1000000)⟩, ⟨68, false, (103403/250000)⟩, ⟨268, true, (26473/125000)⟩, ⟨68, true, (186223/1000000)⟩, ⟨267, true, (6753/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨368, true, (73419/500000)⟩, ⟨67, true, (108893/1000000)⟩, ⟨567, true, (36897/200000)⟩, ⟨57, true, (253989/1000000)⟩, ⟨68, false, (103403/250000)⟩, ⟨268, true, (26473/125000)⟩, ⟨68, true, (186223/1000000)⟩, ⟨267, true, (6753/40000)⟩, ⟨236, true, (35017/200000)⟩, ⟨689, true, (92069/250000)⟩, ⟨678, true, (51989/500000)⟩, ⟨478, true, (16217/125000)⟩, ⟨579, true, (41753/250000)⟩, ⟨489, true, (85369/500000)⟩, ⟨189, true, (77801/200000)⟩, ⟨59, true, (176449/500000)⟩, ⟨39, true, (442621/1000000)⟩, ⟨13, true, (171009/500000)⟩, ⟨578, true, (1521/15625)⟩, ⟨168, true, (125647/1000000)⟩, ⟨479, true, (161167/1000000)⟩, ⟨147, true, (205797/1000000)⟩, ⟨179, true, (40601/200000)⟩, ⟨38, true, (11613/100000)⟩, ⟨25, true, (121253/500000)⟩, ⟨356, true, (418321/1000000)⟩, ⟨123, true, (71717/200000)⟩, ⟨234, true, (355819/1000000)⟩, ⟨167, true, (101743/1000000)⟩, ⟨457, true, (4117/40000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨359, false, (707783/1000000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨128, false, (161974391929/200000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨248, false, (161399659709/250000000000)⟩, ⟨124, false, (217151/250000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨48, false, (185873/250000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨34, false, (4068153573/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (86685619443/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 21, 23, 24, 26, 28, 30, 32, 35, 41, 45, 47, 49, 50, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [33, 12, 63, 66, 87, 24, 84], ⟨27, true, (34271/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [33, 56, 12, 22, 28, 27, 78], ⟨237, true, (86109/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [33, 57, 20, 60, 27, 67, 2], ⟨367, true, (73123/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [33, 57, 25, 58, 20, 26, 19], ⟨37, true, (199783/1000000)⟩⟩, ⟨.polynomial 60, [5, 14], ⟨89, true, (719721/1000000)⟩⟩, ⟨.polynomial 81, [85, 11, 24], ⟨18, true, (40487/100000)⟩⟩, ⟨.polynomial 62, [4, 81, 75], ⟨234, true, (179109/500000)⟩⟩, ⟨.polynomial 63, [15, 80, 72], ⟨123, true, (72217/200000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (72217/200000)⟩, ⟨234, true, (179109/500000)⟩, ⟨18, true, (40487/100000)⟩, ⟨89, true, (719721/1000000)⟩, ⟨37, true, (199783/1000000)⟩, ⟨367, true, (73123/500000)⟩, ⟨237, true, (86109/500000)⟩, ⟨27, true, (34271/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 64, [81, 15, 36], ⟨127, true, (22723/62500)⟩⟩, ⟨.polynomial 1, [82, 14, 28], ⟨128, true, (430431/1000000)⟩⟩, ⟨.polynomial 65, [76, 7, 12], ⟨356, true, (423731/1000000)⟩⟩, ⟨.polynomial 66, [77, 74, 23], ⟨359, true, (88253/250000)⟩⟩, ⟨.polynomial 82, [14, 30, 22], ⟨568, true, (385807/1000000)⟩⟩, ⟨.polynomial 2, [100, 28, 97, 96, 63], ⟨25, true, (48539/200000)⟩⟩, ⟨.polynomial 3, [101, 9, 98, 37, 64], ⟨28, true, (120467/1000000)⟩⟩, ⟨.polynomial 6, [8, 87, 7, 89, 56], ⟨239, true, (7381/25000)⟩⟩]
def state26 : List Endpoint := [⟨239, true, (7381/25000)⟩, ⟨28, true, (120467/1000000)⟩, ⟨25, true, (48539/200000)⟩, ⟨568, true, (385807/1000000)⟩, ⟨359, true, (88253/250000)⟩, ⟨356, true, (423731/1000000)⟩, ⟨128, true, (430431/1000000)⟩, ⟨127, true, (22723/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 83, [97, 25, 94, 3, 20], ⟨569, true, (84777/500000)⟩⟩, ⟨.polynomial 14, [2, 79, 12, 94, 52], ⟨38, true, (3637/31250)⟩⟩, ⟨.polynomial 15, [12, 72, 13, 73, 48], ⟨78, true, (170309/1000000)⟩⟩, ⟨.polynomial 16, [96, 33, 9, 81, 54], ⟨138, true, (180887/1000000)⟩⟩, ⟨.polynomial 69, [35, 33, 15, 79, 68], ⟨589, true, (19789/125000)⟩⟩, ⟨.polynomial 22, [96, 16, 41, 6, 95, 2, 70], ⟨279, true, (3366/15625)⟩⟩, ⟨.polynomial 70, [89, 100, 87, 37, 11, 101, 72], ⟨156, true, (15241/100000)⟩⟩, ⟨.polynomial 27, [78, 97, 77, 99, 37, 98, 63], ⟨179, true, (203287/1000000)⟩⟩]
def state27 : List Endpoint := [⟨179, true, (203287/1000000)⟩, ⟨156, true, (15241/100000)⟩, ⟨279, true, (3366/15625)⟩, ⟨589, true, (19789/125000)⟩, ⟨138, true, (180887/1000000)⟩, ⟨78, true, (170309/1000000)⟩, ⟨38, true, (3637/31250)⟩, ⟨569, true, (84777/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 71, [107, 97, 13, 110, 105, 16, 63], ⟨36, true, (31383/200000)⟩⟩, ⟨.polynomial 84, [95, 16, 86, 23, 92, 100, 59], ⟨257, true, (69969/500000)⟩⟩, ⟨.polynomial 30, [102, 92, 17, 96, 101, 93, 68], ⟨147, true, (206763/1000000)⟩⟩, ⟨.polynomial 36, [12, 47, 22, 102, 111, 38, 62], ⟨47, true, (35463/250000)⟩⟩, ⟨.polynomial 76, [7, 0, 23, 57, 43, 39, 74], ⟨479, true, (162669/1000000)⟩⟩, ⟨.polynomial 77, [116, 12, 13, 110, 113, 18, 79], ⟨256, true, (97897/500000)⟩⟩, ⟨.polynomial 37, [12, 86, 92, 110, 25, 95, 80], ⟨168, true, (15721/125000)⟩⟩, ⟨.polynomial 85, [23, 40, 11, 102, 108, 87, 68], ⟨369, true, (3057/15625)⟩⟩]
def state28 : List Endpoint := [⟨369, true, (3057/15625)⟩, ⟨168, true, (15721/125000)⟩, ⟨256, true, (97897/500000)⟩, ⟨479, true, (162669/1000000)⟩, ⟨47, true, (35463/250000)⟩, ⟨147, true, (206763/1000000)⟩, ⟨257, true, (69969/500000)⟩, ⟨36, true, (31383/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 78, [114, 86, 91, 13, 47, 43, 80], ⟨578, true, (24569/250000)⟩⟩, ⟨.polynomial 39, [26, 88, 109, 97, 25, 44, 67], ⟨278, true, (38831/250000)⟩⟩, ⟨.polynomial 40, [9, 114, 99], ⟨13, true, (68583/200000)⟩⟩, ⟨.polynomial 79, [10, 113, 3], ⟨39, true, (445563/1000000)⟩⟩, ⟨.polynomial 42, [8, 17, 47], ⟨48, true, (441897/1000000)⟩⟩, ⟨.polynomial 44, [118, 115, 20], ⟨59, true, (177777/500000)⟩⟩, ⟨.polynomial 80, [41, 19, 5], ⟨58, true, (261287/500000)⟩⟩, ⟨.polynomial 49, [37, 13, 105], ⟨235, true, (101289/250000)⟩⟩]
def state29 : List Endpoint := [⟨235, true, (101289/250000)⟩, ⟨58, true, (261287/500000)⟩, ⟨59, true, (177777/500000)⟩, ⟨48, true, (441897/1000000)⟩, ⟨39, true, (445563/1000000)⟩, ⟨13, true, (68583/200000)⟩, ⟨278, true, (38831/250000)⟩, ⟨578, true, (24569/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨235, true, (101289/250000)⟩, ⟨58, true, (261287/500000)⟩, ⟨59, true, (177777/500000)⟩, ⟨48, true, (441897/1000000)⟩, ⟨39, true, (445563/1000000)⟩, ⟨13, true, (68583/200000)⟩, ⟨278, true, (38831/250000)⟩, ⟨578, true, (24569/250000)⟩, ⟨168, true, (15721/125000)⟩, ⟨256, true, (97897/500000)⟩, ⟨479, true, (162669/1000000)⟩, ⟨47, true, (35463/250000)⟩, ⟨147, true, (206763/1000000)⟩, ⟨257, true, (69969/500000)⟩, ⟨36, true, (31383/200000)⟩, ⟨179, true, (203287/1000000)⟩, ⟨156, true, (15241/100000)⟩, ⟨279, true, (3366/15625)⟩, ⟨138, true, (180887/1000000)⟩, ⟨78, true, (170309/1000000)⟩, ⟨38, true, (3637/31250)⟩, ⟨569, true, (84777/500000)⟩, ⟨28, true, (120467/1000000)⟩, ⟨25, true, (48539/200000)⟩, ⟨359, true, (88253/250000)⟩, ⟨356, true, (423731/1000000)⟩, ⟨127, true, (22723/62500)⟩, ⟨123, true, (72217/200000)⟩, ⟨234, true, (179109/500000)⟩, ⟨89, true, (719721/1000000)⟩, ⟨37, true, (199783/1000000)⟩, ⟨237, true, (86109/500000)⟩, ⟨27, true, (34271/250000)⟩, ⟨57, true, (253989/1000000)⟩, ⟨478, true, (16217/125000)⟩, ⟨167, true, (101743/1000000)⟩, ⟨457, true, (4117/40000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨359, false, (707783/1000000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨128, false, (161974391929/200000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨248, false, (161399659709/250000000000)⟩, ⟨124, false, (217151/250000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨48, false, (185873/250000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨34, false, (4068153573/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (86685619443/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 35, 36, 38, 39, 43, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 86, [13, 6, 7], ⟨258, true, (196769/500000)⟩⟩, ⟨.polynomial 87, [7, 18, 62], ⟨289, true, (115937/250000)⟩⟩, ⟨.polynomial 53, [14, 36, 64], ⟨148, true, (429499/1000000)⟩⟩, ⟨.polynomial 54, [65, 18, 64], ⟨189, true, (389287/1000000)⟩⟩, ⟨.polynomial 57, [1, 41], ⟨489, true, (171673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [65, 81, 16, 35, 7, 29, 71], ⟨579, true, (84171/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [65, 79, 39, 36, 9, 81, 73], ⟨478, true, (65043/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [65, 79, 94, 21, 96, 84, 75], ⟨456, true, (27073/200000)⟩⟩]
def state30 : List Endpoint := [⟨456, true, (27073/200000)⟩, ⟨478, true, (65043/500000)⟩, ⟨579, true, (84171/500000)⟩, ⟨489, true, (171673/1000000)⟩, ⟨189, true, (389287/1000000)⟩, ⟨148, true, (429499/1000000)⟩, ⟨289, true, (115937/250000)⟩, ⟨258, true, (196769/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [66, 80, 95, 22, 27, 79, 70], ⟨678, true, (26013/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 81, 96, 23, 38, 78, 5], ⟨689, true, (92153/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [64, 26, 97, 98, 104, 10, 37], ⟨236, true, (35191/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [65, 27, 98, 99, 43, 24, 37], ⟨267, true, (169871/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [64, 33, 97, 100, 13, 41], ⟨68, true, (7463/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [65, 34, 98, 101, 35, 12, 11], ⟨268, true, (106517/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [65, 4, 99, 1, 65], ⟨68, false, (103319/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [65, 91, 97, 46, 38, 105, 104], ⟨57, true, (3969/15625)⟩⟩]
def state31 : List Endpoint := [⟨57, true, (3969/15625)⟩, ⟨68, false, (103319/250000)⟩, ⟨268, true, (106517/500000)⟩, ⟨68, true, (7463/40000)⟩, ⟨267, true, (169871/1000000)⟩, ⟨236, true, (35191/200000)⟩, ⟨689, true, (92153/250000)⟩, ⟨678, true, (26013/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [66, 92, 98, 47, 25, 41, 8], ⟨567, true, (18561/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [62, 24, 23, 30, 109, 105, 4], ⟨67, true, (10909/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [61, 81, 96, 98, 102, 36, 87], ⟨368, true, (147081/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [59, 13, 89, 92, 113, 42, 110], ⟨27, true, (137109/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [59, 82, 13, 32, 48, 47, 104], ⟨237, true, (4327/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 83, 28, 86, 46, 93, 2], ⟨367, true, (146937/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [59, 83, 37, 84, 27, 42, 26], ⟨37, true, (200541/1000000)⟩⟩, ⟨.polynomial 60, [5, 14], ⟨89, true, (89999/125000)⟩⟩]
def state32 : List Endpoint := [⟨89, true, (89999/125000)⟩, ⟨37, true, (200541/1000000)⟩, ⟨367, true, (146937/1000000)⟩, ⟨237, true, (4327/25000)⟩, ⟨27, true, (137109/1000000)⟩, ⟨368, true, (147081/1000000)⟩, ⟨67, true, (10909/100000)⟩, ⟨567, true, (18561/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨89, true, (89999/125000)⟩, ⟨37, true, (200541/1000000)⟩, ⟨367, true, (146937/1000000)⟩, ⟨237, true, (4327/25000)⟩, ⟨27, true, (137109/1000000)⟩, ⟨567, true, (18561/100000)⟩, ⟨57, true, (3969/15625)⟩, ⟨68, false, (103319/250000)⟩, ⟨268, true, (106517/500000)⟩, ⟨68, true, (7463/40000)⟩, ⟨267, true, (169871/1000000)⟩, ⟨236, true, (35191/200000)⟩, ⟨689, true, (92153/250000)⟩, ⟨678, true, (26013/250000)⟩, ⟨478, true, (65043/500000)⟩, ⟨579, true, (84171/500000)⟩, ⟨489, true, (171673/1000000)⟩, ⟨189, true, (389287/1000000)⟩, ⟨59, true, (177777/500000)⟩, ⟨578, true, (24569/250000)⟩, ⟨168, true, (15721/125000)⟩, ⟨479, true, (162669/1000000)⟩, ⟨38, true, (3637/31250)⟩, ⟨167, true, (101743/1000000)⟩, ⟨457, true, (4117/40000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨359, false, (707783/1000000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨128, false, (161974391929/200000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨248, false, (161399659709/250000000000)⟩, ⟨124, false, (217151/250000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨48, false, (185873/250000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨34, false, (4068153573/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (86685619443/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 26, 31, 32, 34, 44, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 81, [75, 9, 20], ⟨18, true, (405343/1000000)⟩⟩, ⟨.polynomial 62, [4, 71, 65], ⟨234, true, (8977/25000)⟩⟩, ⟨.polynomial 63, [13, 70, 62], ⟨123, true, (72391/200000)⟩⟩, ⟨.polynomial 64, [71, 13, 26], ⟨127, true, (182307/500000)⟩⟩, ⟨.polynomial 1, [72, 12, 24], ⟨128, true, (215901/500000)⟩⟩, ⟨.polynomial 65, [66, 7, 10], ⟨356, true, (425547/1000000)⟩⟩, ⟨.polynomial 66, [67, 64, 21], ⟨359, true, (177171/500000)⟩⟩, ⟨.polynomial 82, [12, 26, 20], ⟨568, true, (193969/500000)⟩⟩]
def state33 : List Endpoint := [⟨568, true, (193969/500000)⟩, ⟨359, true, (177171/500000)⟩, ⟨356, true, (425547/1000000)⟩, ⟨128, true, (215901/500000)⟩, ⟨127, true, (182307/500000)⟩, ⟨123, true, (72391/200000)⟩, ⟨234, true, (8977/25000)⟩, ⟨18, true, (405343/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 2, [90, 26, 87, 86, 53], ⟨25, true, (121497/500000)⟩⟩, ⟨.polynomial 3, [91, 9, 88, 31, 54], ⟨28, true, (15073/125000)⟩⟩, ⟨.polynomial 6, [8, 77, 7, 79, 46], ⟨239, true, (295951/1000000)⟩⟩, ⟨.polynomial 83, [87, 23, 84, 3, 18], ⟨569, true, (170247/1000000)⟩⟩, ⟨.polynomial 14, [2, 69, 12, 84, 42], ⟨38, true, (116451/1000000)⟩⟩, ⟨.polynomial 15, [12, 62, 13, 63, 38], ⟨78, true, (85211/500000)⟩⟩, ⟨.polynomial 16, [86, 31, 9, 71, 44], ⟨138, true, (2267/12500)⟩⟩, ⟨.polynomial 69, [33, 31, 15, 69, 58], ⟨589, true, (159321/1000000)⟩⟩]
def state34 : List Endpoint := [⟨589, true, (159321/1000000)⟩, ⟨138, true, (2267/12500)⟩, ⟨78, true, (85211/500000)⟩, ⟨38, true, (116451/1000000)⟩, ⟨569, true, (170247/1000000)⟩, ⟨239, true, (295951/1000000)⟩, ⟨28, true, (15073/125000)⟩, ⟨25, true, (121497/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 22, [86, 16, 37, 6, 85, 2, 60], ⟨279, true, (13487/62500)⟩⟩, ⟨.polynomial 70, [79, 90, 77, 35, 11, 91, 62], ⟨156, true, (30583/200000)⟩⟩, ⟨.polynomial 27, [68, 87, 67, 89, 35, 88, 53], ⟨179, true, (3177/15625)⟩⟩, ⟨.polynomial 71, [97, 87, 13, 100, 95, 16, 53], ⟨36, true, (157219/1000000)⟩⟩, ⟨.polynomial 84, [85, 16, 76, 23, 82, 90, 49], ⟨257, true, (140219/1000000)⟩⟩, ⟨.polynomial 30, [92, 82, 17, 86, 91, 83, 58], ⟨147, true, (10347/50000)⟩⟩, ⟨.polynomial 36, [12, 43, 22, 92, 101, 36, 52], ⟨47, true, (71113/500000)⟩⟩, ⟨.polynomial 76, [7, 0, 23, 47, 41, 37, 64], ⟨479, true, (163469/1000000)⟩⟩]
def state35 : List Endpoint := [⟨479, true, (163469/1000000)⟩, ⟨47, true, (71113/500000)⟩, ⟨147, true, (10347/50000)⟩, ⟨257, true, (140219/1000000)⟩, ⟨36, true, (157219/1000000)⟩, ⟨179, true, (3177/15625)⟩, ⟨156, true, (30583/200000)⟩, ⟨279, true, (13487/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 77, [106, 12, 13, 100, 103, 18, 69], ⟨256, true, (196567/1000000)⟩⟩, ⟨.polynomial 37, [12, 76, 82, 100, 25, 85, 70], ⟨168, true, (62903/500000)⟩⟩, ⟨.polynomial 85, [23, 38, 11, 92, 98, 77, 58], ⟨369, true, (24531/125000)⟩⟩, ⟨.polynomial 78, [104, 76, 81, 13, 45, 41, 70], ⟨578, true, (98873/1000000)⟩⟩, ⟨.polynomial 39, [26, 78, 99, 87, 25, 42, 57], ⟨278, true, (155693/1000000)⟩⟩, ⟨.polynomial 40, [9, 104, 89], ⟨13, true, (343219/1000000)⟩⟩, ⟨.polynomial 79, [10, 103, 3], ⟨39, true, (446467/1000000)⟩⟩, ⟨.polynomial 42, [8, 17, 45], ⟨48, true, (221367/500000)⟩⟩]
def state36 : List Endpoint := [⟨48, true, (221367/500000)⟩, ⟨39, true, (446467/1000000)⟩, ⟨13, true, (343219/1000000)⟩, ⟨278, true, (155693/1000000)⟩, ⟨578, true, (98873/1000000)⟩, ⟨369, true, (24531/125000)⟩, ⟨168, true, (62903/500000)⟩, ⟨256, true, (196567/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 44, [108, 105, 20], ⟨59, true, (356247/1000000)⟩⟩, ⟨.polynomial 80, [39, 19, 5], ⟨58, true, (523311/1000000)⟩⟩, ⟨.polynomial 49, [37, 13, 95], ⟨235, true, (406299/1000000)⟩⟩, ⟨.polynomial 86, [14, 6, 7], ⟨258, true, (78957/200000)⟩⟩, ⟨.polynomial 87, [7, 19, 85], ⟨289, true, (92897/200000)⟩⟩, ⟨.polynomial 53, [15, 51, 87], ⟨148, true, (215013/500000)⟩⟩, ⟨.polynomial 54, [88, 19, 87], ⟨189, true, (24333/62500)⟩⟩, ⟨.polynomial 57, [1, 64], ⟨489, true, (42971/250000)⟩⟩]
def state37 : List Endpoint := [⟨489, true, (42971/250000)⟩, ⟨189, true, (24333/62500)⟩, ⟨148, true, (215013/500000)⟩, ⟨289, true, (92897/200000)⟩, ⟨258, true, (78957/200000)⟩, ⟨235, true, (406299/1000000)⟩, ⟨58, true, (523311/1000000)⟩, ⟨59, true, (356247/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [88, 104, 17, 41, 7, 33, 94], ⟨579, true, (168773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [88, 102, 47, 42, 9, 104, 96], ⟨478, true, (5207/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [88, 102, 117, 22, 119, 107, 98], ⟨456, true, (16921/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [89, 103, 118, 23, 29, 102, 93], ⟨678, true, (26017/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [90, 104, 119, 24, 44, 101, 5], ⟨689, true, (46089/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [87, 27, 120, 121, 127, 10, 42], ⟨236, true, (176243/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [88, 28, 121, 122, 50, 25, 42], ⟨267, true, (170079/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [87, 35, 120, 123, 13, 47], ⟨68, true, (186727/1000000)⟩⟩]
def state38 : List Endpoint := [⟨68, true, (186727/1000000)⟩, ⟨267, true, (170079/1000000)⟩, ⟨236, true, (176243/1000000)⟩, ⟨689, true, (46089/125000)⟩, ⟨678, true, (26017/250000)⟩, ⟨456, true, (16921/125000)⟩, ⟨478, true, (5207/40000)⟩, ⟨579, true, (168773/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨68, true, (186727/1000000)⟩, ⟨267, true, (170079/1000000)⟩, ⟨236, true, (176243/1000000)⟩, ⟨689, true, (46089/125000)⟩, ⟨678, true, (26017/250000)⟩, ⟨456, true, (16921/125000)⟩, ⟨478, true, (5207/40000)⟩, ⟨579, true, (168773/1000000)⟩, ⟨489, true, (42971/250000)⟩, ⟨189, true, (24333/62500)⟩, ⟨289, true, (92897/200000)⟩, ⟨258, true, (78957/200000)⟩, ⟨59, true, (356247/1000000)⟩, ⟨39, true, (446467/1000000)⟩, ⟨13, true, (343219/1000000)⟩, ⟨278, true, (155693/1000000)⟩, ⟨578, true, (98873/1000000)⟩, ⟨168, true, (62903/500000)⟩, ⟨256, true, (196567/1000000)⟩, ⟨479, true, (163469/1000000)⟩, ⟨147, true, (10347/50000)⟩, ⟨257, true, (140219/1000000)⟩, ⟨179, true, (3177/15625)⟩, ⟨138, true, (2267/12500)⟩, ⟨38, true, (116451/1000000)⟩, ⟨569, true, (170247/1000000)⟩, ⟨28, true, (15073/125000)⟩, ⟨25, true, (121497/500000)⟩, ⟨356, true, (425547/1000000)⟩, ⟨123, true, (72391/200000)⟩, ⟨234, true, (8977/25000)⟩, ⟨237, true, (4327/25000)⟩, ⟨167, true, (101743/1000000)⟩, ⟨457, true, (4117/40000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨359, false, (707783/1000000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨128, false, (161974391929/200000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨248, false, (161399659709/250000000000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨48, false, (185873/250000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨34, false, (4068153573/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (86685619443/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 33, 35, 36, 38, 39, 42, 45, 46, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [48, 25, 81, 84, 26, 11, 10], ⟨268, true, (106707/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [48, 4, 82, 1, 48], ⟨68, false, (51647/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [48, 74, 80, 33, 29, 88, 87], ⟨57, true, (254059/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [49, 75, 81, 34, 21, 31, 8], ⟨567, true, (37197/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [46, 20, 19, 25, 92, 88, 4], ⟨67, true, (27287/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [45, 64, 79, 81, 85, 28, 70], ⟨368, true, (73587/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [43, 13, 72, 75, 96, 33, 93], ⟨27, true, (34287/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [43, 65, 13, 27, 37, 36, 87], ⟨237, true, (43343/250000)⟩⟩]
def state39 : List Endpoint := [⟨237, true, (43343/250000)⟩, ⟨27, true, (34287/250000)⟩, ⟨368, true, (73587/500000)⟩, ⟨67, true, (27287/250000)⟩, ⟨567, true, (37197/200000)⟩, ⟨57, true, (254059/1000000)⟩, ⟨68, false, (51647/125000)⟩, ⟨268, true, (106707/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [43, 66, 24, 69, 36, 76, 2], ⟨367, true, (147173/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [43, 66, 31, 67, 23, 33, 22], ⟨37, true, (200771/1000000)⟩⟩, ⟨.polynomial 60, [5, 14], ⟨89, true, (360033/500000)⟩⟩, ⟨.polynomial 81, [94, 11, 28], ⟨18, true, (405533/1000000)⟩⟩, ⟨.polynomial 62, [4, 90, 84], ⟨234, true, (89843/250000)⟩⟩, ⟨.polynomial 63, [15, 89, 81], ⟨123, true, (362243/1000000)⟩⟩, ⟨.polynomial 64, [90, 15, 46], ⟨127, true, (182411/500000)⟩⟩, ⟨.polynomial 1, [91, 14, 32], ⟨128, true, (21611/50000)⟩⟩]
def state40 : List Endpoint := [⟨128, true, (21611/50000)⟩, ⟨127, true, (182411/500000)⟩, ⟨123, true, (362243/1000000)⟩, ⟨234, true, (89843/250000)⟩, ⟨18, true, (405533/1000000)⟩, ⟨89, true, (360033/500000)⟩, ⟨37, true, (200771/1000000)⟩, ⟨367, true, (147173/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 65, [85, 7, 12], ⟨356, true, (213079/500000)⟩⟩, ⟨.polynomial 66, [86, 83, 24], ⟨359, true, (354773/1000000)⟩⟩, ⟨.polynomial 82, [14, 34, 22], ⟨568, true, (194463/500000)⟩⟩, ⟨.polynomial 2, [109, 31, 106, 105, 72], ⟨25, true, (243073/1000000)⟩⟩, ⟨.polynomial 3, [110, 9, 107, 44, 73], ⟨28, true, (24123/200000)⟩⟩, ⟨.polynomial 83, [105, 24, 102, 2, 19], ⟨569, true, (170533/1000000)⟩⟩, ⟨.polynomial 14, [1, 87, 11, 102, 61], ⟨38, true, (116469/1000000)⟩⟩, ⟨.polynomial 15, [11, 80, 12, 81, 57], ⟨78, true, (85231/500000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (85231/500000)⟩, ⟨38, true, (116469/1000000)⟩, ⟨569, true, (170533/1000000)⟩, ⟨28, true, (24123/200000)⟩, ⟨25, true, (243073/1000000)⟩, ⟨568, true, (194463/500000)⟩, ⟨359, true, (354773/1000000)⟩, ⟨356, true, (213079/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨78, true, (85231/500000)⟩, ⟨38, true, (116469/1000000)⟩, ⟨569, true, (170533/1000000)⟩, ⟨28, true, (24123/200000)⟩, ⟨25, true, (243073/1000000)⟩, ⟨568, true, (194463/500000)⟩, ⟨359, true, (354773/1000000)⟩, ⟨356, true, (213079/500000)⟩, ⟨128, true, (21611/50000)⟩, ⟨127, true, (182411/500000)⟩, ⟨123, true, (362243/1000000)⟩, ⟨234, true, (89843/250000)⟩, ⟨89, true, (360033/500000)⟩, ⟨37, true, (200771/1000000)⟩, ⟨237, true, (43343/250000)⟩, ⟨27, true, (34287/250000)⟩, ⟨57, true, (254059/1000000)⟩, ⟨689, true, (46089/125000)⟩, ⟨478, true, (5207/40000)⟩, ⟨489, true, (42971/250000)⟩, ⟨189, true, (24333/62500)⟩, ⟨289, true, (92897/200000)⟩, ⟨59, true, (356247/1000000)⟩, ⟨479, true, (163469/1000000)⟩, ⟨167, true, (101743/1000000)⟩, ⟨457, true, (4117/40000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨359, false, (707783/1000000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨128, false, (161974391929/200000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨248, false, (161399659709/250000000000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨48, false, (185873/250000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨34, false, (4068153573/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (86685619443/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 21, 27, 30, 32, 33, 34, 36, 43, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 16, [72, 20, 8, 57, 31], ⟨138, true, (181499/1000000)⟩⟩, ⟨.polynomial 69, [23, 20, 13, 55, 44], ⟨589, true, (159571/1000000)⟩⟩, ⟨.polynomial 22, [72, 14, 25, 5, 71, 2, 46], ⟨279, true, (215961/1000000)⟩⟩, ⟨.polynomial 70, [65, 76, 63, 25, 10, 77, 48], ⟨156, true, (76531/500000)⟩⟩, ⟨.polynomial 27, [54, 73, 53, 75, 24, 74, 40], ⟨179, true, (101667/500000)⟩⟩, ⟨.polynomial 71, [83, 73, 12, 86, 81, 15, 40], ⟨36, true, (157321/1000000)⟩⟩, ⟨.polynomial 84, [71, 15, 62, 20, 68, 76, 36], ⟨257, true, (140293/1000000)⟩⟩, ⟨.polynomial 30, [78, 68, 16, 72, 77, 69, 44], ⟨147, true, (8279/40000)⟩⟩]
def state42 : List Endpoint := [⟨147, true, (8279/40000)⟩, ⟨257, true, (140293/1000000)⟩, ⟨36, true, (157321/1000000)⟩, ⟨179, true, (101667/500000)⟩, ⟨156, true, (76531/500000)⟩, ⟨279, true, (215961/1000000)⟩, ⟨589, true, (159571/1000000)⟩, ⟨138, true, (181499/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 36, [11, 31, 20, 78, 87, 26, 39], ⟨47, true, (7119/50000)⟩⟩, ⟨.polynomial 76, [7, 0, 21, 34, 31, 27, 50], ⟨479, true, (81843/500000)⟩⟩, ⟨.polynomial 88, [13, 12, 31, 86, 89, 15, 49], ⟨256, true, (12307/62500)⟩⟩, ⟨.polynomial 37, [12, 62, 68, 86, 23, 71, 56], ⟨168, true, (15727/125000)⟩⟩, ⟨.polynomial 85, [22, 29, 11, 78, 84, 63, 45], ⟨369, true, (4911/25000)⟩⟩, ⟨.polynomial 78, [90, 62, 67, 13, 35, 31, 56], ⟨578, true, (99029/1000000)⟩⟩, ⟨.polynomial 39, [25, 64, 85, 73, 24, 32, 44], ⟨278, true, (38951/250000)⟩⟩, ⟨.polynomial 40, [9, 90, 75], ⟨13, true, (343321/1000000)⟩⟩]
def state43 : List Endpoint := [⟨13, true, (343321/1000000)⟩, ⟨278, true, (38951/250000)⟩, ⟨578, true, (99029/1000000)⟩, ⟨369, true, (4911/25000)⟩, ⟨168, true, (15727/125000)⟩, ⟨256, true, (12307/62500)⟩, ⟨479, true, (81843/500000)⟩, ⟨47, true, (7119/50000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 79, [10, 89, 3], ⟨39, true, (446761/1000000)⟩⟩, ⟨.polynomial 42, [8, 17, 35], ⟨48, true, (443017/1000000)⟩⟩, ⟨.polynomial 44, [94, 91, 20], ⟨59, true, (356533/1000000)⟩⟩, ⟨.polynomial 80, [35, 19, 5], ⟨58, true, (10471/20000)⟩⟩, ⟨.polynomial 49, [34, 13, 81], ⟨235, true, (81333/200000)⟩⟩, ⟨.polynomial 86, [14, 6, 7], ⟨258, true, (197563/500000)⟩⟩, ⟨.polynomial 87, [7, 19, 71], ⟨289, true, (92953/200000)⟩⟩, ⟨.polynomial 53, [15, 41, 73], ⟨148, true, (8603/20000)⟩⟩]
def state44 : List Endpoint := [⟨148, true, (8603/20000)⟩, ⟨289, true, (92953/200000)⟩, ⟨258, true, (197563/500000)⟩, ⟨235, true, (81333/200000)⟩, ⟨58, true, (10471/20000)⟩, ⟨59, true, (356533/1000000)⟩, ⟨48, true, (443017/1000000)⟩, ⟨39, true, (446761/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 54, [74, 19, 73], ⟨189, true, (194667/500000)⟩⟩, ⟨.polynomial 57, [1, 51], ⟨489, true, (85967/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [74, 90, 17, 39, 7, 32, 80], ⟨579, true, (168931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [74, 88, 43, 40, 9, 90, 82], ⟨478, true, (26041/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [74, 88, 103, 22, 105, 93, 84], ⟨456, true, (135369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [75, 89, 104, 23, 29, 88, 79], ⟨678, true, (52037/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [76, 90, 105, 24, 42, 87, 5], ⟨689, true, (184371/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [73, 27, 106, 107, 113, 10, 41], ⟨236, true, (176337/1000000)⟩⟩]
def state45 : List Endpoint := [⟨236, true, (176337/1000000)⟩, ⟨689, true, (184371/500000)⟩, ⟨678, true, (52037/500000)⟩, ⟨456, true, (135369/1000000)⟩, ⟨478, true, (26041/200000)⟩, ⟨579, true, (168931/1000000)⟩, ⟨489, true, (85967/500000)⟩, ⟨189, true, (194667/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [74, 28, 107, 108, 47, 25, 41], ⟨267, true, (170147/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [73, 35, 106, 109, 13, 45], ⟨68, true, (93387/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [74, 36, 107, 110, 37, 12, 11], ⟨268, true, (213529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [74, 4, 108, 1, 74], ⟨68, false, (206573/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [74, 100, 106, 50, 40, 114, 113], ⟨57, true, (254071/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [75, 101, 107, 51, 26, 44, 8], ⟨567, true, (186123/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [72, 24, 23, 31, 118, 114, 4], ⟨67, true, (21833/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [71, 90, 105, 107, 111, 38, 96], ⟨368, true, (73601/500000)⟩⟩]
def state46 : List Endpoint := [⟨368, true, (73601/500000)⟩, ⟨67, true, (21833/200000)⟩, ⟨567, true, (186123/1000000)⟩, ⟨57, true, (254071/1000000)⟩, ⟨68, false, (206573/500000)⟩, ⟨268, true, (213529/1000000)⟩, ⟨68, true, (93387/500000)⟩, ⟨267, true, (170147/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨368, true, (73601/500000)⟩, ⟨67, true, (21833/200000)⟩, ⟨567, true, (186123/1000000)⟩, ⟨57, true, (254071/1000000)⟩, ⟨68, false, (206573/500000)⟩, ⟨268, true, (213529/1000000)⟩, ⟨68, true, (93387/500000)⟩, ⟨267, true, (170147/1000000)⟩, ⟨236, true, (176337/1000000)⟩, ⟨689, true, (184371/500000)⟩, ⟨678, true, (52037/500000)⟩, ⟨478, true, (26041/200000)⟩, ⟨579, true, (168931/1000000)⟩, ⟨489, true, (85967/500000)⟩, ⟨189, true, (194667/500000)⟩, ⟨289, true, (92953/200000)⟩, ⟨59, true, (356533/1000000)⟩, ⟨39, true, (446761/1000000)⟩, ⟨13, true, (343321/1000000)⟩, ⟨578, true, (99029/1000000)⟩, ⟨168, true, (15727/125000)⟩, ⟨479, true, (81843/500000)⟩, ⟨147, true, (8279/40000)⟩, ⟨179, true, (101667/500000)⟩, ⟨38, true, (116469/1000000)⟩, ⟨25, true, (243073/1000000)⟩, ⟨356, true, (213079/500000)⟩, ⟨123, true, (362243/1000000)⟩, ⟨234, true, (89843/250000)⟩, ⟨167, true, (101743/1000000)⟩, ⟨457, true, (4117/40000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨359, false, (707783/1000000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨128, false, (161974391929/200000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨48, false, (185873/250000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨34, false, (4068153573/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (86685619443/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 21, 23, 24, 26, 28, 30, 32, 35, 41, 44, 47, 50, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [34, 12, 62, 65, 86, 25, 83], ⟨27, true, (68579/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [34, 55, 12, 23, 29, 28, 77], ⟨237, true, (17347/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [34, 56, 21, 59, 28, 66, 2], ⟨367, true, (147251/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [34, 56, 26, 57, 21, 27, 20], ⟨37, true, (200843/1000000)⟩⟩, ⟨.polynomial 60, [5, 14], ⟨89, true, (720089/1000000)⟩⟩, ⟨.polynomial 81, [84, 11, 25], ⟨18, true, (40559/100000)⟩⟩, ⟨.polynomial 62, [4, 80, 74], ⟨234, true, (35947/100000)⟩⟩, ⟨.polynomial 63, [15, 79, 71], ⟨123, true, (362337/1000000)⟩⟩]
def state47 : List Endpoint := [⟨123, true, (362337/1000000)⟩, ⟨234, true, (35947/100000)⟩, ⟨18, true, (40559/100000)⟩, ⟨89, true, (720089/1000000)⟩, ⟨37, true, (200843/1000000)⟩, ⟨367, true, (147251/1000000)⟩, ⟨237, true, (17347/100000)⟩, ⟨27, true, (68579/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 64, [80, 15, 37], ⟨127, true, (36489/100000)⟩⟩, ⟨.polynomial 1, [81, 14, 29], ⟨128, true, (86469/200000)⟩⟩, ⟨.polynomial 65, [75, 7, 12], ⟨356, true, (213187/500000)⟩⟩, ⟨.polynomial 66, [76, 73, 23], ⟨359, true, (354931/1000000)⟩⟩, ⟨.polynomial 82, [14, 31, 22], ⟨568, true, (194613/500000)⟩⟩, ⟨.polynomial 2, [99, 29, 96, 95, 62], ⟨25, true, (48621/200000)⟩⟩, ⟨.polynomial 3, [100, 9, 97, 38, 63], ⟨28, true, (7539/62500)⟩⟩, ⟨.polynomial 83, [95, 24, 92, 2, 19], ⟨569, true, (8531/50000)⟩⟩]
def state48 : List Endpoint := [⟨569, true, (8531/50000)⟩, ⟨28, true, (7539/62500)⟩, ⟨25, true, (48621/200000)⟩, ⟨568, true, (194613/500000)⟩, ⟨359, true, (354931/1000000)⟩, ⟨356, true, (213187/500000)⟩, ⟨128, true, (86469/200000)⟩, ⟨127, true, (36489/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 14, [1, 77, 11, 92, 52], ⟨38, true, (4659/40000)⟩⟩, ⟨.polynomial 15, [11, 70, 12, 71, 48], ⟨78, true, (85237/500000)⟩⟩, ⟨.polynomial 16, [94, 32, 8, 79, 54], ⟨138, true, (9077/50000)⟩⟩, ⟨.polynomial 69, [35, 32, 14, 77, 66], ⟨589, true, (79829/500000)⟩⟩, ⟨.polynomial 22, [94, 15, 41, 5, 93, 2, 68], ⟨279, true, (27001/125000)⟩⟩, ⟨.polynomial 70, [87, 98, 85, 37, 10, 99, 70], ⟨156, true, (76559/500000)⟩⟩, ⟨.polynomial 71, [104, 94, 11, 107, 102, 14, 62], ⟨36, true, (39339/250000)⟩⟩, ⟨.polynomial 84, [92, 14, 83, 21, 89, 97, 58], ⟨257, true, (140317/1000000)⟩⟩]
def state49 : List Endpoint := [⟨257, true, (140317/1000000)⟩, ⟨36, true, (39339/250000)⟩, ⟨156, true, (76559/500000)⟩, ⟨279, true, (27001/125000)⟩, ⟨589, true, (79829/500000)⟩, ⟨138, true, (9077/50000)⟩, ⟨78, true, (85237/500000)⟩, ⟨38, true, (4659/40000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 30, [99, 89, 15, 93, 98, 90, 65], ⟨147, true, (103493/500000)⟩⟩, ⟨.polynomial 36, [10, 46, 20, 99, 108, 36, 61], ⟨47, true, (17803/125000)⟩⟩, ⟨.polynomial 76, [6, 0, 21, 56, 42, 37, 71], ⟨479, true, (32753/200000)⟩⟩, ⟨.polynomial 88, [12, 11, 42, 107, 110, 14, 70], ⟨256, true, (197051/1000000)⟩⟩, ⟨.polynomial 37, [11, 83, 89, 107, 23, 92, 77], ⟨168, true, (125819/1000000)⟩⟩, ⟨.polynomial 85, [21, 38, 10, 99, 105, 84, 67], ⟨369, true, (196501/1000000)⟩⟩, ⟨.polynomial 78, [111, 83, 88, 12, 46, 41, 77], ⟨578, true, (9909/100000)⟩⟩, ⟨.polynomial 39, [24, 85, 106, 94, 23, 42, 66], ⟨278, true, (155841/1000000)⟩⟩]
def state50 : List Endpoint := [⟨278, true, (155841/1000000)⟩, ⟨578, true, (9909/100000)⟩, ⟨369, true, (196501/1000000)⟩, ⟨168, true, (125819/1000000)⟩, ⟨256, true, (197051/1000000)⟩, ⟨479, true, (32753/200000)⟩, ⟨47, true, (17803/125000)⟩, ⟨147, true, (103493/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 40, [9, 111, 96], ⟨13, true, (85839/250000)⟩⟩, ⟨.polynomial 79, [10, 110, 3], ⟨39, true, (446857/1000000)⟩⟩, ⟨.polynomial 42, [8, 16, 45], ⟨48, true, (443103/1000000)⟩⟩, ⟨.polynomial 44, [115, 112, 19], ⟨59, true, (17831/50000)⟩⟩, ⟨.polynomial 80, [39, 18, 5], ⟨58, true, (104727/200000)⟩⟩, ⟨.polynomial 49, [35, 13, 102], ⟨235, true, (406787/1000000)⟩⟩, ⟨.polynomial 86, [14, 6, 7], ⟨258, true, (24703/62500)⟩⟩, ⟨.polynomial 87, [7, 18, 92], ⟨289, true, (464849/1000000)⟩⟩]
def state51 : List Endpoint := [⟨289, true, (464849/1000000)⟩, ⟨258, true, (24703/62500)⟩, ⟨235, true, (406787/1000000)⟩, ⟨58, true, (104727/200000)⟩, ⟨59, true, (17831/50000)⟩, ⟨48, true, (443103/1000000)⟩, ⟨39, true, (446857/1000000)⟩, ⟨13, true, (85839/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨289, true, (464849/1000000)⟩, ⟨258, true, (24703/62500)⟩, ⟨235, true, (406787/1000000)⟩, ⟨58, true, (104727/200000)⟩, ⟨59, true, (17831/50000)⟩, ⟨48, true, (443103/1000000)⟩, ⟨39, true, (446857/1000000)⟩, ⟨13, true, (85839/250000)⟩, ⟨278, true, (155841/1000000)⟩, ⟨578, true, (9909/100000)⟩, ⟨168, true, (125819/1000000)⟩, ⟨256, true, (197051/1000000)⟩, ⟨479, true, (32753/200000)⟩, ⟨47, true, (17803/125000)⟩, ⟨147, true, (103493/500000)⟩, ⟨257, true, (140317/1000000)⟩, ⟨36, true, (39339/250000)⟩, ⟨156, true, (76559/500000)⟩, ⟨138, true, (9077/50000)⟩, ⟨78, true, (85237/500000)⟩, ⟨38, true, (4659/40000)⟩, ⟨569, true, (8531/50000)⟩, ⟨28, true, (7539/62500)⟩, ⟨25, true, (48621/200000)⟩, ⟨359, true, (354931/1000000)⟩, ⟨356, true, (213187/500000)⟩, ⟨127, true, (36489/100000)⟩, ⟨123, true, (362337/1000000)⟩, ⟨234, true, (35947/100000)⟩, ⟨89, true, (720089/1000000)⟩, ⟨37, true, (200843/1000000)⟩, ⟨237, true, (17347/100000)⟩, ⟨27, true, (68579/500000)⟩, ⟨57, true, (254071/1000000)⟩, ⟨478, true, (26041/200000)⟩, ⟨189, true, (194667/500000)⟩, ⟨179, true, (101667/500000)⟩, ⟨167, true, (101743/1000000)⟩, ⟨457, true, (4117/40000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨359, false, (707783/1000000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨128, false, (161974391929/200000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨48, false, (185873/250000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨34, false, (4068153573/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (86685619443/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 33, 35, 36, 38, 39, 43, 51, 54, 63, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 53, [14, 34, 62], ⟨148, true, (430191/1000000)⟩⟩, ⟨.polynomial 57, [0, 40], ⟨489, true, (3439/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [62, 78, 15, 32, 6, 26, 68], ⟨579, true, (84491/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [62, 76, 36, 33, 8, 78, 70], ⟨478, true, (65107/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [62, 76, 91, 20, 93, 81, 72], ⟨456, true, (13537/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [63, 77, 92, 21, 24, 76, 67], ⟨678, true, (26019/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [64, 78, 93, 22, 35, 75, 41], ⟨689, true, (368751/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [61, 24, 94, 95, 101, 9, 34], ⟨236, true, (176367/1000000)⟩⟩]
def state52 : List Endpoint := [⟨236, true, (176367/1000000)⟩, ⟨689, true, (368751/1000000)⟩, ⟨678, true, (26019/250000)⟩, ⟨456, true, (13537/100000)⟩, ⟨478, true, (65107/500000)⟩, ⟨579, true, (84491/500000)⟩, ⟨489, true, (3439/20000)⟩, ⟨148, true, (430191/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [62, 25, 95, 96, 40, 23, 34], ⟨267, true, (170167/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [61, 30, 94, 97, 12, 38], ⟨68, true, (18679/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [62, 31, 95, 98, 32, 11, 10], ⟨268, true, (106783/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [62, 4, 96, 1, 62], ⟨68, false, (413137/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [62, 88, 94, 43, 35, 102, 101], ⟨57, true, (10163/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [63, 89, 95, 44, 24, 38, 8], ⟨567, true, (7447/40000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [61, 23, 22, 29, 106, 102, 4], ⟨67, true, (10917/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [60, 78, 93, 95, 99, 33, 84], ⟨368, true, (14721/100000)⟩⟩]
def state53 : List Endpoint := [⟨368, true, (14721/100000)⟩, ⟨67, true, (10917/100000)⟩, ⟨567, true, (7447/40000)⟩, ⟨57, true, (10163/40000)⟩, ⟨68, false, (413137/1000000)⟩, ⟨268, true, (106783/500000)⟩, ⟨68, true, (18679/100000)⟩, ⟨267, true, (170167/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [58, 13, 86, 89, 110, 39, 107], ⟨27, true, (68581/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [58, 79, 13, 31, 45, 44, 101], ⟨237, true, (86751/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 80, 27, 83, 43, 90, 2], ⟨367, true, (73639/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [58, 80, 55, 81, 26, 39, 25], ⟨37, true, (200867/1000000)⟩⟩, ⟨.polynomial 60, [5, 14], ⟨89, true, (22503/31250)⟩⟩, ⟨.polynomial 81, [108, 11, 31], ⟨18, true, (405609/1000000)⟩⟩, ⟨.polynomial 62, [4, 104, 98], ⟨234, true, (179751/500000)⟩⟩, ⟨.polynomial 63, [15, 103, 95], ⟨123, true, (362367/1000000)⟩⟩]
def state54 : List Endpoint := [⟨123, true, (362367/1000000)⟩, ⟨234, true, (179751/500000)⟩, ⟨18, true, (405609/1000000)⟩, ⟨89, true, (22503/31250)⟩, ⟨37, true, (200867/1000000)⟩, ⟨367, true, (73639/500000)⟩, ⟨237, true, (86751/500000)⟩, ⟨27, true, (68581/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨123, true, (362367/1000000)⟩, ⟨234, true, (179751/500000)⟩, ⟨18, true, (405609/1000000)⟩, ⟨89, true, (22503/31250)⟩, ⟨37, true, (200867/1000000)⟩, ⟨367, true, (73639/500000)⟩, ⟨237, true, (86751/500000)⟩, ⟨27, true, (68581/500000)⟩, ⟨567, true, (7447/40000)⟩, ⟨57, true, (10163/40000)⟩, ⟨68, false, (413137/1000000)⟩, ⟨268, true, (106783/500000)⟩, ⟨267, true, (170167/1000000)⟩, ⟨689, true, (368751/1000000)⟩, ⟨678, true, (26019/250000)⟩, ⟨456, true, (13537/100000)⟩, ⟨478, true, (65107/500000)⟩, ⟨489, true, (3439/20000)⟩, ⟨289, true, (464849/1000000)⟩, ⟨59, true, (17831/50000)⟩, ⟨578, true, (9909/100000)⟩, ⟨168, true, (125819/1000000)⟩, ⟨479, true, (32753/200000)⟩, ⟨38, true, (4659/40000)⟩, ⟨189, true, (194667/500000)⟩, ⟨179, true, (101667/500000)⟩, ⟨167, true, (101743/1000000)⟩, ⟨457, true, (4117/40000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨128, false, (161974391929/200000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨48, false, (185873/250000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (86685619443/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 24, 28, 33, 34, 36, 44, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 64, [66, 12, 26], ⟨127, true, (36491/100000)⟩⟩, ⟨.polynomial 1, [67, 12, 22], ⟨128, true, (86477/200000)⟩⟩, ⟨.polynomial 65, [61, 7, 10], ⟨356, true, (426453/1000000)⟩⟩, ⟨.polynomial 82, [11, 23, 17], ⟨568, true, (389341/1000000)⟩⟩, ⟨.polynomial 2, [84, 23, 81, 80, 49], ⟨25, true, (48623/200000)⟩⟩, ⟨.polynomial 3, [85, 8, 82, 28, 50], ⟨28, true, (60313/500000)⟩⟩, ⟨.polynomial 83, [80, 19, 77, 2, 16], ⟨569, true, (170651/1000000)⟩⟩, ⟨.polynomial 14, [1, 63, 10, 77, 39], ⟨38, true, (29119/250000)⟩⟩]
def state55 : List Endpoint := [⟨38, true, (29119/250000)⟩, ⟨569, true, (170651/1000000)⟩, ⟨28, true, (60313/500000)⟩, ⟨25, true, (48623/200000)⟩, ⟨568, true, (389341/1000000)⟩, ⟨356, true, (426453/1000000)⟩, ⟨128, true, (86477/200000)⟩, ⟨127, true, (36491/100000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 15, [10, 56, 11, 57, 36], ⟨78, true, (85239/500000)⟩⟩, ⟨.polynomial 16, [79, 33, 7, 65, 41], ⟨138, true, (181553/1000000)⟩⟩, ⟨.polynomial 69, [29, 27, 13, 63, 53], ⟨589, true, (39921/250000)⟩⟩, ⟨.polynomial 22, [79, 14, 33, 5, 78, 2, 55], ⟨279, true, (8641/40000)⟩⟩, ⟨.polynomial 70, [72, 83, 70, 31, 9, 84, 57], ⟨156, true, (153137/1000000)⟩⟩, ⟨.polynomial 71, [89, 79, 10, 92, 87, 13, 49], ⟨36, true, (19671/125000)⟩⟩, ⟨.polynomial 84, [77, 13, 69, 20, 74, 82, 45], ⟨257, true, (5613/40000)⟩⟩, ⟨.polynomial 30, [84, 74, 14, 78, 83, 75, 52], ⟨147, true, (206989/1000000)⟩⟩]
def state56 : List Endpoint := [⟨147, true, (206989/1000000)⟩, ⟨257, true, (5613/40000)⟩, ⟨36, true, (19671/125000)⟩, ⟨156, true, (153137/1000000)⟩, ⟨279, true, (8641/40000)⟩, ⟨589, true, (39921/250000)⟩, ⟨138, true, (181553/1000000)⟩, ⟨78, true, (85239/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 36, [10, 38, 19, 84, 93, 32, 48], ⟨47, true, (142439/1000000)⟩⟩, ⟨.polynomial 76, [6, 0, 20, 44, 36, 33, 58], ⟨479, true, (16379/100000)⟩⟩, ⟨.polynomial 88, [12, 11, 36, 92, 95, 14, 57], ⟨256, true, (197101/1000000)⟩⟩, ⟨.polynomial 37, [11, 69, 75, 92, 22, 77, 64], ⟨168, true, (6291/50000)⟩⟩, ⟨.polynomial 85, [20, 33, 10, 84, 90, 70, 54], ⟨369, true, (4913/25000)⟩⟩, ⟨.polynomial 78, [96, 69, 74, 12, 40, 37, 64], ⟨578, true, (99109/1000000)⟩⟩, ⟨.polynomial 39, [23, 71, 91, 79, 22, 38, 53], ⟨278, true, (155853/1000000)⟩⟩, ⟨.polynomial 40, [9, 96, 81], ⟨13, true, (42921/125000)⟩⟩]
def state57 : List Endpoint := [⟨13, true, (42921/125000)⟩, ⟨278, true, (155853/1000000)⟩, ⟨578, true, (99109/1000000)⟩, ⟨369, true, (4913/25000)⟩, ⟨168, true, (6291/50000)⟩, ⟨256, true, (197101/1000000)⟩, ⟨479, true, (16379/100000)⟩, ⟨47, true, (142439/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 79, [10, 95, 3], ⟨39, true, (55861/125000)⟩⟩, ⟨.polynomial 42, [8, 16, 41], ⟨48, true, (443131/1000000)⟩⟩, ⟨.polynomial 44, [100, 97, 19], ⟨59, true, (356651/1000000)⟩⟩, ⟨.polynomial 80, [36, 18, 5], ⟨58, true, (261831/500000)⟩⟩, ⟨.polynomial 49, [34, 13, 87], ⟨235, true, (406827/1000000)⟩⟩, ⟨.polynomial 87, [6, 17, 77], ⟨289, true, (232439/500000)⟩⟩, ⟨.polynomial 53, [14, 46, 79], ⟨148, true, (430203/1000000)⟩⟩, ⟨.polynomial 57, [0, 59], ⟨489, true, (34391/200000)⟩⟩]
def state58 : List Endpoint := [⟨489, true, (34391/200000)⟩, ⟨148, true, (430203/1000000)⟩, ⟨289, true, (232439/500000)⟩, ⟨235, true, (406827/1000000)⟩, ⟨58, true, (261831/500000)⟩, ⟨59, true, (356651/1000000)⟩, ⟨48, true, (443131/1000000)⟩, ⟨39, true, (55861/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [79, 91, 41, 36, 6, 93, 86], ⟨478, true, (130217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [79, 91, 106, 19, 36, 89, 57], ⟨689, true, (184377/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [76, 21, 107, 108, 114, 5, 34], ⟨236, true, (176377/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [77, 22, 108, 109, 42, 20, 34], ⟨267, true, (85087/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [76, 29, 107, 110, 8, 39], ⟨68, true, (37359/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [76, 3, 108, 0, 76], ⟨68, false, (206567/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [76, 100, 106, 44, 33, 114, 113], ⟨57, true, (254077/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [77, 101, 107, 45, 20, 36, 54], ⟨567, true, (93097/500000)⟩⟩]
def state59 : List Endpoint := [⟨567, true, (93097/500000)⟩, ⟨57, true, (254077/1000000)⟩, ⟨68, false, (206567/500000)⟩, ⟨68, true, (37359/200000)⟩, ⟨267, true, (85087/500000)⟩, ⟨236, true, (176377/1000000)⟩, ⟨689, true, (184377/500000)⟩, ⟨478, true, (130217/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨567, true, (93097/500000)⟩, ⟨57, true, (254077/1000000)⟩, ⟨68, false, (206567/500000)⟩, ⟨68, true, (37359/200000)⟩, ⟨267, true, (85087/500000)⟩, ⟨236, true, (176377/1000000)⟩, ⟨689, true, (184377/500000)⟩, ⟨478, true, (130217/1000000)⟩, ⟨489, true, (34391/200000)⟩, ⟨289, true, (232439/500000)⟩, ⟨59, true, (356651/1000000)⟩, ⟨39, true, (55861/125000)⟩, ⟨13, true, (42921/125000)⟩, ⟨278, true, (155853/1000000)⟩, ⟨578, true, (99109/1000000)⟩, ⟨168, true, (6291/50000)⟩, ⟨479, true, (16379/100000)⟩, ⟨147, true, (206989/1000000)⟩, ⟨257, true, (5613/40000)⟩, ⟨138, true, (181553/1000000)⟩, ⟨38, true, (29119/250000)⟩, ⟨356, true, (426453/1000000)⟩, ⟨123, true, (362367/1000000)⟩, ⟨234, true, (179751/500000)⟩, ⟨678, true, (26019/250000)⟩, ⟨456, true, (13537/100000)⟩, ⟨189, true, (194667/500000)⟩, ⟨179, true, (101667/500000)⟩, ⟨167, true, (101743/1000000)⟩, ⟨457, true, (4117/40000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨158, false, (20326283121/25000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨129, false, (117746149007/250000000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨125, false, (205134225937/250000000000)⟩, ⟨235, false, (743253/1000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨58, false, (109361/125000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (48431882957/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (32849/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8979671653/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (3127/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨35, true, (37477610847/62500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 15, 16, 17, 18, 20, 22, 24, 25, 30, 32, 37, 40, 41, 54, 55, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [36, 14, 13, 18, 77, 73, 3], ⟨67, true, (27293/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [36, 51, 65, 67, 70, 20, 57], ⟨368, true, (36803/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [34, 51, 9, 19, 25, 24, 71], ⟨237, true, (173513/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [34, 52, 17, 55, 24, 61, 1], ⟨367, true, (18411/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [34, 52, 31, 53, 16, 24, 15], ⟨37, true, (100437/500000)⟩⟩, ⟨.polynomial 60, [4, 29], ⟨89, true, (360049/500000)⟩⟩, ⟨.polynomial 81, [78, 9, 21], ⟨18, true, (81123/200000)⟩⟩, ⟨.polynomial 62, [4, 74, 69], ⟨234, true, (359513/1000000)⟩⟩]
def state60 : List Endpoint := [⟨234, true, (359513/1000000)⟩, ⟨18, true, (81123/200000)⟩, ⟨89, true, (360049/500000)⟩, ⟨37, true, (100437/500000)⟩, ⟨367, true, (18411/125000)⟩, ⟨237, true, (173513/1000000)⟩, ⟨368, true, (36803/250000)⟩, ⟨67, true, (27293/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 63, [13, 74, 66], ⟨123, true, (362377/1000000)⟩⟩, ⟨.polynomial 64, [75, 13, 37], ⟨127, true, (364917/1000000)⟩⟩, ⟨.polynomial 65, [69, 6, 10], ⟨356, true, (213241/500000)⟩⟩, ⟨.polynomial 82, [11, 25, 35], ⟨568, true, (389379/1000000)⟩⟩, ⟨.polynomial 3, [91, 6, 88, 32, 57], ⟨28, true, (120627/1000000)⟩⟩, ⟨.polynomial 83, [86, 19, 83, 1, 15], ⟨569, true, (85331/500000)⟩⟩, ⟨.polynomial 14, [1, 70, 8, 83, 48], ⟨38, true, (116477/1000000)⟩⟩, ⟨.polynomial 15, [8, 63, 9, 64, 45], ⟨78, true, (170479/1000000)⟩⟩]
def state61 : List Endpoint := [⟨78, true, (170479/1000000)⟩, ⟨38, true, (116477/1000000)⟩, ⟨569, true, (85331/500000)⟩, ⟨28, true, (120627/1000000)⟩, ⟨568, true, (389379/1000000)⟩, ⟨356, true, (213241/500000)⟩, ⟨127, true, (364917/1000000)⟩, ⟨123, true, (362377/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 69, [26, 24, 10, 69, 60], ⟨589, true, (159693/1000000)⟩⟩, ⟨.polynomial 70, [77, 87, 75, 27, 6, 88, 62], ⟨156, true, (19143/125000)⟩⟩, ⟨.polynomial 71, [93, 84, 7, 96, 91, 9, 55], ⟨36, true, (157373/1000000)⟩⟩, ⟨.polynomial 84, [82, 9, 74, 16, 79, 86, 52], ⟨257, true, (17541/125000)⟩⟩, ⟨.polynomial 30, [88, 79, 10, 83, 87, 80, 58], ⟨147, true, (206991/1000000)⟩⟩, ⟨.polynomial 36, [8, 37, 15, 88, 97, 28, 55], ⟨47, true, (35611/250000)⟩⟩, ⟨.polynomial 76, [5, 0, 16, 51, 32, 29, 64], ⟨479, true, (81899/500000)⟩⟩, ⟨.polynomial 88, [10, 9, 32, 96, 99, 11, 63], ⟨256, true, (98559/500000)⟩⟩]
def state62 : List Endpoint := [⟨256, true, (98559/500000)⟩, ⟨479, true, (81899/500000)⟩, ⟨47, true, (35611/250000)⟩, ⟨147, true, (206991/1000000)⟩, ⟨257, true, (17541/125000)⟩, ⟨36, true, (157373/1000000)⟩, ⟨156, true, (19143/125000)⟩, ⟨589, true, (159693/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨256, true, (98559/500000)⟩, ⟨479, true, (81899/500000)⟩, ⟨47, true, (35611/250000)⟩, ⟨147, true, (206991/1000000)⟩, ⟨257, true, (17541/125000)⟩, ⟨36, true, (157373/1000000)⟩, ⟨156, true, (19143/125000)⟩, ⟨78, true, (170479/1000000)⟩, ⟨38, true, (116477/1000000)⟩, ⟨569, true, (85331/500000)⟩, ⟨356, true, (213241/500000)⟩, ⟨123, true, (362377/1000000)⟩, ⟨234, true, (359513/1000000)⟩, ⟨89, true, (360049/500000)⟩, ⟨37, true, (100437/500000)⟩, ⟨237, true, (173513/1000000)⟩, ⟨57, true, (254077/1000000)⟩, ⟨478, true, (130217/1000000)⟩, ⟨59, true, (356651/1000000)⟩, ⟨456, true, (13537/100000)⟩, ⟨189, true, (194667/500000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨148, false, (185873/250000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨258, false, (4069186703/5000000000)⟩, ⟨234, false, (161398132203/250000000000)⟩, ⟨89, false, (109361/125000)⟩, ⟨59, false, (77403856663/125000000000)⟩, ⟨15, false, (4065600129/6250000000)⟩, ⟨49, false, (100424351747/125000000000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨13, false, (4065600129/6250000000)⟩, ⟨35, false, (21873/25000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (931846427/5000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 15, 16, 18, 19, 21, 25, 31, 34, 49, 50, 54, 56, 57, 58, 60, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 103] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 37, [8, 36, 40, 53, 13, 42, 31], ⟨168, true, (125821/1000000)⟩⟩, ⟨.polynomial 78, [56, 35, 39, 8, 19, 18, 31], ⟨578, true, (19823/200000)⟩⟩, ⟨.polynomial 39, [14, 37, 52, 43, 13, 19, 25], ⟨278, true, (155857/1000000)⟩⟩, ⟨.polynomial 42, [5, 10, 20], ⟨48, true, (22157/50000)⟩⟩, ⟨.polynomial 80, [20, 11, 2], ⟨58, true, (523671/1000000)⟩⟩, ⟨.polynomial 49, [20, 9, 48], ⟨235, true, (406841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [39, 49, 22, 20, 2, 50, 45], ⟨478, true, (65109/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [39, 49, 60, 12, 14, 48, 42], ⟨678, true, (104077/1000000)⟩⟩]
def state63 : List Endpoint := [⟨678, true, (104077/1000000)⟩, ⟨478, true, (65109/500000)⟩, ⟨235, true, (406841/1000000)⟩, ⟨58, true, (523671/1000000)⟩, ⟨48, true, (22157/50000)⟩, ⟨278, true, (155857/1000000)⟩, ⟨578, true, (19823/200000)⟩, ⟨168, true, (125821/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [40, 50, 61, 13, 21, 48, 28], ⟨689, true, (73751/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [38, 15, 62, 63, 67, 3, 20], ⟨236, true, (176381/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [38, 19, 62, 64, 5, 23], ⟨68, true, (186797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [38, 2, 63, 0, 38], ⟨68, false, (413133/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [38, 57, 61, 27, 12, 22, 31], ⟨567, true, (931/5000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [38, 11, 10, 17, 70, 67, 2], ⟨67, true, (109173/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [36, 49, 7, 17, 26, 25, 65], ⟨237, true, (43379/250000)⟩⟩, ⟨.polynomial 60, [1, 7], ⟨89, true, (7201/10000)⟩⟩]
def state64 : List Endpoint := [⟨89, true, (7201/10000)⟩, ⟨237, true, (43379/250000)⟩, ⟨67, true, (109173/1000000)⟩, ⟨567, true, (931/5000)⟩, ⟨68, false, (413133/1000000)⟩, ⟨68, true, (186797/1000000)⟩, ⟨236, true, (176381/1000000)⟩, ⟨689, true, (73751/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨89, true, (7201/10000)⟩, ⟨237, true, (43379/250000)⟩, ⟨567, true, (931/5000)⟩, ⟨68, false, (413133/1000000)⟩, ⟨68, true, (186797/1000000)⟩, ⟨236, true, (176381/1000000)⟩, ⟨689, true, (73751/200000)⟩, ⟨678, true, (104077/1000000)⟩, ⟨478, true, (65109/500000)⟩, ⟨578, true, (19823/200000)⟩, ⟨168, true, (125821/1000000)⟩, ⟨479, true, (81899/500000)⟩, ⟨38, true, (116477/1000000)⟩, ⟨189, false, (61409918873/100000000000)⟩, ⟨134, false, (217151/250000)⟩, ⟨289, false, (10798690967/12500000000)⟩, ⟨39, false, (10307139723/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (4710181411/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 3, 4, 5, 6, 7, 8, 9, 14, 15, 17, 24, 37, 39, 40, 47, 50, 51, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 81, [32, 4, 10], ⟨18, true, (202809/500000)⟩⟩, ⟨.polynomial 62, [2, 29, 25], ⟨234, true, (89879/250000)⟩⟩, ⟨.polynomial 63, [7, 29, 23], ⟨123, true, (362381/1000000)⟩⟩, ⟨.polynomial 82, [5, 12, 10], ⟨568, true, (24337/62500)⟩⟩, ⟨.polynomial 3, [39, 4, 38, 16, 20], ⟨28, true, (30157/250000)⟩⟩, ⟨.polynomial 83, [38, 11, 36, 1, 8], ⟨569, true, (34133/200000)⟩⟩, ⟨.polynomial 15, [5, 23, 6, 24, 19], ⟨78, true, (2131/12500)⟩⟩, ⟨.polynomial 36, [2, 18, 7, 35, 41, 15, 22], ⟨47, true, (71223/500000)⟩⟩]
def state65 : List Endpoint := [⟨47, true, (71223/500000)⟩, ⟨78, true, (2131/12500)⟩, ⟨569, true, (34133/200000)⟩, ⟨28, true, (30157/250000)⟩, ⟨568, true, (24337/62500)⟩, ⟨123, true, (362381/1000000)⟩, ⟨234, true, (89879/250000)⟩, ⟨18, true, (202809/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 39, [6, 26, 37, 28, 5, 16, 22], ⟨278, true, (77929/500000)⟩⟩, ⟨.polynomial 42, [1, 2, 17], ⟨48, true, (55393/125000)⟩⟩, ⟨.polynomial 44, [43, 41, 4], ⟨59, true, (71333/200000)⟩⟩, ⟨.polynomial 89, [39, 2, 19], ⟨248, true, (94769/250000)⟩⟩]
def state66 : List Endpoint := [⟨248, true, (94769/250000)⟩, ⟨59, true, (71333/200000)⟩, ⟨48, true, (55393/125000)⟩, ⟨278, true, (77929/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-55393/125000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-7201/10000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-71333/200000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-89879/250000),[])]
def factor7 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-362381/1000000),[])]
def factor8 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-2131/12500),[])]
def factor13 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-94769/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (55393/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((55393/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (7201/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((7201/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (71333/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((71333/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨234, true, (89879/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((89879/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (362381/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((362381/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (2131/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((2131/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (94769/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((94769/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((15967/125000),(101739/250000)), ((18291/125000),(228513/500000)), ((78053/125000),(437187/500000)), ((285887/500000),(434003/500000)), ((115629/200000),(437187/500000)), ((154969/250000),(434003/500000)), ((18743/125000),(369411/1000000)), ((190983/500000),(153527/250000)), ((136627/250000),(390717/500000)), ((297997/1000000),(67139/125000)), ((206279/250000),1), ((15967/125000),(206739/500000)), ((169797/1000000),(232897/500000)), ((6779/8000),1)]

def box0 : Box := [((1001/8000),(26159/62500)), ((133569/1000000),(461033/1000000)), ((311997/500000),(21873/25000)), ((8879/15625),(217151/250000)), ((143703/250000),(21873/25000)), ((619489/1000000),(217151/250000)), ((143343/1000000),(187617/500000)), ((73211/200000),(62661/100000)), ((105017/200000),(19551/25000)), ((14333/50000),(272407/500000)), ((823081/1000000),1), ((15639/125000),(422539/1000000)), ((167137/1000000),(93449/200000)), ((422609/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(1001/8000)⟩, ⟨1,1,true,(133569/1000000)⟩, ⟨2,3,true,(8879/15625)⟩, ⟨3,0,false,(26159/62500)⟩, ⟨3,10,true,(823081/1000000)⟩, ⟨3,13,true,(422609/500000)⟩, ⟨4,4,true,(143703/250000)⟩, ⟨4,12,false,(93449/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((1001/8000),(26159/62500)), ((133569/1000000),(457721/1000000)), ((311997/500000),(874859/1000000)), ((8879/15625),(217151/250000)), ((143703/250000),(21873/25000)), ((619489/1000000),(108527/125000)), ((143343/1000000),(187617/500000)), ((73211/200000),(619659/1000000)), ((105017/200000),(19551/25000)), ((295773/1000000),(272407/500000)), ((823081/1000000),1), ((62723/500000),(422539/1000000)), ((169223/1000000),(93449/200000)), ((422609/500000),1)]
def cutGroup1 : List Cut := [⟨5,11,true,(62723/500000)⟩, ⟨6,1,false,(23051/50000)⟩, ⟨7,1,false,(457721/1000000)⟩, ⟨8,12,true,(169223/1000000)⟩, ⟨9,2,false,(874859/1000000)⟩, ⟨10,5,false,(108527/125000)⟩, ⟨11,7,false,(619659/1000000)⟩, ⟨12,9,true,(295773/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((1001/8000),(209007/500000)), ((133569/1000000),(457721/1000000)), ((311997/500000),(874859/1000000)), ((8879/15625),(217151/250000)), ((143703/250000),(21873/25000)), ((619489/1000000),(108527/125000)), ((72677/500000),(370623/1000000)), ((93689/250000),(619659/1000000)), ((53567/100000),(781893/1000000)), ((295773/1000000),(542761/1000000)), ((823081/1000000),1), ((62723/500000),(209889/500000)), ((169223/1000000),(93449/200000)), ((422609/500000),1)]
def cutGroup2 : List Cut := [⟨13,0,false,(209007/500000)⟩, ⟨13,7,true,(93689/250000)⟩, ⟨14,8,true,(53567/100000)⟩, ⟨14,9,false,(542761/1000000)⟩, ⟨15,6,true,(72677/500000)⟩, ⟨16,6,false,(370623/1000000)⟩, ⟨17,8,false,(781893/1000000)⟩, ⟨18,11,false,(209889/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((7841/62500),(209007/500000)), ((133569/1000000),(457721/1000000)), ((311997/500000),(109349/125000)), ((8879/15625),(27131/31250)), ((143703/250000),(109349/125000)), ((619489/1000000),(27131/31250)), ((72677/500000),(370623/1000000)), ((93689/250000),(619659/1000000)), ((53567/100000),(781893/1000000)), ((295773/1000000),(542761/1000000)), ((823081/1000000),1), ((7841/62500),(209889/500000)), ((169223/1000000),(93449/200000)), ((422609/500000),1)]
def cutGroup3 : List Cut := [⟨19,3,false,(108527/125000)⟩, ⟨20,4,false,(874859/1000000)⟩, ⟨21,0,true,(7841/62500)⟩, ⟨22,11,true,(7841/62500)⟩, ⟨23,2,false,(109349/125000)⟩, ⟨24,4,false,(109349/125000)⟩, ⟨25,3,false,(27131/31250)⟩, ⟨26,5,false,(27131/31250)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31367/250000),(415353/1000000)), ((8987/62500),(457721/1000000)), ((62429/100000),(109349/125000)), ((2843/5000),(27131/31250)), ((143703/250000),(109349/125000)), ((30979/50000),(27131/31250)), ((72677/500000),(370623/1000000)), ((93689/250000),(619659/1000000)), ((53567/100000),(781893/1000000)), ((295773/1000000),(542761/1000000)), ((164681/200000),1), ((7841/62500),(209889/500000)), ((169223/1000000),(93449/200000)), ((422781/500000),1)]
def cutGroup4 : List Cut := [⟨27,2,true,(62429/100000)⟩, ⟨27,5,true,(30979/50000)⟩, ⟨0,0,true,(31367/250000)⟩, ⟨1,1,true,(8987/62500)⟩, ⟨2,3,true,(2843/5000)⟩, ⟨3,0,false,(415353/1000000)⟩, ⟨3,10,true,(164681/200000)⟩, ⟨3,13,true,(422781/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31367/250000),(415353/1000000)), ((8987/62500),(91479/200000)), ((62429/100000),(874489/1000000)), ((14249/25000),(27131/31250)), ((288529/500000),(109349/125000)), ((30979/50000),(868147/1000000)), ((72677/500000),(370623/1000000)), ((93689/250000),(619659/1000000)), ((53567/100000),(781893/1000000)), ((295773/1000000),(542761/1000000)), ((164681/200000),1), ((63611/500000),(209889/500000)), ((84733/500000),(466957/1000000)), ((422781/500000),1)]
def cutGroup5 : List Cut := [⟨4,4,true,(288529/500000)⟩, ⟨4,12,false,(466957/1000000)⟩, ⟨5,11,true,(63611/500000)⟩, ⟨7,1,false,(91479/200000)⟩, ⟨28,3,true,(14249/25000)⟩, ⟨8,12,true,(84733/500000)⟩, ⟨9,2,false,(874489/1000000)⟩, ⟨10,5,false,(868147/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31367/250000),(82757/200000)), ((8987/62500),(91479/200000)), ((62429/100000),(874489/1000000)), ((14249/25000),(27131/31250)), ((288529/500000),(109349/125000)), ((30979/50000),(868147/1000000)), ((148639/1000000),(3703/10000)), ((377089/1000000),(247/400)), ((5437/10000),(781893/1000000)), ((296887/1000000),(269207/500000)), ((164681/200000),1), ((63611/500000),(209889/500000)), ((84733/500000),(466957/1000000)), ((422781/500000),1)]
def cutGroup6 : List Cut := [⟨11,7,false,(247/400)⟩, ⟨12,9,true,(296887/1000000)⟩, ⟨13,0,false,(82757/200000)⟩, ⟨13,7,true,(377089/1000000)⟩, ⟨14,8,true,(5437/10000)⟩, ⟨14,9,false,(269207/500000)⟩, ⟨15,6,true,(148639/1000000)⟩, ⟨16,6,false,(3703/10000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((5091/40000),(82757/200000)), ((8987/62500),(91479/200000)), ((62429/100000),(874473/1000000)), ((14249/25000),(868147/1000000)), ((288529/500000),(874473/1000000)), ((30979/50000),(868147/1000000)), ((148639/1000000),(3703/10000)), ((377089/1000000),(247/400)), ((5437/10000),(781653/1000000)), ((296887/1000000),(269207/500000)), ((164681/200000),1), ((5091/40000),(4151/10000)), ((84733/500000),(466957/1000000)), ((422781/500000),1)]
def cutGroup7 : List Cut := [⟨17,8,false,(781653/1000000)⟩, ⟨18,11,false,(4151/10000)⟩, ⟨19,3,false,(868147/1000000)⟩, ⟨20,4,false,(874489/1000000)⟩, ⟨21,0,true,(5091/40000)⟩, ⟨22,11,true,(5091/40000)⟩, ⟨23,2,false,(874473/1000000)⟩, ⟨24,4,false,(874473/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((5091/40000),(413603/1000000)), ((18291/125000),(91479/200000)), ((124873/200000),(874473/1000000)), ((570419/1000000),(868087/1000000)), ((288529/500000),(874473/1000000)), ((309903/500000),(868087/1000000)), ((148639/1000000),(3703/10000)), ((377089/1000000),(247/400)), ((5437/10000),(781653/1000000)), ((296887/1000000),(269207/500000)), ((206279/250000),1), ((5091/40000),(4151/10000)), ((84733/500000),(466957/1000000)), ((422781/500000),1)]
def cutGroup8 : List Cut := [⟨25,3,false,(868087/1000000)⟩, ⟨26,5,false,(868087/1000000)⟩, ⟨27,2,true,(124873/200000)⟩, ⟨27,5,true,(309903/500000)⟩, ⟨1,1,true,(18291/125000)⟩, ⟨2,3,true,(570419/1000000)⟩, ⟨3,0,false,(413603/1000000)⟩, ⟨3,10,true,(206279/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((5091/40000),(413603/1000000)), ((18291/125000),(228513/500000)), ((124873/200000),(874387/1000000)), ((285887/500000),(868087/1000000)), ((115629/200000),(874473/1000000)), ((309903/500000),(868087/1000000)), ((148639/1000000),(3703/10000)), ((377089/1000000),(247/400)), ((5437/10000),(781653/1000000)), ((296887/1000000),(269207/500000)), ((206279/250000),1), ((127721/1000000),(4151/10000)), ((169797/1000000),(232897/500000)), ((6779/8000),1)]
def cutGroup9 : List Cut := [⟨3,13,true,(6779/8000)⟩, ⟨4,4,true,(115629/200000)⟩, ⟨4,12,false,(232897/500000)⟩, ⟨5,11,true,(127721/1000000)⟩, ⟨7,1,false,(228513/500000)⟩, ⟨28,3,true,(285887/500000)⟩, ⟨8,12,true,(169797/1000000)⟩, ⟨9,2,false,(874387/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((5091/40000),(101739/250000)), ((18291/125000),(228513/500000)), ((124873/200000),(874387/1000000)), ((285887/500000),(868087/1000000)), ((115629/200000),(874473/1000000)), ((309903/500000),(34721/40000)), ((18743/125000),(3703/10000)), ((190983/500000),(153527/250000)), ((136627/250000),(781653/1000000)), ((297997/1000000),(67139/125000)), ((206279/250000),1), ((127721/1000000),(4151/10000)), ((169797/1000000),(232897/500000)), ((6779/8000),1)]
def cutGroup10 : List Cut := [⟨10,5,false,(34721/40000)⟩, ⟨11,7,false,(153527/250000)⟩, ⟨12,9,true,(297997/1000000)⟩, ⟨13,0,false,(101739/250000)⟩, ⟨13,7,true,(190983/500000)⟩, ⟨14,8,true,(136627/250000)⟩, ⟨14,9,false,(67139/125000)⟩, ⟨15,6,true,(18743/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((15967/125000),(101739/250000)), ((18291/125000),(228513/500000)), ((124873/200000),(437187/500000)), ((285887/500000),(34721/40000)), ((115629/200000),(874387/1000000)), ((309903/500000),(34721/40000)), ((18743/125000),(369411/1000000)), ((190983/500000),(153527/250000)), ((136627/250000),(390717/500000)), ((297997/1000000),(67139/125000)), ((206279/250000),1), ((15967/125000),(206739/500000)), ((169797/1000000),(232897/500000)), ((6779/8000),1)]
def cutGroup11 : List Cut := [⟨16,6,false,(369411/1000000)⟩, ⟨17,8,false,(390717/500000)⟩, ⟨18,11,false,(206739/500000)⟩, ⟨19,3,false,(34721/40000)⟩, ⟨20,4,false,(874387/1000000)⟩, ⟨21,0,true,(15967/125000)⟩, ⟨22,11,true,(15967/125000)⟩, ⟨23,2,false,(437187/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨24,4,false,(437187/500000)⟩, ⟨25,3,false,(434003/500000)⟩, ⟨26,5,false,(434003/500000)⟩, ⟨27,2,true,(78053/125000)⟩, ⟨27,5,true,(154969/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  exact coordinate_bounds p hbox hs hstate66


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-63566896491/500000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-3710985109/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-45016655747/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-66218148327/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((29071793889/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-95830060577/500000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-7589472729/50000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((7540696379/125000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-35557705867/500000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-56648173967/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((63098436841/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-29524082413/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-39376828269/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5443280407/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((3937610253/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-9214277827/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb19 := (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (_hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

def factor0 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor1 : Polynomial := [(1,[5]),(-1,[3])]
def factor2 : Polynomial := [(1,[2]),(-1,[4])]
def factor3 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-279/1000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[1]), ((228513/500000),[])]
def factor13 : Polynomial := [(-1,[3]), ((434003/500000),[])]
def factor14 : Polynomial := [(1,[0]), ((-15967/125000),[])]
def factor15 : Polynomial := [(1,[4]), ((-115629/200000),[])]
def factor16 : Polynomial := [(-1,[0]), ((101739/250000),[])]
def factor17 : Polynomial := [(-1,[4]), ((437187/500000),[])]
def factor18 : Polynomial := [(-1,[5]), ((434003/500000),[])]
def factor19 : Polynomial := [(1,[1]), ((-18291/125000),[])]
def factor20 : Polynomial := [(1,[7]), ((-190983/500000),[])]
def factor21 : Polynomial := [(1,[6]), ((-18743/125000),[])]
def factor22 : Polynomial := [(-1,[9]), ((67139/125000),[])]
def factor23 : Polynomial := [(-1,[13]), (1,[])]
def factor24 : Polynomial := [(-1,[12]), ((232897/500000),[])]
def factor25 : Polynomial := [(-1,[2]), ((437187/500000),[])]
def factor26 : Polynomial := [(1,[11]), ((-15967/125000),[])]
def factor27 : Polynomial := [(1,[3]), ((-285887/500000),[])]
def factor28 : Polynomial := [(-1,[8]), ((390717/500000),[])]
def factor29 : Polynomial := [(1,[8]), ((-136627/250000),[])]
def factor30 : Polynomial := [(1,[5]), ((-154969/250000),[])]
def factor31 : Polynomial := [(-1,[10]), (1,[])]
def factor32 : Polynomial := [(-1,[7]), ((153527/250000),[])]
def factor33 : Polynomial := [(1,[9]), ((-297997/1000000),[])]
def factor34 : Polynomial := [(1,[10]), ((-206279/250000),[])]
def factor35 : Polynomial := [(1,[13]), ((-6779/8000),[])]
def factor36 : Polynomial := [(1,[12]), ((-169797/1000000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36], [(31,[12, 13]), (22,[14, 15]), (30,[16, 17]), (63,[12, 18]), (3,[19, 20]), (47,[14, 21]), (31,[19, 22]), (66,[19, 23]), (100,[14, 24]), (14,[25, 26]), (14,[25, 23]), (18,[27, 28]), (13,[13, 29]), (53,[17, 20]), (29,[18, 21]), (57,[30, 28]), (57,[18, 31]), (34,[21, 23]), (34,[32, 24]), (57,[28, 23]), (57,[33, 24]), (47,[34, 23]), (4,[31, 35]), (71,[26, 36]), (34,[0, 25]), (7,[1]), (5,[2]), (53,[3]), (100,[4]), (31,[5]), (63,[6]), (66,[7]), (34,[8]), (14,[9]), (57,[10]), (57,[11])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := (p.lower_separation p.lowerP).2
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (228513/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (434003/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (15967/125000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (115629/200000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (101739/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (437187/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (434003/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (18291/125000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (190983/500000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (18743/125000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (67139/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (232897/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (437187/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (15967/125000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (285887/500000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (390717/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (136627/250000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (154969/250000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (153527/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (297997/1000000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).1
    have h' : (206279/250000) ≤ coords a h b c e f X 10 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (6779/8000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (169797/1000000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  exact weighted_false p hbox hs hb


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmpmmmppm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage2.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmmppmp
