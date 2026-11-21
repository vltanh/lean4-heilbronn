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

/-! The scalar contradiction of the HA/RE route Rpmpmmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmmppmm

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

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨589, false, (170084133211/250000000000)⟩, ⟨489, false, (341896062867/500000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨349, false, (811991850661/1000000000000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨124, false, (874251/1000000)⟩, ⟨239, false, (47013/62500)⟩, ⟨123, false, (41101162263/62500000000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨78, false, (85607/200000)⟩, ⟨17, false, (143509926/244140625)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (3395953209/15625000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨349, true, (309863469101/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (47035893063/500000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨125, true, (181244363277/500000000000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (33959445677/100000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2748363333/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (170084133211/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((170084133211/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (341896062867/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((341896062867/500000000000))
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
    cap_seed hs (2,1,9) false (237322598959/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((237322598959/500000000000))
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
    cap_seed hs (2,4,9) true (217295131673/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((217295131673/250000000000))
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
    cap_seed hs (2,4,1) true (874251/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((874251/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (47013/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((47013/62500))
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
    cap_seed hs (0,7,8) false (85607/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((85607/200000))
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
    cap_seed hs (0,3,7) true (58976996731/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((58976996731/125000000000))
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
    cap_seed hs (0,2,9) true (234970639393/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((234970639393/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (3395953209/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-3395953209/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,6,8) false (47035893063/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-47035893063/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (33959445677/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-33959445677/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (11049433169/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-11049433169/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (545499/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-545499/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (2748363333/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2748363333/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,5,7,9⟩
def clause : Clause := [[(1,[125, 179]), (-1,[127, 159]), (-1,[129, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 3 5 7 8 9
def clause : Clause := [[(-1,[578, 39]), (-1,[789, 35]), (1,[589, 37]), (-1,[579, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 2 3 4 7
def clause : Clause := [[(1,[234, 57]), (-1,[347, 25]), (-1,[247, 35]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (-1,[168, 25]), (1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [[(1,[125, 68]), (-1,[158, 26]), (-1,[128, 56]), (-1,[258, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 9 2 3 5 1
def clause : Clause := [[(-1,[235, 19]), (-1,[135, 29]), (1,[125, 39]), (-1,[123, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 8 0 3 5 9
def clause : Clause := [[(-1,[35, 789]), (1,[359, 78]), (-1,[59, 378]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (120409/62500)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨8,0,3,7,9⟩
def clause : Clause := [[(-1,[38, 789]), (1,[78, 389]), (-1,[89, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 1 0 5 6 8
def clause : Clause := [[(-1,[56, 128]), (-1,[568, 12]), (1,[68, 125]), (-1,[58, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (-1,[239, 56]), (1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 8 2 5 1 9
def clause : Clause := [[(1,[125, 689]), (-1,[159, 268]), (-1,[129, 568]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,0,2,3,9⟩
def clause : Clause := [[(-1,[25, 359]), (1,[35, 259]), (-1,[59, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,0,7,8,9⟩
def clause : Clause := [[(1,[37, 389]), (-1,[38, 379]), (-1,[39, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 4 3 5 7 8
def clause : Clause := [[(-1,[357, 248]), (1,[578, 234]), (-1,[378, 245]), (-1,[358, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (139/250) (38/125) (120409/62500) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (139/250) (309863469101/1000000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (309863469101/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-309863469101/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    signed_clause hs C74.terms (by simpa [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [57, 54, 30], ⟨128, true, (280071/1000000)⟩⟩, ⟨.polynomial 1, [35, 33, 29], ⟨158, true, (403341/1000000)⟩⟩, ⟨.polynomial 2, [89, 75, 83, 82, 24], ⟨25, true, (215497/1000000)⟩⟩, ⟨.polynomial 3, [69, 52, 67, 54, 18], ⟨138, true, (116957/1000000)⟩⟩, ⟨.polynomial 4, [66, 47, 61, 55, 17], ⟨146, true, (156191/1000000)⟩⟩, ⟨.polynomial 5, [64, 48, 62, 52, 18], ⟨156, true, (128407/1000000)⟩⟩, ⟨.polynomial 6, [72, 39, 61, 53, 14], ⟨139, true, (108047/500000)⟩⟩, ⟨.polynomial 7, [69, 40, 62, 47, 15], ⟨149, true, (105331/1000000)⟩⟩]
def state0 : List Endpoint := [⟨149, true, (105331/1000000)⟩, ⟨139, true, (108047/500000)⟩, ⟨156, true, (128407/1000000)⟩, ⟨146, true, (156191/1000000)⟩, ⟨138, true, (116957/1000000)⟩, ⟨25, true, (215497/1000000)⟩, ⟨158, true, (403341/1000000)⟩, ⟨128, true, (280071/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 41, 63, 42, 16], ⟨179, true, (13129/125000)⟩⟩, ⟨.polynomial 9, [8, 42, 64, 7, 17], ⟨189, true, (168103/1000000)⟩⟩, ⟨.polynomial 10, [42, 88, 37, 90, 41, 89, 10], ⟨37, true, (125419/1000000)⟩⟩, ⟨.polynomial 11, [61, 8, 72, 91, 76, 88, 26], ⟨57, true, (132621/1000000)⟩⟩, ⟨.polynomial 12, [78, 87, 55, 9, 69, 92, 32], ⟨236, true, (73537/500000)⟩⟩, ⟨.polynomial 13, [70, 87, 43, 10, 12, 88, 33], ⟨268, true, (118107/1000000)⟩⟩, ⟨.polynomial 14, [57, 87, 43, 94, 7, 89, 34], ⟨369, true, (73579/500000)⟩⟩, ⟨.polynomial 15, [57, 88, 42, 95, 56, 3, 34], ⟨379, true, (1587/15625)⟩⟩]
def state1 : List Endpoint := [⟨379, true, (1587/15625)⟩, ⟨369, true, (73579/500000)⟩, ⟨268, true, (118107/1000000)⟩, ⟨236, true, (73537/500000)⟩, ⟨57, true, (132621/1000000)⟩, ⟨37, true, (125419/1000000)⟩, ⟨189, true, (168103/1000000)⟩, ⟨179, true, (13129/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [83, 88, 63, 100, 82, 91, 24], ⟨36, true, (12449/100000)⟩⟩, ⟨.polynomial 17, [15, 101, 16, 92, 75, 89, 25], ⟨68, true, (108573/1000000)⟩⟩, ⟨.polynomial 18, [85, 89, 65, 99, 84, 91, 26], ⟨39, true, (7763/25000)⟩⟩, ⟨.polynomial 19, [99, 80, 65, 105, 8, 82, 34], ⟨57, true, (27103/200000)⟩⟩, ⟨.polynomial 20, [66, 80, 4, 83, 64, 81, 35], ⟨579, true, (28673/250000)⟩⟩, ⟨.polynomial 21, [49, 89, 63, 83, 17, 82, 31], ⟨137, true, (33671/250000)⟩⟩, ⟨.polynomial 22, [108, 68, 83, 102, 105, 74, 36], ⟨47, true, (26127/250000)⟩⟩, ⟨.polynomial 23, [0, 67, 92, 75, 99, 69, 48], ⟨479, true, (6397/62500)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (6397/62500)⟩, ⟨47, true, (26127/250000)⟩, ⟨137, true, (33671/250000)⟩, ⟨579, true, (28673/250000)⟩, ⟨57, true, (27103/200000)⟩, ⟨39, true, (7763/25000)⟩, ⟨68, true, (108573/1000000)⟩, ⟨36, true, (12449/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [86, 70, 80, 76, 85, 71, 38], ⟨147, true, (11387/62500)⟩⟩, ⟨.polynomial 25, [52, 72, 15, 71, 16, 70, 28], ⟨178, true, (102949/1000000)⟩⟩, ⟨.polynomial 26, [23, 69, 101, 92, 110, 73, 50], ⟨256, true, (73537/500000)⟩⟩, ⟨.polynomial 27, [102, 20, 97, 74, 100, 70, 51], ⟨569, true, (73579/500000)⟩⟩, ⟨.polynomial 28, [91, 6, 67, 94, 89, 75, 34], ⟨257, true, (22953/200000)⟩⟩, ⟨.polynomial 29, [71, 21, 56, 80, 70, 4, 31], ⟨379, true, (51761/500000)⟩⟩, ⟨.polynomial 30, [117, 69, 110, 91, 27, 80, 44], ⟨47, true, (6599/62500)⟩⟩, ⟨.polynomial 31, [23, 17, 86, 67, 91, 61, 42], ⟨689, true, (27891/200000)⟩⟩]
def state3 : List Endpoint := [⟨689, true, (27891/200000)⟩, ⟨47, true, (6599/62500)⟩, ⟨379, true, (51761/500000)⟩, ⟨257, true, (22953/200000)⟩, ⟨569, true, (73579/500000)⟩, ⟨256, true, (73537/500000)⟩, ⟨178, true, (102949/1000000)⟩, ⟨147, true, (11387/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [112, 59, 105, 74, 13, 64, 35], ⟨78, true, (142737/1000000)⟩⟩, ⟨.polynomial 33, [101, 7, 95, 75, 99, 68, 39], ⟨278, true, (30431/250000)⟩⟩, ⟨.polynomial 34, [81, 61, 67, 76, 27, 66, 37], ⟨178, true, (107471/1000000)⟩⟩, ⟨.polynomial 35, [18, 107, 78], ⟨13, true, (31049/100000)⟩⟩, ⟨.polynomial 36, [19, 106, 21], ⟨39, true, (45581/125000)⟩⟩, ⟨.polynomial 37, [6, 4, 72], ⟨48, true, (341321/1000000)⟩⟩, ⟨.polynomial 38, [113, 108, 10], ⟨59, true, (166579/500000)⟩⟩, ⟨.polynomial 39, [21, 109, 7], ⟨89, true, (85257/250000)⟩⟩]
def state4 : List Endpoint := [⟨89, true, (85257/250000)⟩, ⟨59, true, (166579/500000)⟩, ⟨48, true, (341321/1000000)⟩, ⟨39, true, (45581/125000)⟩, ⟨13, true, (31049/100000)⟩, ⟨178, true, (107471/1000000)⟩, ⟨278, true, (30431/250000)⟩, ⟨78, true, (142737/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [105, 11, 86], ⟨235, true, (60153/200000)⟩⟩, ⟨.polynomial 41, [28, 98, 84], ⟨123, true, (166537/500000)⟩⟩, ⟨.polynomial 42, [103, 8, 77], ⟨248, true, (76931/250000)⟩⟩, ⟨.polynomial 43, [16, 100, 37], ⟨125, true, (368481/1000000)⟩⟩, ⟨.polynomial 44, [15, 10, 76], ⟨258, true, (329489/1000000)⟩⟩, ⟨.polynomial 45, [102, 31, 75], ⟨128, true, (304107/1000000)⟩⟩, ⟨.polynomial 46, [92, 16, 25], ⟨359, true, (155607/500000)⟩⟩, ⟨.polynomial 47, [22, 82, 12], ⟨148, true, (382663/1000000)⟩⟩]
def state5 : List Endpoint := [⟨148, true, (382663/1000000)⟩, ⟨359, true, (155607/500000)⟩, ⟨128, true, (304107/1000000)⟩, ⟨258, true, (329489/1000000)⟩, ⟨125, true, (368481/1000000)⟩, ⟨248, true, (76931/250000)⟩, ⟨123, true, (166537/500000)⟩, ⟨235, true, (60153/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [83, 24, 75], ⟨489, true, (9011/31250)⟩⟩, ⟨.polynomial 49, [81, 28, 76], ⟨589, true, (75173/250000)⟩⟩, ⟨.polynomial 50, [14, 67], ⟨37, true, (66041/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [77, 104, 121, 135, 131, 10, 4], ⟨356, true, (10977/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [78, 105, 122, 136, 19, 18, 79], ⟨678, true, (108527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [78, 99, 33, 2, 15, 102, 91], ⟨478, true, (119359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [78, 97, 126, 37, 131, 106, 94], ⟨456, true, (131727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [79, 98, 127, 38, 16, 8, 88], ⟨569, true, (78911/500000)⟩⟩]
def state6 : List Endpoint := [⟨569, true, (78911/500000)⟩, ⟨456, true, (131727/1000000)⟩, ⟨478, true, (119359/1000000)⟩, ⟨678, true, (108527/1000000)⟩, ⟨356, true, (10977/31250)⟩, ⟨37, true, (66041/500000)⟩, ⟨589, true, (75173/250000)⟩, ⟨489, true, (9011/31250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨569, true, (78911/500000)⟩, ⟨456, true, (131727/1000000)⟩, ⟨478, true, (119359/1000000)⟩, ⟨678, true, (108527/1000000)⟩, ⟨356, true, (10977/31250)⟩, ⟨589, true, (75173/250000)⟩, ⟨489, true, (9011/31250)⟩, ⟨148, true, (382663/1000000)⟩, ⟨128, true, (304107/1000000)⟩, ⟨258, true, (329489/1000000)⟩, ⟨125, true, (368481/1000000)⟩, ⟨248, true, (76931/250000)⟩, ⟨123, true, (166537/500000)⟩, ⟨235, true, (60153/200000)⟩, ⟨89, true, (85257/250000)⟩, ⟨59, true, (166579/500000)⟩, ⟨39, true, (45581/125000)⟩, ⟨178, true, (107471/1000000)⟩, ⟨278, true, (30431/250000)⟩, ⟨78, true, (142737/1000000)⟩, ⟨47, true, (6599/62500)⟩, ⟨379, true, (51761/500000)⟩, ⟨257, true, (22953/200000)⟩, ⟨256, true, (73537/500000)⟩, ⟨147, true, (11387/62500)⟩, ⟨137, true, (33671/250000)⟩, ⟨68, true, (108573/1000000)⟩, ⟨36, true, (12449/100000)⟩, ⟨369, true, (73579/500000)⟩, ⟨189, true, (168103/1000000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨139, true, (108047/500000)⟩, ⟨156, true, (128407/1000000)⟩, ⟨146, true, (156191/1000000)⟩, ⟨138, true, (116957/1000000)⟩, ⟨25, true, (215497/1000000)⟩, ⟨589, false, (170084133211/250000000000)⟩, ⟨489, false, (341896062867/500000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨349, false, (811991850661/1000000000000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨124, false, (874251/1000000)⟩, ⟨239, false, (47013/62500)⟩, ⟨123, false, (41101162263/62500000000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨78, false, (85607/200000)⟩, ⟨59, false, (162022963867/250000000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨349, true, (309863469101/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2748363333/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 26, 27, 29, 31, 34, 38, 39, 41, 46, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 116, 117, 118, 119, 120, 124, 126, 127, 128, 131, 133, 135, 136, 137, 138, 140, 141, 142, 143] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [59, 73, 93, 27, 14, 71, 29], ⟨689, true, (35573/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [57, 3, 20, 21, 104, 91, 90], ⟨237, true, (128369/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [58, 4, 21, 22, 17, 69, 7], ⟨579, true, (80201/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [58, 35, 96, 97, 106, 16, 15], ⟨236, true, (39083/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [59, 36, 97, 98, 106, 92, 91], ⟨246, true, (7173/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [60, 37, 98, 99, 104, 14, 13], ⟨268, true, (78149/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [59, 6, 97, 100, 103, 22], ⟨36, true, (32651/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [58, 86, 93, 5, 42, 104, 102], ⟨57, true, (234407/1000000)⟩⟩]
def state7 : List Endpoint := [⟨57, true, (234407/1000000)⟩, ⟨36, true, (32651/250000)⟩, ⟨268, true, (78149/500000)⟩, ⟨246, true, (7173/31250)⟩, ⟨236, true, (39083/250000)⟩, ⟨579, true, (80201/500000)⟩, ⟨237, true, (128369/1000000)⟩, ⟨689, true, (35573/250000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [59, 87, 94, 6, 18, 84, 78], ⟨157, true, (54859/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [60, 88, 95, 7, 32, 13, 10], ⟨567, true, (10309/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [60, 85, 32, 8, 21, 88, 78], ⟨478, true, (119547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [60, 84, 95, 7, 96, 88, 41], ⟨469, true, (16747/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 45, 96, 7, 101, 90, 46], ⟨368, true, (99289/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [59, 2, 31, 99, 98, 19], ⟨479, true, (5131/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 1,9, true⟩, [60, 3, 32, 100, 97, 44, 43], ⟨179, true, (72889/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [58, 78, 97, 99, 105, 95, 92], ⟨346, true, (337759/1000000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (337759/1000000)⟩, ⟨179, true, (72889/500000)⟩, ⟨479, true, (5131/50000)⟩, ⟨368, true, (99289/1000000)⟩, ⟨469, true, (16747/100000)⟩, ⟨478, true, (119547/1000000)⟩, ⟨567, true, (10309/62500)⟩, ⟨157, true, (54859/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [57, 2, 37, 95, 28, 103, 99], ⟨127, true, (321203/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [57, 8, 42, 92, 95, 85, 24], ⟨478, true, (30937/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [56, 35, 0, 42, 108, 30, 107], ⟨237, true, (159209/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [56, 81, 5, 1, 121, 118, 117], ⟨27, true, (27587/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [57, 82, 6, 2, 100, 54, 51], ⟨137, true, (96763/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [58, 83, 7, 3, 5, 8, 49], ⟨367, true, (28077/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [58, 84, 19, 87, 119, 118, 38], ⟨37, true, (47997/250000)⟩⟩, ⟨.polynomial 51, [38, 84], ⟨259, true, (24851/100000)⟩⟩]
def state9 : List Endpoint := [⟨259, true, (24851/100000)⟩, ⟨37, true, (47997/250000)⟩, ⟨367, true, (28077/200000)⟩, ⟨137, true, (96763/500000)⟩, ⟨27, true, (27587/200000)⟩, ⟨237, true, (159209/1000000)⟩, ⟨478, true, (30937/250000)⟩, ⟨127, true, (321203/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨259, true, (24851/100000)⟩, ⟨37, true, (47997/250000)⟩, ⟨367, true, (28077/200000)⟩, ⟨137, true, (96763/500000)⟩, ⟨27, true, (27587/200000)⟩, ⟨237, true, (159209/1000000)⟩, ⟨478, true, (30937/250000)⟩, ⟨127, true, (321203/1000000)⟩, ⟨179, true, (72889/500000)⟩, ⟨469, true, (16747/100000)⟩, ⟨567, true, (10309/62500)⟩, ⟨157, true, (54859/250000)⟩, ⟨57, true, (234407/1000000)⟩, ⟨36, true, (32651/250000)⟩, ⟨268, true, (78149/500000)⟩, ⟨236, true, (39083/250000)⟩, ⟨579, true, (80201/500000)⟩, ⟨689, true, (35573/250000)⟩, ⟨569, true, (78911/500000)⟩, ⟨456, true, (131727/1000000)⟩, ⟨678, true, (108527/1000000)⟩, ⟨123, true, (166537/500000)⟩, ⟨178, true, (107471/1000000)⟩, ⟨78, true, (142737/1000000)⟩, ⟨68, true, (108573/1000000)⟩, ⟨369, true, (73579/500000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨146, true, (156191/1000000)⟩, ⟨589, false, (170084133211/250000000000)⟩, ⟨489, false, (341896062867/500000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨349, false, (811991850661/1000000000000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨124, false, (874251/1000000)⟩, ⟨239, false, (47013/62500)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨78, false, (85607/200000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2748363333/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 27, 36, 41, 43, 50, 52, 54, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [21, 35], ⟨239, true, (125507/500000)⟩⟩, ⟨.polynomial 53, [14, 79, 26], ⟨39, true, (185381/500000)⟩⟩, ⟨.polynomial 54, [14, 25, 57], ⟨58, true, (7346/15625)⟩⟩, ⟨.polynomial 55, [84, 81, 21], ⟨59, true, (171911/500000)⟩⟩, ⟨.polynomial 56, [28, 82, 21], ⟨89, true, (68773/200000)⟩⟩, ⟨.polynomial 57, [10, 79, 72], ⟨234, true, (345209/1000000)⟩⟩, ⟨.polynomial 58, [21, 78, 68], ⟨123, true, (85583/250000)⟩⟩, ⟨.polynomial 0, [79, 21, 61], ⟨128, true, (171149/500000)⟩⟩]
def state10 : List Endpoint := [⟨128, true, (171149/500000)⟩, ⟨123, true, (85583/250000)⟩, ⟨234, true, (345209/1000000)⟩, ⟨89, true, (68773/200000)⟩, ⟨59, true, (171911/500000)⟩, ⟨58, true, (7346/15625)⟩, ⟨39, true, (185381/500000)⟩, ⟨239, true, (125507/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [72, 10, 18], ⟨356, true, (398329/1000000)⟩⟩, ⟨.polynomial 1, [20, 64, 31], ⟨158, true, (419907/1000000)⟩⟩, ⟨.polynomial 60, [20, 65, 30], ⟨568, true, (366471/1000000)⟩⟩, ⟨.polynomial 61, [66, 27, 63], ⟨589, true, (173201/500000)⟩⟩, ⟨.polynomial 2, [102, 8, 97, 96, 59], ⟨25, true, (22279/100000)⟩⟩, ⟨.polynomial 3, [6, 79, 90, 81, 55], ⟨138, true, (62957/500000)⟩⟩, ⟨.polynomial 6, [7, 70, 85, 79, 50], ⟨139, true, (223239/1000000)⟩⟩, ⟨.polynomial 9, [7, 71, 86, 5, 51], ⟨189, true, (18073/100000)⟩⟩]
def state11 : List Endpoint := [⟨189, true, (18073/100000)⟩, ⟨139, true, (223239/1000000)⟩, ⟨138, true, (62957/500000)⟩, ⟨25, true, (22279/100000)⟩, ⟨589, true, (173201/500000)⟩, ⟨568, true, (366471/1000000)⟩, ⟨158, true, (419907/1000000)⟩, ⟨356, true, (398329/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [99, 68, 11, 77, 59], ⟨389, true, (47459/500000)⟩⟩, ⟨.polynomial 12, [10, 98, 79, 4, 89, 101, 62], ⟨236, true, (157061/1000000)⟩⟩, ⟨.polynomial 15, [79, 14, 70, 102, 1, 30, 62], ⟨379, true, (59881/500000)⟩⟩, ⟨.polynomial 63, [84, 97, 81, 15, 10, 98, 66], ⟨156, true, (144863/1000000)⟩⟩, ⟨.polynomial 64, [104, 92, 11, 108, 101, 13, 56], ⟨36, true, (18137/125000)⟩⟩, ⟨.polynomial 65, [103, 93, 40, 109, 102, 96, 57], ⟨46, true, (48789/500000)⟩⟩, ⟨.polynomial 66, [103, 14, 11, 110, 19, 94, 58], ⟨68, true, (132997/1000000)⟩⟩, ⟨.polynomial 22, [112, 87, 97, 107, 27, 92, 64], ⟨47, true, (111909/1000000)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (111909/1000000)⟩, ⟨68, true, (132997/1000000)⟩, ⟨46, true, (48789/500000)⟩, ⟨36, true, (18137/125000)⟩, ⟨156, true, (144863/1000000)⟩, ⟨379, true, (59881/500000)⟩, ⟨236, true, (157061/1000000)⟩, ⟨389, true, (47459/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [99, 88, 31, 93, 98, 89, 65], ⟨147, true, (189143/1000000)⟩⟩, ⟨.polynomial 25, [77, 90, 9, 89, 33, 88, 56], ⟨178, true, (109661/1000000)⟩⟩, ⟨.polynomial 28, [102, 29, 85, 19, 100, 91, 60], ⟨257, true, (133323/1000000)⟩⟩, ⟨.polynomial 67, [83, 9, 98, 18, 27, 89, 63], ⟨369, true, (36113/200000)⟩⟩, ⟨.polynomial 68, [16, 4, 23, 87, 24, 34, 72], ⟨479, true, (129273/1000000)⟩⟩, ⟨.polynomial 69, [119, 47, 28, 110, 114, 20, 76], ⟨256, true, (180433/1000000)⟩⟩, ⟨.polynomial 70, [86, 44, 101, 19, 30, 84, 66], ⟨689, true, (169697/1000000)⟩⟩, ⟨.polynomial 32, [115, 83, 27, 92, 29, 86, 62], ⟨78, true, (31693/200000)⟩⟩]
def state13 : List Endpoint := [⟨78, true, (31693/200000)⟩, ⟨689, true, (169697/1000000)⟩, ⟨256, true, (180433/1000000)⟩, ⟨479, true, (129273/1000000)⟩, ⟨369, true, (36113/200000)⟩, ⟨257, true, (133323/1000000)⟩, ⟨178, true, (109661/1000000)⟩, ⟨147, true, (189143/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 33, [26, 6, 107, 93, 25, 38, 66], ⟨278, true, (37737/250000)⟩⟩, ⟨.polynomial 71, [108, 85, 59, 0, 104, 39, 70], ⟨178, true, (117551/1000000)⟩⟩, ⟨.polynomial 36, [13, 112, 6], ⟨39, true, (418661/1000000)⟩⟩, ⟨.polynomial 72, [13, 113, 44], ⟨49, true, (11189/31250)⟩⟩, ⟨.polynomial 37, [12, 4, 42], ⟨48, true, (197061/500000)⟩⟩, ⟨.polynomial 39, [14, 115, 6], ⟨89, true, (197847/500000)⟩⟩, ⟨.polynomial 40, [43, 11, 102], ⟨235, true, (96383/250000)⟩⟩, ⟨.polynomial 43, [9, 111, 19], ⟨125, true, (52287/125000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (52287/125000)⟩, ⟨235, true, (96383/250000)⟩, ⟨89, true, (197847/500000)⟩, ⟨48, true, (197061/500000)⟩, ⟨49, true, (11189/31250)⟩, ⟨39, true, (418661/1000000)⟩, ⟨178, true, (117551/1000000)⟩, ⟨278, true, (37737/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨125, true, (52287/125000)⟩, ⟨235, true, (96383/250000)⟩, ⟨89, true, (197847/500000)⟩, ⟨48, true, (197061/500000)⟩, ⟨49, true, (11189/31250)⟩, ⟨39, true, (418661/1000000)⟩, ⟨178, true, (117551/1000000)⟩, ⟨278, true, (37737/250000)⟩, ⟨78, true, (31693/200000)⟩, ⟨256, true, (180433/1000000)⟩, ⟨479, true, (129273/1000000)⟩, ⟨369, true, (36113/200000)⟩, ⟨257, true, (133323/1000000)⟩, ⟨147, true, (189143/1000000)⟩, ⟨47, true, (111909/1000000)⟩, ⟨46, true, (48789/500000)⟩, ⟨36, true, (18137/125000)⟩, ⟨156, true, (144863/1000000)⟩, ⟨379, true, (59881/500000)⟩, ⟨139, true, (223239/1000000)⟩, ⟨138, true, (62957/500000)⟩, ⟨25, true, (22279/100000)⟩, ⟨589, true, (173201/500000)⟩, ⟨128, true, (171149/500000)⟩, ⟨234, true, (345209/1000000)⟩, ⟨59, true, (171911/500000)⟩, ⟨37, true, (47997/250000)⟩, ⟨137, true, (96763/500000)⟩, ⟨27, true, (27587/200000)⟩, ⟨237, true, (159209/1000000)⟩, ⟨478, true, (30937/250000)⟩, ⟨127, true, (321203/1000000)⟩, ⟨57, true, (234407/1000000)⟩, ⟨579, true, (80201/500000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨146, true, (156191/1000000)⟩, ⟨589, false, (170084133211/250000000000)⟩, ⟨489, false, (341896062867/500000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨349, false, (811991850661/1000000000000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨124, false, (874251/1000000)⟩, ⟨239, false, (47013/62500)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨78, false, (85607/200000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2748363333/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 25, 26, 27, 28, 32, 34, 36, 41, 43, 44, 45, 46, 47, 52, 56, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [12, 7, 63], ⟨258, true, (377271/1000000)⟩⟩, ⟨.polynomial 73, [76, 19, 11], ⟨349, true, (68407/200000)⟩⟩, ⟨.polynomial 46, [74, 20, 35], ⟨359, true, (93291/250000)⟩⟩, ⟨.polynomial 47, [16, 33, 9], ⟨148, true, (215221/500000)⟩⟩, ⟨.polynomial 74, [28], ⟨123, true, (345209/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [64, 83, 91, 100, 97, 6, 2], ⟨356, true, (102429/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [65, 84, 92, 101, 14, 13, 66], ⟨678, true, (117423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [65, 79, 39, 33, 10, 81, 73], ⟨478, true, (31241/250000)⟩⟩]
def state15 : List Endpoint := [⟨478, true, (31241/250000)⟩, ⟨678, true, (117423/1000000)⟩, ⟨356, true, (102429/250000)⟩, ⟨123, true, (345209/1000000)⟩, ⟨148, true, (215221/500000)⟩, ⟨359, true, (93291/250000)⟩, ⟨349, true, (68407/200000)⟩, ⟨258, true, (377271/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [65, 78, 96, 24, 98, 85, 76], ⟨456, true, (26357/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [66, 79, 97, 25, 13, 7, 43], ⟨469, true, (174543/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [67, 80, 98, 26, 35, 7, 74], ⟨569, true, (168091/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [65, 3, 19, 25, 36, 76, 33], ⟨579, true, (21567/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [65, 29, 100, 101, 110, 13, 7], ⟨236, true, (42509/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [66, 30, 101, 102, 110, 97, 96], ⟨246, true, (229543/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [67, 31, 102, 103, 42, 26, 45], ⟨267, true, (40227/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [68, 32, 103, 104, 109, 14, 38], ⟨268, true, (21057/125000)⟩⟩]
def state16 : List Endpoint := [⟨268, true, (21057/125000)⟩, ⟨267, true, (40227/250000)⟩, ⟨246, true, (229543/1000000)⟩, ⟨236, true, (42509/250000)⟩, ⟨579, true, (21567/125000)⟩, ⟨569, true, (168091/1000000)⟩, ⟨469, true, (174543/1000000)⟩, ⟨456, true, (26357/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [66, 91, 98, 45, 37, 108, 106], ⟨57, true, (117719/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [67, 92, 99, 46, 17, 90, 85], ⟨157, true, (226481/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [68, 93, 100, 47, 27, 12, 9], ⟨567, true, (177969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 54, 99, 5, 104, 93, 39], ⟨368, true, (101641/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [63, 81, 98, 100, 44, 96, 18], ⟨346, true, (191509/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 31, 39, 96, 91, 56, 82], ⟨167, true, (1279/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 4, 49, 94, 96, 88, 18], ⟨478, true, (6441/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [61, 29, 0, 36, 47, 18, 108], ⟨237, true, (8789/50000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (8789/50000)⟩, ⟨478, true, (6441/50000)⟩, ⟨167, true, (1279/12500)⟩, ⟨346, true, (191509/500000)⟩, ⟨368, true, (101641/1000000)⟩, ⟨567, true, (177969/1000000)⟩, ⟨157, true, (226481/1000000)⟩, ⟨57, true, (117719/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [61, 84, 34, 1, 121, 118, 117], ⟨27, true, (69657/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [62, 85, 35, 2, 101, 45, 44], ⟨137, true, (201659/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [63, 86, 36, 3, 5, 6, 37], ⟨367, true, (77389/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [63, 87, 15, 90, 119, 118, 32], ⟨37, true, (49843/250000)⟩⟩, ⟨.polynomial 52, [23, 71], ⟨239, true, (260159/1000000)⟩⟩, ⟨.polynomial 75, [1, 43, 104], ⟨34, true, (404281/1000000)⟩⟩, ⟨.polynomial 76, [45, 116, 20], ⟨49, true, (365121/1000000)⟩⟩, ⟨.polynomial 54, [14, 39, 94], ⟨58, true, (486903/1000000)⟩⟩]
def state18 : List Endpoint := [⟨58, true, (486903/1000000)⟩, ⟨49, true, (365121/1000000)⟩, ⟨34, true, (404281/1000000)⟩, ⟨239, true, (260159/1000000)⟩, ⟨37, true, (49843/250000)⟩, ⟨367, true, (77389/500000)⟩, ⟨137, true, (201659/1000000)⟩, ⟨27, true, (69657/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨58, true, (486903/1000000)⟩, ⟨49, true, (365121/1000000)⟩, ⟨34, true, (404281/1000000)⟩, ⟨239, true, (260159/1000000)⟩, ⟨367, true, (77389/500000)⟩, ⟨137, true, (201659/1000000)⟩, ⟨27, true, (69657/500000)⟩, ⟨237, true, (8789/50000)⟩, ⟨478, true, (6441/50000)⟩, ⟨167, true, (1279/12500)⟩, ⟨567, true, (177969/1000000)⟩, ⟨157, true, (226481/1000000)⟩, ⟨57, true, (117719/500000)⟩, ⟨268, true, (21057/125000)⟩, ⟨267, true, (40227/250000)⟩, ⟨236, true, (42509/250000)⟩, ⟨579, true, (21567/125000)⟩, ⟨569, true, (168091/1000000)⟩, ⟨678, true, (117423/1000000)⟩, ⟨89, true, (197847/500000)⟩, ⟨39, true, (418661/1000000)⟩, ⟨178, true, (117551/1000000)⟩, ⟨257, true, (133323/1000000)⟩, ⟨379, true, (59881/500000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨146, true, (156191/1000000)⟩, ⟨589, false, (170084133211/250000000000)⟩, ⟨489, false, (341896062867/500000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨349, false, (811991850661/1000000000000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨239, false, (47013/62500)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨78, false, (85607/200000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 20, 21, 25, 34, 37, 38, 44, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 55, [78, 75, 17], ⟨59, true, (354091/1000000)⟩⟩, ⟨.polynomial 57, [8, 72, 65], ⟨234, true, (18089/50000)⟩⟩, ⟨.polynomial 77, [9, 24, 63], ⟨235, true, (402103/1000000)⟩⟩, ⟨.polynomial 58, [18, 72, 62], ⟨123, true, (89009/250000)⟩⟩, ⟨.polynomial 78, [73, 18, 13], ⟨127, true, (89057/250000)⟩⟩, ⟨.polynomial 0, [74, 18, 56], ⟨128, true, (44307/125000)⟩⟩, ⟨.polynomial 59, [67, 10, 16], ⟨356, true, (425747/1000000)⟩⟩, ⟨.polynomial 79, [68, 30, 23], ⟨359, true, (192649/500000)⟩⟩]
def state19 : List Endpoint := [⟨359, true, (192649/500000)⟩, ⟨356, true, (425747/1000000)⟩, ⟨128, true, (44307/125000)⟩, ⟨127, true, (89057/250000)⟩, ⟨123, true, (89009/250000)⟩, ⟨235, true, (402103/1000000)⟩, ⟨234, true, (18089/50000)⟩, ⟨59, true, (354091/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 60, [18, 60, 26], ⟨568, true, (48549/125000)⟩⟩, ⟨.polynomial 61, [61, 25, 58], ⟨589, true, (44817/125000)⟩⟩, ⟨.polynomial 80, [96, 11, 92, 12, 54], ⟨24, true, (44381/250000)⟩⟩, ⟨.polynomial 2, [97, 10, 93, 92, 55], ⟨25, true, (44789/200000)⟩⟩, ⟨.polynomial 3, [8, 75, 86, 77, 51], ⟨138, true, (31963/250000)⟩⟩, ⟨.polynomial 81, [1, 5, 12, 10, 60], ⟨259, true, (261003/1000000)⟩⟩, ⟨.polynomial 6, [10, 67, 82, 76, 48], ⟨139, true, (44957/200000)⟩⟩, ⟨.polynomial 62, [95, 64, 34, 73, 55], ⟨389, true, (106179/1000000)⟩⟩]
def state20 : List Endpoint := [⟨389, true, (106179/1000000)⟩, ⟨139, true, (44957/200000)⟩, ⟨259, true, (261003/1000000)⟩, ⟨138, true, (31963/250000)⟩, ⟨25, true, (44789/200000)⟩, ⟨24, true, (44381/250000)⟩, ⟨589, true, (44817/125000)⟩, ⟨568, true, (48549/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 15, [74, 15, 65, 97, 0, 28, 57], ⟨379, true, (30997/250000)⟩⟩, ⟨.polynomial 63, [79, 92, 76, 16, 10, 93, 61], ⟨156, true, (149103/1000000)⟩⟩, ⟨.polynomial 64, [99, 87, 11, 103, 96, 14, 52], ⟨36, true, (18717/125000)⟩⟩, ⟨.polynomial 66, [97, 13, 10, 104, 19, 88, 53], ⟨68, true, (138733/1000000)⟩⟩, ⟨.polynomial 22, [9, 81, 91, 101, 26, 86, 58], ⟨47, true, (56169/500000)⟩⟩, ⟨.polynomial 24, [93, 82, 16, 87, 92, 83, 59], ⟨147, true, (6091/31250)⟩⟩, ⟨.polynomial 28, [95, 27, 78, 18, 93, 84, 54], ⟨257, true, (27283/200000)⟩⟩, ⟨.polynomial 67, [76, 38, 91, 16, 9, 82, 57], ⟨369, true, (192717/1000000)⟩⟩]
def state21 : List Endpoint := [⟨369, true, (192717/1000000)⟩, ⟨257, true, (27283/200000)⟩, ⟨147, true, (6091/31250)⟩, ⟨47, true, (56169/500000)⟩, ⟨68, true, (138733/1000000)⟩, ⟨36, true, (18717/125000)⟩, ⟨156, true, (149103/1000000)⟩, ⟨379, true, (30997/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 68, [14, 3, 43, 80, 23, 32, 65], ⟨479, true, (69999/500000)⟩⟩, ⟨.polynomial 69, [111, 42, 28, 103, 107, 18, 69], ⟨256, true, (191871/1000000)⟩⟩, ⟨.polynomial 70, [79, 39, 94, 17, 12, 77, 60], ⟨689, true, (179897/1000000)⟩⟩, ⟨.polynomial 32, [108, 76, 26, 85, 47, 79, 56], ⟨78, true, (8289/50000)⟩⟩, ⟨.polynomial 33, [26, 49, 100, 86, 24, 36, 60], ⟨278, true, (160297/1000000)⟩⟩, ⟨.polynomial 71, [101, 78, 53, 0, 97, 37, 64], ⟨178, true, (15039/125000)⟩⟩, ⟨.polynomial 36, [11, 105, 6], ⟨39, true, (435453/1000000)⟩⟩, ⟨.polynomial 39, [11, 106, 4], ⟨89, true, (41163/100000)⟩⟩]
def state22 : List Endpoint := [⟨89, true, (41163/100000)⟩, ⟨39, true, (435453/1000000)⟩, ⟨178, true, (15039/125000)⟩, ⟨278, true, (160297/1000000)⟩, ⟨78, true, (8289/50000)⟩, ⟨689, true, (179897/1000000)⟩, ⟨256, true, (191871/1000000)⟩, ⟨479, true, (69999/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [39, 9, 93], ⟨235, true, (81039/200000)⟩⟩, ⟨.polynomial 43, [7, 102, 15], ⟨125, true, (216987/500000)⟩⟩, ⟨.polynomial 44, [11, 5, 86], ⟨258, true, (24357/62500)⟩⟩, ⟨.polynomial 73, [99, 18, 10], ⟨349, true, (178493/500000)⟩⟩, ⟨.polynomial 46, [97, 19, 52], ⟨359, true, (97381/250000)⟩⟩, ⟨.polynomial 47, [15, 45, 7], ⟨148, true, (111011/250000)⟩⟩, ⟨.polynomial 82, [49, 90, 8], ⟨158, true, (439793/1000000)⟩⟩, ⟨.polynomial 74, [37], ⟨123, true, (18089/50000)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (18089/50000)⟩, ⟨158, true, (439793/1000000)⟩, ⟨148, true, (111011/250000)⟩, ⟨359, true, (97381/250000)⟩, ⟨349, true, (178493/500000)⟩, ⟨258, true, (24357/62500)⟩, ⟨125, true, (216987/500000)⟩, ⟨235, true, (81039/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [88, 107, 115, 124, 12, 11, 89], ⟨678, true, (1509/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [87, 100, 118, 22, 120, 107, 98], ⟨456, true, (65899/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [88, 101, 119, 23, 41, 5, 95], ⟨569, true, (10741/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [86, 51, 15, 22, 42, 97, 33], ⟨579, true, (177547/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [86, 26, 121, 122, 130, 11, 4], ⟨236, true, (4379/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [87, 27, 122, 123, 51, 22, 40], ⟨267, true, (168157/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [88, 28, 123, 124, 129, 11, 40], ⟨268, true, (34387/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [86, 111, 118, 54, 35, 128, 126], ⟨57, true, (235601/1000000)⟩⟩]
def state24 : List Endpoint := [⟨57, true, (235601/1000000)⟩, ⟨268, true, (34387/200000)⟩, ⟨267, true, (168157/1000000)⟩, ⟨236, true, (4379/25000)⟩, ⟨579, true, (177547/1000000)⟩, ⟨569, true, (10741/62500)⟩, ⟨456, true, (65899/500000)⟩, ⟨678, true, (1509/12500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨57, true, (235601/1000000)⟩, ⟨268, true, (34387/200000)⟩, ⟨267, true, (168157/1000000)⟩, ⟨236, true, (4379/25000)⟩, ⟨579, true, (177547/1000000)⟩, ⟨569, true, (10741/62500)⟩, ⟨456, true, (65899/500000)⟩, ⟨678, true, (1509/12500)⟩, ⟨123, true, (18089/50000)⟩, ⟨158, true, (439793/1000000)⟩, ⟨148, true, (111011/250000)⟩, ⟨349, true, (178493/500000)⟩, ⟨125, true, (216987/500000)⟩, ⟨89, true, (41163/100000)⟩, ⟨39, true, (435453/1000000)⟩, ⟨178, true, (15039/125000)⟩, ⟨278, true, (160297/1000000)⟩, ⟨78, true, (8289/50000)⟩, ⟨256, true, (191871/1000000)⟩, ⟨479, true, (69999/500000)⟩, ⟨369, true, (192717/1000000)⟩, ⟨257, true, (27283/200000)⟩, ⟨147, true, (6091/31250)⟩, ⟨379, true, (30997/250000)⟩, ⟨389, true, (106179/1000000)⟩, ⟨139, true, (44957/200000)⟩, ⟨138, true, (31963/250000)⟩, ⟨24, true, (44381/250000)⟩, ⟨356, true, (425747/1000000)⟩, ⟨234, true, (18089/50000)⟩, ⟨137, true, (201659/1000000)⟩, ⟨237, true, (8789/50000)⟩, ⟨478, true, (6441/50000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨146, true, (156191/1000000)⟩, ⟨589, false, (170084133211/250000000000)⟩, ⟨489, false, (341896062867/500000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨349, false, (811991850661/1000000000000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨239, false, (47013/62500)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 31, 32, 33, 35, 37, 41, 46, 53, 55, 56, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [48, 72, 79, 31, 18, 28, 6], ⟨567, true, (181863/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [46, 33, 17, 80, 13, 66, 10], ⟨157, true, (230537/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [44, 60, 77, 79, 31, 75, 13], ⟨346, true, (395357/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [45, 61, 78, 80, 85, 29, 27], ⟨368, true, (10241/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 23, 27, 76, 71, 38, 62], ⟨167, true, (102649/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [44, 3, 35, 74, 76, 68, 15], ⟨478, true, (130263/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [43, 21, 0, 28, 35, 14, 88], ⟨237, true, (45681/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [43, 64, 26, 1, 34, 98, 97], ⟨27, true, (17491/125000)⟩⟩]
def state25 : List Endpoint := [⟨27, true, (17491/125000)⟩, ⟨237, true, (45681/250000)⟩, ⟨478, true, (130263/1000000)⟩, ⟨167, true, (102649/1000000)⟩, ⟨368, true, (10241/100000)⟩, ⟨346, true, (395357/1000000)⟩, ⟨157, true, (230537/1000000)⟩, ⟨567, true, (181863/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [44, 65, 27, 2, 81, 34, 33], ⟨137, true, (25433/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [45, 66, 28, 3, 6, 5, 29], ⟨367, true, (4983/31250)⟩⟩, ⟨.polynomial 52, [18, 52], ⟨239, true, (272647/1000000)⟩⟩, ⟨.polynomial 54, [11, 28, 71], ⟨58, true, (494381/1000000)⟩⟩, ⟨.polynomial 55, [98, 95, 17], ⟨59, true, (11183/31250)⟩⟩, ⟨.polynomial 57, [6, 92, 85], ⟨234, true, (92181/250000)⟩⟩, ⟨.polynomial 77, [7, 35, 83], ⟨235, true, (412139/1000000)⟩⟩, ⟨.polynomial 78, [92, 17, 10], ⟨127, true, (181903/500000)⟩⟩]
def state26 : List Endpoint := [⟨127, true, (181903/500000)⟩, ⟨235, true, (412139/1000000)⟩, ⟨234, true, (92181/250000)⟩, ⟨59, true, (11183/31250)⟩, ⟨58, true, (494381/1000000)⟩, ⟨239, true, (272647/1000000)⟩, ⟨367, true, (4983/31250)⟩, ⟨137, true, (25433/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 0, [93, 17, 75], ⟨128, true, (71587/200000)⟩⟩, ⟨.polynomial 59, [86, 7, 16], ⟨356, true, (434319/1000000)⟩⟩, ⟨.polynomial 79, [87, 41, 22], ⟨359, true, (78907/200000)⟩⟩, ⟨.polynomial 60, [18, 79, 26], ⟨568, true, (395583/1000000)⟩⟩, ⟨.polynomial 61, [80, 24, 77], ⟨589, true, (363547/1000000)⟩⟩, ⟨.polynomial 2, [115, 8, 111, 110, 73], ⟨25, true, (224369/1000000)⟩⟩, ⟨.polynomial 83, [116, 100, 112, 8, 68], ⟨24, true, (178823/1000000)⟩⟩, ⟨.polynomial 84, [111, 46, 37, 89, 76], ⟨389, true, (110271/1000000)⟩⟩]
def state27 : List Endpoint := [⟨389, true, (110271/1000000)⟩, ⟨24, true, (178823/1000000)⟩, ⟨25, true, (224369/1000000)⟩, ⟨589, true, (363547/1000000)⟩, ⟨568, true, (395583/1000000)⟩, ⟨359, true, (78907/200000)⟩, ⟨356, true, (434319/1000000)⟩, ⟨128, true, (71587/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 3, [32, 95, 106, 97, 72], ⟨138, true, (16083/125000)⟩⟩, ⟨.polynomial 81, [3, 6, 12, 10, 80], ⟨259, true, (269383/1000000)⟩⟩, ⟨.polynomial 6, [34, 87, 102, 96, 69], ⟨139, true, (225433/1000000)⟩⟩, ⟨.polynomial 15, [93, 14, 84, 116, 3, 27, 76], ⟨379, true, (31377/250000)⟩⟩, ⟨.polynomial 63, [98, 111, 95, 15, 10, 112, 80], ⟨156, true, (150491/1000000)⟩⟩, ⟨.polynomial 64, [118, 106, 11, 122, 115, 37, 72], ⟨36, true, (151351/1000000)⟩⟩, ⟨.polynomial 66, [116, 13, 10, 123, 18, 107, 73], ⟨68, true, (7039/50000)⟩⟩, ⟨.polynomial 22, [8, 100, 110, 120, 23, 105, 78], ⟨47, true, (112599/1000000)⟩⟩]
def state28 : List Endpoint := [⟨47, true, (112599/1000000)⟩, ⟨68, true, (7039/50000)⟩, ⟨36, true, (151351/1000000)⟩, ⟨156, true, (150491/1000000)⟩, ⟨379, true, (31377/250000)⟩, ⟨139, true, (225433/1000000)⟩, ⟨259, true, (269383/1000000)⟩, ⟨138, true, (16083/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨47, true, (112599/1000000)⟩, ⟨68, true, (7039/50000)⟩, ⟨36, true, (151351/1000000)⟩, ⟨156, true, (150491/1000000)⟩, ⟨379, true, (31377/250000)⟩, ⟨139, true, (225433/1000000)⟩, ⟨259, true, (269383/1000000)⟩, ⟨138, true, (16083/125000)⟩, ⟨389, true, (110271/1000000)⟩, ⟨24, true, (178823/1000000)⟩, ⟨25, true, (224369/1000000)⟩, ⟨589, true, (363547/1000000)⟩, ⟨568, true, (395583/1000000)⟩, ⟨356, true, (434319/1000000)⟩, ⟨128, true, (71587/200000)⟩, ⟨127, true, (181903/500000)⟩, ⟨234, true, (92181/250000)⟩, ⟨59, true, (11183/31250)⟩, ⟨239, true, (272647/1000000)⟩, ⟨137, true, (25433/125000)⟩, ⟨27, true, (17491/125000)⟩, ⟨237, true, (45681/250000)⟩, ⟨478, true, (130263/1000000)⟩, ⟨157, true, (230537/1000000)⟩, ⟨268, true, (34387/200000)⟩, ⟨236, true, (4379/25000)⟩, ⟨579, true, (177547/1000000)⟩, ⟨569, true, (10741/62500)⟩, ⟨123, true, (18089/50000)⟩, ⟨89, true, (41163/100000)⟩, ⟨39, true, (435453/1000000)⟩, ⟨178, true, (15039/125000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨146, true, (156191/1000000)⟩, ⟨589, false, (170084133211/250000000000)⟩, ⟨489, false, (341896062867/500000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨349, false, (811991850661/1000000000000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨239, false, (47013/62500)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 23, 24, 25, 26, 30, 33, 35, 36, 37, 40, 45, 46, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 24, [79, 68, 15, 73, 78, 69, 46], ⟨147, true, (613/3125)⟩⟩, ⟨.polynomial 28, [81, 20, 64, 29, 79, 70, 41], ⟨257, true, (34347/250000)⟩⟩, ⟨.polynomial 67, [62, 27, 77, 15, 8, 68, 44], ⟨369, true, (98571/500000)⟩⟩, ⟨.polynomial 68, [14, 3, 32, 66, 20, 25, 51], ⟨479, true, (71791/500000)⟩⟩, ⟨.polynomial 69, [97, 31, 22, 89, 93, 17, 55], ⟨256, true, (196593/1000000)⟩⟩, ⟨.polynomial 70, [65, 29, 80, 17, 11, 63, 47], ⟨689, true, (45917/250000)⟩⟩, ⟨.polynomial 32, [94, 62, 23, 71, 36, 65, 43], ⟨78, true, (33673/200000)⟩⟩, ⟨.polynomial 33, [23, 38, 86, 72, 35, 29, 47], ⟨278, true, (163839/1000000)⟩⟩]
def state29 : List Endpoint := [⟨278, true, (163839/1000000)⟩, ⟨78, true, (33673/200000)⟩, ⟨689, true, (45917/250000)⟩, ⟨256, true, (196593/1000000)⟩, ⟨479, true, (71791/500000)⟩, ⟨369, true, (98571/500000)⟩, ⟨257, true, (34347/250000)⟩, ⟨147, true, (613/3125)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 71, [87, 64, 40, 0, 83, 30, 51], ⟨178, true, (30301/250000)⟩⟩, ⟨.polynomial 36, [11, 91, 6], ⟨39, true, (441493/1000000)⟩⟩, ⟨.polynomial 39, [11, 92, 4], ⟨89, true, (52181/125000)⟩⟩, ⟨.polynomial 40, [32, 9, 79], ⟨235, true, (51639/125000)⟩⟩, ⟨.polynomial 43, [7, 88, 15], ⟨125, true, (110021/250000)⟩⟩, ⟨.polynomial 44, [11, 5, 72], ⟨258, true, (394227/1000000)⟩⟩, ⟨.polynomial 73, [85, 18, 10], ⟨349, true, (36209/100000)⟩⟩, ⟨.polynomial 46, [83, 19, 41], ⟨359, true, (79211/200000)⟩⟩]
def state30 : List Endpoint := [⟨359, true, (79211/200000)⟩, ⟨349, true, (36209/100000)⟩, ⟨258, true, (394227/1000000)⟩, ⟨125, true, (110021/250000)⟩, ⟨235, true, (51639/125000)⟩, ⟨89, true, (52181/125000)⟩, ⟨39, true, (441493/1000000)⟩, ⟨178, true, (30301/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 47, [15, 38, 7], ⟨148, true, (447627/1000000)⟩⟩, ⟨.polynomial 82, [40, 76, 8], ⟨158, true, (444741/1000000)⟩⟩, ⟨.polynomial 74, [34], ⟨123, true, (92181/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [74, 93, 101, 110, 12, 11, 75], ⟨678, true, (121933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [73, 86, 104, 22, 106, 93, 84], ⟨456, true, (65901/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [74, 87, 105, 23, 38, 5, 81], ⟨569, true, (2708/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [72, 44, 15, 22, 39, 83, 33], ⟨579, true, (179547/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [72, 26, 107, 108, 116, 11, 4], ⟨236, true, (177261/1000000)⟩⟩]
def state31 : List Endpoint := [⟨236, true, (177261/1000000)⟩, ⟨579, true, (179547/1000000)⟩, ⟨569, true, (2708/15625)⟩, ⟨456, true, (65901/500000)⟩, ⟨678, true, (121933/1000000)⟩, ⟨123, true, (92181/250000)⟩, ⟨158, true, (444741/1000000)⟩, ⟨148, true, (447627/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [73, 27, 108, 109, 44, 22, 39], ⟨267, true, (42497/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [74, 28, 109, 110, 115, 11, 39], ⟨268, true, (34613/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [73, 97, 104, 47, 36, 114, 112], ⟨57, true, (235661/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [74, 98, 105, 48, 22, 40, 6], ⟨567, true, (91873/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [72, 50, 20, 106, 15, 92, 10], ⟨157, true, (58281/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [70, 86, 103, 105, 45, 101, 14], ⟨346, true, (399821/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [71, 87, 104, 106, 111, 37, 38], ⟨368, true, (103371/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 27, 35, 102, 97, 64, 88], ⟨167, true, (102767/1000000)⟩⟩]
def state32 : List Endpoint := [⟨167, true, (102767/1000000)⟩, ⟨368, true, (103371/1000000)⟩, ⟨346, true, (399821/1000000)⟩, ⟨157, true, (58281/250000)⟩, ⟨567, true, (91873/500000)⟩, ⟨57, true, (235661/1000000)⟩, ⟨268, true, (34613/200000)⟩, ⟨267, true, (42497/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨167, true, (102767/1000000)⟩, ⟨368, true, (103371/1000000)⟩, ⟨346, true, (399821/1000000)⟩, ⟨157, true, (58281/250000)⟩, ⟨567, true, (91873/500000)⟩, ⟨57, true, (235661/1000000)⟩, ⟨268, true, (34613/200000)⟩, ⟨267, true, (42497/250000)⟩, ⟨236, true, (177261/1000000)⟩, ⟨579, true, (179547/1000000)⟩, ⟨569, true, (2708/15625)⟩, ⟨678, true, (121933/1000000)⟩, ⟨123, true, (92181/250000)⟩, ⟨148, true, (447627/1000000)⟩, ⟨89, true, (52181/125000)⟩, ⟨39, true, (441493/1000000)⟩, ⟨178, true, (30301/250000)⟩, ⟨78, true, (33673/200000)⟩, ⟨479, true, (71791/500000)⟩, ⟨369, true, (98571/500000)⟩, ⟨257, true, (34347/250000)⟩, ⟨147, true, (613/3125)⟩, ⟨379, true, (31377/250000)⟩, ⟨139, true, (225433/1000000)⟩, ⟨138, true, (16083/125000)⟩, ⟨24, true, (178823/1000000)⟩, ⟨234, true, (92181/250000)⟩, ⟨137, true, (25433/125000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨589, false, (170084133211/250000000000)⟩, ⟨489, false, (341896062867/500000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨239, false, (47013/62500)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (340194588941/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 21, 22, 23, 25, 28, 29, 30, 31, 36, 37, 39, 41, 48, 51, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [33, 3, 27, 62, 64, 56, 13], ⟨478, true, (32661/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [32, 17, 0, 22, 27, 13, 76], ⟨237, true, (18551/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [32, 52, 20, 1, 27, 86, 85], ⟨27, true, (140209/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [33, 53, 21, 2, 69, 27, 26], ⟨137, true, (51047/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [34, 54, 22, 3, 6, 5, 23], ⟨367, true, (32321/200000)⟩⟩, ⟨.polynomial 52, [17, 40], ⟨239, true, (6947/25000)⟩⟩, ⟨.polynomial 54, [11, 23, 59], ⟨58, true, (248513/500000)⟩⟩, ⟨.polynomial 55, [86, 83, 17], ⟨59, true, (22457/62500)⟩⟩]
def state33 : List Endpoint := [⟨59, true, (22457/62500)⟩, ⟨58, true, (248513/500000)⟩, ⟨239, true, (6947/25000)⟩, ⟨367, true, (32321/200000)⟩, ⟨137, true, (51047/250000)⟩, ⟨27, true, (140209/1000000)⟩, ⟨237, true, (18551/100000)⟩, ⟨478, true, (32661/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 57, [6, 80, 73], ⟨234, true, (37151/100000)⟩⟩, ⟨.polynomial 77, [7, 29, 71], ⟨235, true, (207949/500000)⟩⟩, ⟨.polynomial 78, [80, 17, 10], ⟨127, true, (73151/200000)⟩⟩, ⟨.polynomial 0, [81, 17, 63], ⟨128, true, (71813/200000)⟩⟩, ⟨.polynomial 59, [74, 7, 16], ⟨356, true, (438351/1000000)⟩⟩, ⟨.polynomial 79, [75, 35, 22], ⟨359, true, (79611/200000)⟩⟩, ⟨.polynomial 60, [18, 67, 25], ⟨568, true, (398679/1000000)⟩⟩, ⟨.polynomial 61, [68, 24, 65], ⟨589, true, (365547/1000000)⟩⟩]
def state34 : List Endpoint := [⟨589, true, (365547/1000000)⟩, ⟨568, true, (398679/1000000)⟩, ⟨359, true, (79611/200000)⟩, ⟨356, true, (438351/1000000)⟩, ⟨128, true, (71813/200000)⟩, ⟨127, true, (73151/200000)⟩, ⟨235, true, (207949/500000)⟩, ⟨234, true, (37151/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 2, [103, 8, 99, 98, 61], ⟨25, true, (56133/250000)⟩⟩, ⟨.polynomial 83, [104, 88, 100, 8, 56], ⟨24, true, (11241/62500)⟩⟩, ⟨.polynomial 84, [99, 40, 33, 77, 64], ⟨389, true, (111761/1000000)⟩⟩, ⟨.polynomial 3, [31, 83, 94, 85, 60], ⟨138, true, (64823/500000)⟩⟩, ⟨.polynomial 81, [3, 6, 12, 10, 68], ⟨259, true, (54517/200000)⟩⟩, ⟨.polynomial 6, [33, 75, 90, 84, 57], ⟨139, true, (226217/1000000)⟩⟩, ⟨.polynomial 15, [81, 14, 72, 104, 3, 27, 64], ⟨379, true, (12607/100000)⟩⟩, ⟨.polynomial 63, [86, 99, 83, 15, 10, 100, 68], ⟨156, true, (37777/250000)⟩⟩]
def state35 : List Endpoint := [⟨156, true, (37777/250000)⟩, ⟨379, true, (12607/100000)⟩, ⟨139, true, (226217/1000000)⟩, ⟨259, true, (54517/200000)⟩, ⟨138, true, (64823/500000)⟩, ⟨389, true, (111761/1000000)⟩, ⟨24, true, (11241/62500)⟩, ⟨25, true, (56133/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 64, [106, 94, 11, 110, 103, 36, 60], ⟨36, true, (152589/1000000)⟩⟩, ⟨.polynomial 66, [104, 13, 10, 111, 18, 95, 61], ⟨68, true, (28311/200000)⟩⟩, ⟨.polynomial 22, [8, 88, 98, 108, 23, 93, 66], ⟨47, true, (112773/1000000)⟩⟩, ⟨.polynomial 24, [100, 89, 16, 94, 99, 90, 67], ⟨147, true, (196481/1000000)⟩⟩, ⟨.polynomial 85, [101, 14, 56, 18, 97, 95, 61], ⟨249, true, (342269/1000000)⟩⟩, ⟨.polynomial 28, [103, 25, 86, 41, 101, 92, 63], ⟨257, true, (4321/31250)⟩⟩, ⟨.polynomial 67, [84, 38, 99, 17, 9, 90, 66], ⟨369, true, (39821/200000)⟩⟩, ⟨.polynomial 68, [15, 4, 45, 88, 23, 30, 73], ⟨479, true, (72451/500000)⟩⟩]
def state36 : List Endpoint := [⟨479, true, (72451/500000)⟩, ⟨369, true, (39821/200000)⟩, ⟨257, true, (4321/31250)⟩, ⟨249, true, (342269/1000000)⟩, ⟨147, true, (196481/1000000)⟩, ⟨47, true, (112773/1000000)⟩, ⟨68, true, (28311/200000)⟩, ⟨36, true, (152589/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 69, [119, 42, 26, 111, 115, 19, 77], ⟨256, true, (99353/500000)⟩⟩, ⟨.polynomial 70, [87, 39, 102, 18, 12, 85, 69], ⟨689, true, (37041/200000)⟩⟩, ⟨.polynomial 32, [116, 84, 26, 93, 49, 87, 66], ⟨78, true, (42327/250000)⟩⟩, ⟨.polynomial 33, [26, 51, 108, 94, 47, 34, 69], ⟨278, true, (41449/250000)⟩⟩, ⟨.polynomial 71, [109, 86, 64, 0, 105, 35, 73], ⟨178, true, (30391/250000)⟩⟩, ⟨.polynomial 36, [12, 113, 6], ⟨39, true, (222347/500000)⟩⟩, ⟨.polynomial 39, [12, 114, 4], ⟨89, true, (5247/12500)⟩⟩, ⟨.polynomial 40, [37, 9, 101], ⟨235, true, (208391/500000)⟩⟩]
def state37 : List Endpoint := [⟨235, true, (208391/500000)⟩, ⟨89, true, (5247/12500)⟩, ⟨39, true, (222347/500000)⟩, ⟨178, true, (30391/250000)⟩, ⟨278, true, (41449/250000)⟩, ⟨78, true, (42327/250000)⟩, ⟨689, true, (37041/200000)⟩, ⟨256, true, (99353/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨235, true, (208391/500000)⟩, ⟨89, true, (5247/12500)⟩, ⟨39, true, (222347/500000)⟩, ⟨178, true, (30391/250000)⟩, ⟨278, true, (41449/250000)⟩, ⟨78, true, (42327/250000)⟩, ⟨256, true, (99353/500000)⟩, ⟨479, true, (72451/500000)⟩, ⟨369, true, (39821/200000)⟩, ⟨257, true, (4321/31250)⟩, ⟨249, true, (342269/1000000)⟩, ⟨147, true, (196481/1000000)⟩, ⟨47, true, (112773/1000000)⟩, ⟨36, true, (152589/1000000)⟩, ⟨156, true, (37777/250000)⟩, ⟨379, true, (12607/100000)⟩, ⟨139, true, (226217/1000000)⟩, ⟨138, true, (64823/500000)⟩, ⟨389, true, (111761/1000000)⟩, ⟨24, true, (11241/62500)⟩, ⟨25, true, (56133/250000)⟩, ⟨589, true, (365547/1000000)⟩, ⟨356, true, (438351/1000000)⟩, ⟨128, true, (71813/200000)⟩, ⟨127, true, (73151/200000)⟩, ⟨234, true, (37151/100000)⟩, ⟨59, true, (22457/62500)⟩, ⟨137, true, (51047/250000)⟩, ⟨27, true, (140209/1000000)⟩, ⟨237, true, (18551/100000)⟩, ⟨478, true, (32661/250000)⟩, ⟨157, true, (58281/250000)⟩, ⟨579, true, (179547/1000000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨589, false, (170084133211/250000000000)⟩, ⟨489, false, (341896062867/500000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨239, false, (47013/62500)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 27, 28, 29, 31, 32, 36, 37, 38, 39, 43, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 43, [6, 75, 14], ⟨125, true, (221407/500000)⟩⟩, ⟨.polynomial 44, [10, 5, 59], ⟨258, true, (99267/250000)⟩⟩, ⟨.polynomial 46, [69, 17, 34], ⟨359, true, (398617/1000000)⟩⟩, ⟨.polynomial 47, [14, 33, 6], ⟨148, true, (448689/1000000)⟩⟩, ⟨.polynomial 82, [35, 62, 7], ⟨158, true, (55961/125000)⟩⟩, ⟨.polynomial 74, [30], ⟨123, true, (37151/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [60, 79, 86, 95, 11, 10, 61], ⟨678, true, (122507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [59, 72, 89, 20, 91, 79, 70], ⟨456, true, (65903/500000)⟩⟩]
def state38 : List Endpoint := [⟨456, true, (65903/500000)⟩, ⟨678, true, (122507/1000000)⟩, ⟨123, true, (37151/100000)⟩, ⟨158, true, (55961/125000)⟩, ⟨148, true, (448689/1000000)⟩, ⟨359, true, (398617/1000000)⟩, ⟨258, true, (99267/250000)⟩, ⟨125, true, (221407/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [60, 73, 90, 21, 34, 5, 67], ⟨569, true, (173881/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [58, 39, 14, 21, 35, 69, 30], ⟨579, true, (90149/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [58, 24, 92, 93, 101, 10, 4], ⟨236, true, (89087/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [59, 25, 93, 94, 39, 20, 35], ⟨267, true, (170887/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [60, 26, 94, 95, 100, 10, 35], ⟨268, true, (173627/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [59, 83, 89, 42, 33, 99, 97], ⟨57, true, (58921/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [60, 84, 90, 43, 20, 36, 6], ⟨567, true, (92309/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [58, 45, 19, 91, 14, 78, 10], ⟨157, true, (46853/200000)⟩⟩]
def state39 : List Endpoint := [⟨157, true, (46853/200000)⟩, ⟨567, true, (92309/500000)⟩, ⟨57, true, (58921/250000)⟩, ⟨268, true, (173627/1000000)⟩, ⟨267, true, (170887/1000000)⟩, ⟨236, true, (89087/500000)⟩, ⟨579, true, (90149/500000)⟩, ⟨569, true, (173881/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [56, 72, 89, 91, 95, 33, 34], ⟨368, true, (6491/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 1, 44, 84, 86, 78, 13], ⟨478, true, (130757/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [55, 8, 33, 85, 83, 32, 74], ⟨167, true, (51453/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [55, 22, 1, 30, 44, 13, 98], ⟨237, true, (9331/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [55, 75, 27, 2, 39, 108, 107], ⟨27, true, (7019/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [56, 76, 28, 3, 92, 38, 37], ⟨137, true, (41003/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 77, 12, 80, 44, 5, 30], ⟨367, true, (813/5000)⟩⟩, ⟨.polynomial 52, [17, 63], ⟨239, true, (13999/50000)⟩⟩]
def state40 : List Endpoint := [⟨239, true, (13999/50000)⟩, ⟨367, true, (813/5000)⟩, ⟨137, true, (41003/200000)⟩, ⟨27, true, (7019/50000)⟩, ⟨237, true, (9331/50000)⟩, ⟨167, true, (51453/500000)⟩, ⟨478, true, (130757/1000000)⟩, ⟨368, true, (6491/62500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨239, true, (13999/50000)⟩, ⟨367, true, (813/5000)⟩, ⟨137, true, (41003/200000)⟩, ⟨27, true, (7019/50000)⟩, ⟨237, true, (9331/50000)⟩, ⟨167, true, (51453/500000)⟩, ⟨478, true, (130757/1000000)⟩, ⟨157, true, (46853/200000)⟩, ⟨567, true, (92309/500000)⟩, ⟨57, true, (58921/250000)⟩, ⟨268, true, (173627/1000000)⟩, ⟨267, true, (170887/1000000)⟩, ⟨236, true, (89087/500000)⟩, ⟨579, true, (90149/500000)⟩, ⟨569, true, (173881/1000000)⟩, ⟨678, true, (122507/1000000)⟩, ⟨123, true, (37151/100000)⟩, ⟨89, true, (5247/12500)⟩, ⟨39, true, (222347/500000)⟩, ⟨178, true, (30391/250000)⟩, ⟨278, true, (41449/250000)⟩, ⟨78, true, (42327/250000)⟩, ⟨257, true, (4321/31250)⟩, ⟨249, true, (342269/1000000)⟩, ⟨379, true, (12607/100000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨589, false, (170084133211/250000000000)⟩, ⟨489, false, (341896062867/500000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨239, false, (47013/62500)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 25, 26, 27, 28, 29, 33, 34, 39, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 54, [9, 21, 50], ⟨58, true, (62249/125000)⟩⟩, ⟨.polynomial 55, [76, 73, 15], ⟨59, true, (359881/1000000)⟩⟩, ⟨.polynomial 57, [6, 70, 64], ⟨234, true, (18631/50000)⟩⟩, ⟨.polynomial 77, [7, 25, 62], ⟨235, true, (104473/250000)⟩⟩, ⟨.polynomial 86, [72, 24, 10], ⟨248, true, (389553/1000000)⟩⟩, ⟨.polynomial 78, [72, 16, 10], ⟨127, true, (366793/1000000)⟩⟩, ⟨.polynomial 0, [73, 16, 55], ⟨128, true, (359627/1000000)⟩⟩, ⟨.polynomial 59, [66, 8, 15], ⟨356, true, (220109/500000)⟩⟩]
def state41 : List Endpoint := [⟨356, true, (220109/500000)⟩, ⟨128, true, (359627/1000000)⟩, ⟨127, true, (366793/1000000)⟩, ⟨248, true, (389553/1000000)⟩, ⟨235, true, (104473/250000)⟩, ⟨234, true, (18631/50000)⟩, ⟨59, true, (359881/1000000)⟩, ⟨58, true, (62249/125000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 79, [67, 32, 21], ⟨359, true, (49921/125000)⟩⟩, ⟨.polynomial 60, [17, 59, 24], ⟨568, true, (3201/8000)⟩⟩, ⟨.polynomial 61, [60, 23, 57], ⟨589, true, (183149/500000)⟩⟩, ⟨.polynomial 2, [94, 9, 90, 89, 53], ⟨25, true, (56149/250000)⟩⟩, ⟨.polynomial 83, [95, 35, 91, 9, 48], ⟨24, true, (45131/250000)⟩⟩, ⟨.polynomial 84, [90, 37, 31, 69, 56], ⟨389, true, (112503/1000000)⟩⟩, ⟨.polynomial 3, [30, 75, 85, 77, 52], ⟨138, true, (3251/25000)⟩⟩, ⟨.polynomial 81, [3, 6, 13, 11, 60], ⟨259, true, (6851/25000)⟩⟩]
def state42 : List Endpoint := [⟨259, true, (6851/25000)⟩, ⟨138, true, (3251/25000)⟩, ⟨389, true, (112503/1000000)⟩, ⟨24, true, (45131/250000)⟩, ⟨25, true, (56149/250000)⟩, ⟨589, true, (183149/500000)⟩, ⟨568, true, (3201/8000)⟩, ⟨359, true, (49921/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 6, [32, 67, 82, 76, 49], ⟨139, true, (226531/1000000)⟩⟩, ⟨.polynomial 15, [73, 15, 64, 95, 3, 26, 56], ⟨379, true, (126333/1000000)⟩⟩, ⟨.polynomial 63, [78, 90, 75, 16, 10, 91, 60], ⟨156, true, (75691/500000)⟩⟩, ⟨.polynomial 87, [78, 14, 75, 89, 77, 87, 57], ⟨578, true, (2327/25000)⟩⟩, ⟨.polynomial 64, [98, 87, 12, 102, 95, 36, 53], ⟨36, true, (76557/500000)⟩⟩, ⟨.polynomial 66, [96, 14, 11, 103, 20, 88, 54], ⟨68, true, (141891/1000000)⟩⟩, ⟨.polynomial 22, [9, 81, 90, 100, 25, 86, 59], ⟨47, true, (28221/250000)⟩⟩, ⟨.polynomial 24, [92, 82, 17, 87, 91, 83, 60], ⟨147, true, (49163/250000)⟩⟩]
def state43 : List Endpoint := [⟨147, true, (49163/250000)⟩, ⟨47, true, (28221/250000)⟩, ⟨68, true, (141891/1000000)⟩, ⟨36, true, (76557/500000)⟩, ⟨578, true, (2327/25000)⟩, ⟨156, true, (75691/500000)⟩, ⟨379, true, (126333/1000000)⟩, ⟨139, true, (226531/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 85, [93, 15, 49, 20, 90, 88, 54], ⟨249, true, (343343/1000000)⟩⟩, ⟨.polynomial 28, [95, 27, 79, 41, 93, 85, 56], ⟨257, true, (27747/200000)⟩⟩, ⟨.polynomial 67, [77, 38, 92, 18, 10, 83, 59], ⟨369, true, (50001/250000)⟩⟩, ⟨.polynomial 68, [16, 4, 44, 81, 25, 33, 66], ⟨479, true, (145421/1000000)⟩⟩, ⟨.polynomial 69, [111, 42, 28, 103, 107, 20, 70], ⟨256, true, (49909/250000)⟩⟩, ⟨.polynomial 70, [80, 39, 95, 19, 13, 78, 62], ⟨689, true, (92961/500000)⟩⟩, ⟨.polynomial 32, [108, 77, 28, 86, 48, 10, 59], ⟨78, true, (16983/100000)⟩⟩, ⟨.polynomial 33, [28, 50, 100, 87, 47, 37, 62], ⟨278, true, (20821/125000)⟩⟩]
def state44 : List Endpoint := [⟨278, true, (20821/125000)⟩, ⟨78, true, (16983/100000)⟩, ⟨689, true, (92961/500000)⟩, ⟨256, true, (49909/250000)⟩, ⟨479, true, (145421/1000000)⟩, ⟨369, true, (50001/250000)⟩, ⟨257, true, (27747/200000)⟩, ⟨249, true, (343343/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 71, [101, 79, 57, 0, 98, 38, 66], ⟨178, true, (121693/1000000)⟩⟩, ⟨.polynomial 36, [12, 105, 6], ⟨39, true, (223059/500000)⟩⟩, ⟨.polynomial 39, [12, 106, 4], ⟨89, true, (420813/1000000)⟩⟩, ⟨.polynomial 40, [39, 9, 94], ⟨235, true, (83671/200000)⟩⟩, ⟨.polynomial 43, [7, 103, 17], ⟨125, true, (222009/500000)⟩⟩, ⟨.polynomial 44, [11, 5, 17], ⟨258, true, (398383/1000000)⟩⟩, ⟨.polynomial 46, [97, 20, 51], ⟨359, true, (399631/1000000)⟩⟩, ⟨.polynomial 47, [15, 45, 6], ⟨148, true, (224551/500000)⟩⟩]
def state45 : List Endpoint := [⟨148, true, (224551/500000)⟩, ⟨359, true, (399631/1000000)⟩, ⟨258, true, (398383/1000000)⟩, ⟨125, true, (222009/500000)⟩, ⟨235, true, (83671/200000)⟩, ⟨89, true, (420813/1000000)⟩, ⟨39, true, (223059/500000)⟩, ⟨178, true, (121693/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 82, [47, 20, 7], ⟨158, true, (224519/500000)⟩⟩, ⟨.polynomial 49, [21, 54, 88], ⟨589, true, (183189/500000)⟩⟩, ⟨.polynomial 74, [39], ⟨123, true, (18631/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [89, 108, 115, 124, 12, 11, 90], ⟨678, true, (122763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [88, 101, 118, 23, 120, 108, 99], ⟨456, true, (131807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [89, 102, 119, 24, 43, 6, 96], ⟨569, true, (21763/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [87, 52, 15, 23, 44, 98, 4], ⟨579, true, (90301/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [87, 28, 121, 122, 130, 11, 4], ⟨236, true, (89277/500000)⟩⟩]
def state46 : List Endpoint := [⟨236, true, (89277/500000)⟩, ⟨579, true, (90301/500000)⟩, ⟨569, true, (21763/125000)⟩, ⟨456, true, (131807/1000000)⟩, ⟨678, true, (122763/1000000)⟩, ⟨123, true, (18631/50000)⟩, ⟨589, true, (183189/500000)⟩, ⟨158, true, (224519/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨236, true, (89277/500000)⟩, ⟨579, true, (90301/500000)⟩, ⟨569, true, (21763/125000)⟩, ⟨456, true, (131807/1000000)⟩, ⟨678, true, (122763/1000000)⟩, ⟨123, true, (18631/50000)⟩, ⟨158, true, (224519/500000)⟩, ⟨148, true, (224551/500000)⟩, ⟨258, true, (398383/1000000)⟩, ⟨125, true, (222009/500000)⟩, ⟨89, true, (420813/1000000)⟩, ⟨39, true, (223059/500000)⟩, ⟨178, true, (121693/1000000)⟩, ⟨278, true, (20821/125000)⟩, ⟨78, true, (16983/100000)⟩, ⟨256, true, (49909/250000)⟩, ⟨479, true, (145421/1000000)⟩, ⟨369, true, (50001/250000)⟩, ⟨257, true, (27747/200000)⟩, ⟨249, true, (343343/1000000)⟩, ⟨147, true, (49163/250000)⟩, ⟨578, true, (2327/25000)⟩, ⟨156, true, (75691/500000)⟩, ⟨379, true, (126333/1000000)⟩, ⟨139, true, (226531/1000000)⟩, ⟨138, true, (3251/25000)⟩, ⟨389, true, (112503/1000000)⟩, ⟨24, true, (45131/250000)⟩, ⟨25, true, (56149/250000)⟩, ⟨356, true, (220109/500000)⟩, ⟨128, true, (359627/1000000)⟩, ⟨127, true, (366793/1000000)⟩, ⟨234, true, (18631/50000)⟩, ⟨137, true, (41003/200000)⟩, ⟨27, true, (7019/50000)⟩, ⟨237, true, (9331/50000)⟩, ⟨478, true, (130757/1000000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨589, false, (170084133211/250000000000)⟩, ⟨489, false, (341896062867/500000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨239, false, (47013/62500)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 33, 34, 35, 36, 40, 41, 42, 45, 50, 51, 52, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [52, 22, 85, 86, 34, 18, 31], ⟨267, true, (34273/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [53, 23, 86, 87, 92, 9, 31], ⟨268, true, (43473/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [52, 75, 81, 37, 30, 91, 89], ⟨57, true, (235693/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [53, 76, 82, 38, 18, 32, 6], ⟨567, true, (92507/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [51, 40, 17, 83, 13, 70, 10], ⟨157, true, (939/4000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [49, 65, 81, 83, 87, 30, 31], ⟨368, true, (52039/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [48, 1, 39, 76, 78, 70, 13], ⟨478, true, (327/2500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [48, 8, 30, 77, 75, 29, 67], ⟨167, true, (102973/1000000)⟩⟩]
def state47 : List Endpoint := [⟨167, true, (102973/1000000)⟩, ⟨478, true, (327/2500)⟩, ⟨368, true, (52039/500000)⟩, ⟨157, true, (939/4000)⟩, ⟨567, true, (92507/500000)⟩, ⟨57, true, (235693/1000000)⟩, ⟨268, true, (43473/250000)⟩, ⟨267, true, (34273/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [48, 20, 1, 28, 40, 13, 90], ⟨237, true, (187057/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [48, 68, 25, 2, 36, 100, 99], ⟨27, true, (140483/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [49, 69, 26, 3, 84, 35, 34], ⟨137, true, (102673/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [49, 70, 12, 32, 40, 5, 28], ⟨367, true, (163151/1000000)⟩⟩, ⟨.polynomial 52, [17, 56], ⟨239, true, (280817/1000000)⟩⟩, ⟨.polynomial 54, [10, 27, 34], ⟨58, true, (498603/1000000)⟩⟩, ⟨.polynomial 55, [100, 97, 16], ⟨59, true, (45013/125000)⟩⟩, ⟨.polynomial 57, [6, 94, 88], ⟨234, true, (373057/1000000)⟩⟩]
def state48 : List Endpoint := [⟨234, true, (373057/1000000)⟩, ⟨59, true, (45013/125000)⟩, ⟨58, true, (498603/1000000)⟩, ⟨239, true, (280817/1000000)⟩, ⟨367, true, (163151/1000000)⟩, ⟨137, true, (102673/500000)⟩, ⟨27, true, (140483/1000000)⟩, ⟨237, true, (187057/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 77, [7, 34, 86], ⟨235, true, (52349/125000)⟩⟩, ⟨.polynomial 86, [96, 30, 10], ⟨248, true, (12199/31250)⟩⟩, ⟨.polynomial 78, [96, 17, 10], ⟨127, true, (183669/500000)⟩⟩, ⟨.polynomial 0, [97, 17, 80], ⟨128, true, (89973/250000)⟩⟩, ⟨.polynomial 59, [90, 8, 16], ⟨356, true, (88233/200000)⟩⟩, ⟨.polynomial 79, [91, 44, 22], ⟨359, true, (79987/200000)⟩⟩, ⟨.polynomial 60, [18, 43, 26], ⟨568, true, (400857/1000000)⟩⟩, ⟨.polynomial 61, [44, 24, 82], ⟨589, true, (183341/500000)⟩⟩]
def state49 : List Endpoint := [⟨589, true, (183341/500000)⟩, ⟨568, true, (400857/1000000)⟩, ⟨359, true, (79987/200000)⟩, ⟨356, true, (88233/200000)⟩, ⟨128, true, (89973/250000)⟩, ⟨127, true, (183669/500000)⟩, ⟨248, true, (12199/31250)⟩, ⟨235, true, (52349/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨589, true, (183341/500000)⟩, ⟨568, true, (400857/1000000)⟩, ⟨359, true, (79987/200000)⟩, ⟨356, true, (88233/200000)⟩, ⟨128, true, (89973/250000)⟩, ⟨127, true, (183669/500000)⟩, ⟨248, true, (12199/31250)⟩, ⟨235, true, (52349/125000)⟩, ⟨234, true, (373057/1000000)⟩, ⟨59, true, (45013/125000)⟩, ⟨58, true, (498603/1000000)⟩, ⟨239, true, (280817/1000000)⟩, ⟨137, true, (102673/500000)⟩, ⟨27, true, (140483/1000000)⟩, ⟨237, true, (187057/1000000)⟩, ⟨478, true, (327/2500)⟩, ⟨157, true, (939/4000)⟩, ⟨57, true, (235693/1000000)⟩, ⟨268, true, (43473/250000)⟩, ⟨236, true, (89277/500000)⟩, ⟨579, true, (90301/500000)⟩, ⟨569, true, (21763/125000)⟩, ⟨123, true, (18631/50000)⟩, ⟨89, true, (420813/1000000)⟩, ⟨39, true, (223059/500000)⟩, ⟨178, true, (121693/1000000)⟩, ⟨249, true, (343343/1000000)⟩, ⟨379, true, (126333/1000000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨589, false, (170084133211/250000000000)⟩, ⟨489, false, (341896062867/500000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨239, false, (47013/62500)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 21, 22, 24, 25, 26, 29, 34, 35, 36, 43, 47, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 2, [85, 9, 81, 80, 45], ⟨25, true, (112311/500000)⟩⟩, ⟨.polynomial 83, [86, 27, 82, 9, 40], ⟨24, true, (180819/1000000)⟩⟩, ⟨.polynomial 84, [81, 29, 26, 60, 48], ⟨389, true, (28209/250000)⟩⟩, ⟨.polynomial 3, [25, 66, 76, 68, 44], ⟨138, true, (130197/1000000)⟩⟩, ⟨.polynomial 81, [3, 6, 13, 11, 52], ⟨259, true, (274673/1000000)⟩⟩, ⟨.polynomial 6, [27, 58, 73, 67, 41], ⟨139, true, (7083/31250)⟩⟩, ⟨.polynomial 15, [64, 15, 56, 86, 3, 23, 48], ⟨379, true, (7903/62500)⟩⟩, ⟨.polynomial 63, [69, 81, 66, 16, 10, 82, 52], ⟨156, true, (75757/500000)⟩⟩]
def state50 : List Endpoint := [⟨156, true, (75757/500000)⟩, ⟨379, true, (7903/62500)⟩, ⟨139, true, (7083/31250)⟩, ⟨259, true, (274673/1000000)⟩, ⟨138, true, (130197/1000000)⟩, ⟨389, true, (28209/250000)⟩, ⟨24, true, (180819/1000000)⟩, ⟨25, true, (112311/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 87, [69, 14, 66, 80, 68, 78, 49], ⟨578, true, (18639/200000)⟩⟩, ⟨.polynomial 64, [89, 78, 12, 93, 86, 31, 45], ⟨36, true, (76673/500000)⟩⟩, ⟨.polynomial 66, [87, 14, 11, 94, 20, 79, 46], ⟨68, true, (17759/125000)⟩⟩, ⟨.polynomial 22, [9, 72, 81, 91, 24, 77, 51], ⟨47, true, (112937/1000000)⟩⟩, ⟨.polynomial 24, [83, 73, 17, 78, 82, 74, 52], ⟨147, true, (98371/500000)⟩⟩, ⟨.polynomial 85, [84, 15, 41, 20, 81, 79, 46], ⟨249, true, (343811/1000000)⟩⟩, ⟨.polynomial 28, [86, 26, 70, 36, 84, 76, 48], ⟨257, true, (138919/1000000)⟩⟩, ⟨.polynomial 67, [68, 34, 83, 18, 10, 74, 51], ⟨369, true, (200439/1000000)⟩⟩]
def state51 : List Endpoint := [⟨369, true, (200439/1000000)⟩, ⟨257, true, (138919/1000000)⟩, ⟨249, true, (343811/1000000)⟩, ⟨147, true, (98371/500000)⟩, ⟨47, true, (112937/1000000)⟩, ⟨68, true, (17759/125000)⟩, ⟨36, true, (76673/500000)⟩, ⟨578, true, (18639/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 68, [16, 4, 39, 72, 25, 31, 58], ⟨479, true, (18207/125000)⟩⟩, ⟨.polynomial 69, [102, 38, 28, 94, 98, 20, 62], ⟨256, true, (8003/40000)⟩⟩, ⟨.polynomial 70, [71, 36, 86, 19, 13, 70, 54], ⟨689, true, (186271/1000000)⟩⟩, ⟨.polynomial 32, [99, 69, 28, 77, 43, 10, 51], ⟨78, true, (170107/1000000)⟩⟩, ⟨.polynomial 33, [28, 45, 91, 78, 42, 35, 54], ⟨278, true, (41717/250000)⟩⟩, ⟨.polynomial 71, [92, 71, 49, 0, 89, 36, 58], ⟨178, true, (7609/62500)⟩⟩, ⟨.polynomial 36, [12, 96, 6], ⟨39, true, (89357/200000)⟩⟩, ⟨.polynomial 39, [12, 97, 4], ⟨89, true, (421343/1000000)⟩⟩]
def state52 : List Endpoint := [⟨89, true, (421343/1000000)⟩, ⟨39, true, (89357/200000)⟩, ⟨178, true, (7609/62500)⟩, ⟨278, true, (41717/250000)⟩, ⟨78, true, (170107/1000000)⟩, ⟨689, true, (186271/1000000)⟩, ⟨256, true, (8003/40000)⟩, ⟨479, true, (18207/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 40, [38, 9, 85], ⟨235, true, (13093/31250)⟩⟩, ⟨.polynomial 43, [7, 94, 17], ⟨125, true, (444589/1000000)⟩⟩, ⟨.polynomial 46, [87, 19, 46], ⟨359, true, (8001/20000)⟩⟩, ⟨.polynomial 47, [14, 42, 5], ⟨148, true, (224643/500000)⟩⟩, ⟨.polynomial 82, [44, 19, 6], ⟨158, true, (449689/1000000)⟩⟩, ⟨.polynomial 49, [20, 49, 79], ⟨589, true, (366797/1000000)⟩⟩, ⟨.polynomial 74, [38], ⟨123, true, (373057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [78, 90, 107, 21, 109, 97, 88], ⟨456, true, (4119/31250)⟩⟩]
def state53 : List Endpoint := [⟨456, true, (4119/31250)⟩, ⟨123, true, (373057/1000000)⟩, ⟨589, true, (366797/1000000)⟩, ⟨158, true, (449689/1000000)⟩, ⟨148, true, (224643/500000)⟩, ⟨359, true, (8001/20000)⟩, ⟨125, true, (444589/1000000)⟩, ⟨235, true, (13093/31250)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [79, 91, 108, 22, 41, 5, 85], ⟨569, true, (34839/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [77, 48, 13, 21, 42, 87, 3], ⟨579, true, (180739/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [77, 26, 110, 111, 119, 9, 3], ⟨236, true, (11169/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [78, 27, 111, 112, 48, 20, 40], ⟨267, true, (171581/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [77, 100, 106, 50, 35, 116, 114], ⟨57, true, (235697/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [78, 101, 107, 51, 19, 40, 5], ⟨567, true, (185211/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [76, 53, 17, 108, 12, 95, 9], ⟨157, true, (7343/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [74, 90, 106, 108, 112, 35, 36], ⟨368, true, (52087/500000)⟩⟩]
def state54 : List Endpoint := [⟨368, true, (52087/500000)⟩, ⟨157, true, (7343/31250)⟩, ⟨567, true, (185211/1000000)⟩, ⟨57, true, (235697/1000000)⟩, ⟨267, true, (171581/1000000)⟩, ⟨236, true, (11169/62500)⟩, ⟨579, true, (180739/1000000)⟩, ⟨569, true, (34839/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨368, true, (52087/500000)⟩, ⟨157, true, (7343/31250)⟩, ⟨567, true, (185211/1000000)⟩, ⟨57, true, (235697/1000000)⟩, ⟨267, true, (171581/1000000)⟩, ⟨236, true, (11169/62500)⟩, ⟨579, true, (180739/1000000)⟩, ⟨569, true, (34839/200000)⟩, ⟨456, true, (4119/31250)⟩, ⟨123, true, (373057/1000000)⟩, ⟨148, true, (224643/500000)⟩, ⟨89, true, (421343/1000000)⟩, ⟨39, true, (89357/200000)⟩, ⟨178, true, (7609/62500)⟩, ⟨278, true, (41717/250000)⟩, ⟨479, true, (18207/125000)⟩, ⟨369, true, (200439/1000000)⟩, ⟨257, true, (138919/1000000)⟩, ⟨249, true, (343811/1000000)⟩, ⟨147, true, (98371/500000)⟩, ⟨578, true, (18639/200000)⟩, ⟨156, true, (75757/500000)⟩, ⟨379, true, (7903/62500)⟩, ⟨139, true, (7083/31250)⟩, ⟨138, true, (130197/1000000)⟩, ⟨24, true, (180819/1000000)⟩, ⟨356, true, (88233/200000)⟩, ⟨234, true, (373057/1000000)⟩, ⟨137, true, (102673/500000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨589, false, (170084133211/250000000000)⟩, ⟨489, false, (341896062867/500000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨239, false, (47013/62500)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 18, 19, 23, 24, 25, 26, 27, 31, 32, 33, 34, 36, 38, 43, 48, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [34, 1, 28, 61, 63, 55, 10], ⟨478, true, (6541/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [34, 7, 23, 62, 60, 22, 53], ⟨167, true, (20601/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [34, 15, 1, 21, 29, 11, 75], ⟨237, true, (187231/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [34, 54, 18, 2, 28, 85, 84], ⟨27, true, (8783/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [35, 55, 19, 3, 69, 28, 27], ⟨137, true, (102739/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [35, 56, 11, 25, 31, 5, 21], ⟨367, true, (81713/500000)⟩⟩, ⟨.polynomial 52, [15, 42], ⟨239, true, (140573/500000)⟩⟩, ⟨.polynomial 55, [84, 81, 14], ⟨59, true, (72039/200000)⟩⟩]
def state55 : List Endpoint := [⟨59, true, (72039/200000)⟩, ⟨239, true, (140573/500000)⟩, ⟨367, true, (81713/500000)⟩, ⟨137, true, (102739/500000)⟩, ⟨27, true, (8783/62500)⟩, ⟨237, true, (187231/1000000)⟩, ⟨167, true, (20601/200000)⟩, ⟨478, true, (6541/50000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 57, [5, 78, 72], ⟨234, true, (373231/1000000)⟩⟩, ⟨.polynomial 77, [6, 26, 70], ⟨235, true, (8383/20000)⟩⟩, ⟨.polynomial 86, [80, 24, 9], ⟨248, true, (12209/31250)⟩⟩, ⟨.polynomial 78, [80, 15, 9], ⟨127, true, (183793/500000)⟩⟩, ⟨.polynomial 59, [73, 6, 14], ⟨356, true, (441637/1000000)⟩⟩, ⟨.polynomial 79, [74, 35, 19], ⟨359, true, (400187/1000000)⟩⟩, ⟨.polynomial 61, [34, 20, 65], ⟨589, true, (183467/500000)⟩⟩, ⟨.polynomial 2, [100, 7, 96, 95, 61], ⟨25, true, (28079/125000)⟩⟩]
def state56 : List Endpoint := [⟨25, true, (28079/125000)⟩, ⟨589, true, (183467/500000)⟩, ⟨359, true, (400187/1000000)⟩, ⟨356, true, (441637/1000000)⟩, ⟨127, true, (183793/500000)⟩, ⟨248, true, (12209/31250)⟩, ⟨235, true, (8383/20000)⟩, ⟨234, true, (373231/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 83, [101, 34, 97, 7, 56], ⟨24, true, (180941/1000000)⟩⟩, ⟨.polynomial 84, [96, 39, 29, 75, 64], ⟨389, true, (11299/100000)⟩⟩, ⟨.polynomial 3, [27, 81, 91, 83, 60], ⟨138, true, (130259/1000000)⟩⟩, ⟨.polynomial 81, [3, 5, 11, 9, 68], ⟨259, true, (274933/1000000)⟩⟩, ⟨.polynomial 6, [29, 73, 88, 82, 57], ⟨139, true, (45341/200000)⟩⟩, ⟨.polynomial 15, [79, 13, 72, 101, 3, 24, 64], ⟨379, true, (126499/1000000)⟩⟩, ⟨.polynomial 63, [84, 96, 81, 14, 9, 97, 68], ⟨156, true, (151577/1000000)⟩⟩, ⟨.polynomial 87, [84, 12, 81, 95, 83, 93, 65], ⟨578, true, (2331/25000)⟩⟩]
def state57 : List Endpoint := [⟨578, true, (2331/25000)⟩, ⟨156, true, (151577/1000000)⟩, ⟨379, true, (126499/1000000)⟩, ⟨139, true, (45341/200000)⟩, ⟨259, true, (274933/1000000)⟩, ⟨138, true, (130259/1000000)⟩, ⟨389, true, (11299/100000)⟩, ⟨24, true, (180941/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 64, [104, 93, 11, 108, 101, 33, 61], ⟨36, true, (19181/125000)⟩⟩, ⟨.polynomial 22, [8, 86, 95, 105, 21, 91, 66], ⟨47, true, (353/3125)⟩⟩, ⟨.polynomial 24, [97, 87, 14, 92, 96, 88, 67], ⟨147, true, (196783/1000000)⟩⟩, ⟨.polynomial 85, [98, 13, 56, 17, 95, 93, 61], ⟨249, true, (172007/500000)⟩⟩, ⟨.polynomial 28, [100, 23, 84, 37, 98, 90, 63], ⟨257, true, (8687/62500)⟩⟩, ⟨.polynomial 67, [82, 34, 97, 16, 9, 88, 66], ⟨369, true, (40129/200000)⟩⟩, ⟨.polynomial 68, [15, 4, 41, 86, 22, 29, 73], ⟨479, true, (9111/62500)⟩⟩, ⟨.polynomial 69, [116, 38, 24, 108, 112, 18, 77], ⟨256, true, (100141/500000)⟩⟩]
def state58 : List Endpoint := [⟨256, true, (100141/500000)⟩, ⟨479, true, (9111/62500)⟩, ⟨369, true, (40129/200000)⟩, ⟨257, true, (8687/62500)⟩, ⟨249, true, (172007/500000)⟩, ⟨147, true, (196783/1000000)⟩, ⟨47, true, (353/3125)⟩, ⟨36, true, (19181/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 32, [112, 83, 24, 90, 44, 8, 65], ⟨78, true, (170229/1000000)⟩⟩, ⟨.polynomial 33, [24, 46, 104, 91, 42, 32, 68], ⟨278, true, (41747/250000)⟩⟩, ⟨.polynomial 71, [105, 85, 63, 0, 102, 33, 72], ⟨178, true, (24353/200000)⟩⟩, ⟨.polynomial 36, [10, 109, 5], ⟨39, true, (447093/1000000)⟩⟩, ⟨.polynomial 40, [33, 7, 97], ⟨235, true, (419223/1000000)⟩⟩, ⟨.polynomial 43, [5, 106, 14], ⟨125, true, (444859/1000000)⟩⟩, ⟨.polynomial 46, [99, 16, 44], ⟨359, true, (200119/500000)⟩⟩, ⟨.polynomial 47, [12, 38, 4], ⟨148, true, (56171/125000)⟩⟩]
def state59 : List Endpoint := [⟨148, true, (56171/125000)⟩, ⟨359, true, (200119/500000)⟩, ⟨125, true, (444859/1000000)⟩, ⟨235, true, (419223/1000000)⟩, ⟨39, true, (447093/1000000)⟩, ⟨178, true, (24353/200000)⟩, ⟨278, true, (41747/250000)⟩, ⟨78, true, (170229/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨148, true, (56171/125000)⟩, ⟨359, true, (200119/500000)⟩, ⟨125, true, (444859/1000000)⟩, ⟨235, true, (419223/1000000)⟩, ⟨39, true, (447093/1000000)⟩, ⟨178, true, (24353/200000)⟩, ⟨278, true, (41747/250000)⟩, ⟨78, true, (170229/1000000)⟩, ⟨256, true, (100141/500000)⟩, ⟨479, true, (9111/62500)⟩, ⟨369, true, (40129/200000)⟩, ⟨257, true, (8687/62500)⟩, ⟨249, true, (172007/500000)⟩, ⟨147, true, (196783/1000000)⟩, ⟨47, true, (353/3125)⟩, ⟨36, true, (19181/125000)⟩, ⟨578, true, (2331/25000)⟩, ⟨156, true, (151577/1000000)⟩, ⟨379, true, (126499/1000000)⟩, ⟨139, true, (45341/200000)⟩, ⟨138, true, (130259/1000000)⟩, ⟨389, true, (11299/100000)⟩, ⟨24, true, (180941/1000000)⟩, ⟨25, true, (28079/125000)⟩, ⟨356, true, (441637/1000000)⟩, ⟨127, true, (183793/500000)⟩, ⟨234, true, (373231/1000000)⟩, ⟨59, true, (72039/200000)⟩, ⟨137, true, (102739/500000)⟩, ⟨27, true, (8783/62500)⟩, ⟨237, true, (187231/1000000)⟩, ⟨478, true, (6541/50000)⟩, ⟨157, true, (7343/31250)⟩, ⟨579, true, (180739/1000000)⟩, ⟨456, true, (4119/31250)⟩, ⟨149, true, (105331/1000000)⟩, ⟨589, false, (170084133211/250000000000)⟩, ⟨489, false, (341896062867/500000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨239, false, (47013/62500)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (68503604053/125000000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11049433169/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 28, 31, 32, 35, 36, 37, 39, 41, 46, 48, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 82, [32, 16, 5], ⟨158, true, (449981/1000000)⟩⟩, ⟨.polynomial 49, [17, 34, 58], ⟨589, true, (366979/1000000)⟩⟩, ⟨.polynomial 74, [28], ⟨123, true, (373231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [57, 68, 85, 18, 30, 4, 62], ⟨569, true, (34847/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [55, 35, 11, 18, 31, 64, 2], ⟨579, true, (180797/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [55, 22, 87, 88, 96, 8, 2], ⟨236, true, (178763/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [56, 23, 88, 89, 35, 17, 31], ⟨267, true, (171673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [55, 77, 83, 37, 30, 93, 91], ⟨57, true, (235699/1000000)⟩⟩]
def state60 : List Endpoint := [⟨57, true, (235699/1000000)⟩, ⟨267, true, (171673/1000000)⟩, ⟨236, true, (178763/1000000)⟩, ⟨579, true, (180797/1000000)⟩, ⟨569, true, (34847/200000)⟩, ⟨123, true, (373231/1000000)⟩, ⟨589, true, (366979/1000000)⟩, ⟨158, true, (449981/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [56, 78, 84, 38, 16, 32, 42], ⟨567, true, (185307/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [54, 40, 15, 85, 11, 72, 8], ⟨157, true, (235081/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [52, 68, 83, 85, 89, 30, 31], ⟨368, true, (104217/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [51, 1, 39, 78, 80, 72, 11], ⟨478, true, (130829/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [51, 7, 30, 79, 77, 29, 70], ⟨167, true, (103019/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [51, 18, 1, 26, 39, 10, 92], ⟨237, true, (187301/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [51, 71, 23, 2, 36, 102, 101], ⟨27, true, (140547/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [52, 72, 24, 3, 86, 35, 34], ⟨137, true, (205531/1000000)⟩⟩]
def state61 : List Endpoint := [⟨137, true, (205531/1000000)⟩, ⟨27, true, (140547/1000000)⟩, ⟨237, true, (187301/1000000)⟩, ⟨167, true, (103019/1000000)⟩, ⟨478, true, (130829/1000000)⟩, ⟨368, true, (104217/1000000)⟩, ⟨157, true, (235081/1000000)⟩, ⟨567, true, (185307/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨137, true, (205531/1000000)⟩, ⟨27, true, (140547/1000000)⟩, ⟨237, true, (187301/1000000)⟩, ⟨167, true, (103019/1000000)⟩, ⟨478, true, (130829/1000000)⟩, ⟨368, true, (104217/1000000)⟩, ⟨157, true, (235081/1000000)⟩, ⟨567, true, (185307/1000000)⟩, ⟨57, true, (235699/1000000)⟩, ⟨267, true, (171673/1000000)⟩, ⟨236, true, (178763/1000000)⟩, ⟨579, true, (180797/1000000)⟩, ⟨569, true, (34847/200000)⟩, ⟨123, true, (373231/1000000)⟩, ⟨39, true, (447093/1000000)⟩, ⟨178, true, (24353/200000)⟩, ⟨278, true, (41747/250000)⟩, ⟨369, true, (40129/200000)⟩, ⟨257, true, (8687/62500)⟩, ⟨249, true, (172007/500000)⟩, ⟨578, true, (2331/25000)⟩, ⟨379, true, (126499/1000000)⟩, ⟨356, true, (441637/1000000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨589, false, (170084133211/250000000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨129, false, (237322598959/500000000000)⟩, ⟨125, false, (824365705691/1000000000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨239, false, (47013/62500)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨58, false, (876373/1000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨39, false, (826650356579/1000000000000)⟩, ⟨37, false, (58976996731/125000000000)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨35, false, (109513/125000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22, 26, 27, 28, 32, 34, 40, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 105, 106, 107] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [24, 44, 11, 20, 22, 5, 17], ⟨367, true, (40889/250000)⟩⟩, ⟨.polynomial 52, [14, 30], ⟨239, true, (281277/1000000)⟩⟩, ⟨.polynomial 55, [71, 68, 14], ⟨59, true, (72047/200000)⟩⟩, ⟨.polynomial 57, [5, 65, 60], ⟨234, true, (373301/1000000)⟩⟩, ⟨.polynomial 77, [6, 22, 58], ⟨235, true, (419293/1000000)⟩⟩, ⟨.polynomial 86, [67, 21, 9], ⟨248, true, (390817/1000000)⟩⟩, ⟨.polynomial 78, [67, 15, 9], ⟨127, true, (91923/250000)⟩⟩, ⟨.polynomial 59, [61, 6, 14], ⟨356, true, (441863/1000000)⟩⟩]
def state62 : List Endpoint := [⟨356, true, (441863/1000000)⟩, ⟨127, true, (91923/250000)⟩, ⟨248, true, (390817/1000000)⟩, ⟨235, true, (419293/1000000)⟩, ⟨234, true, (373301/1000000)⟩, ⟨59, true, (72047/200000)⟩, ⟨239, true, (281277/1000000)⟩, ⟨367, true, (40889/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 79, [62, 29, 19], ⟨359, true, (50037/125000)⟩⟩, ⟨.polynomial 2, [84, 6, 81, 80, 48], ⟨25, true, (56159/250000)⟩⟩, ⟨.polynomial 83, [85, 29, 82, 6, 43], ⟨24, true, (2828/15625)⟩⟩, ⟨.polynomial 84, [81, 32, 25, 62, 51], ⟨389, true, (113061/1000000)⟩⟩, ⟨.polynomial 81, [2, 3, 9, 7, 54], ⟨259, true, (275041/1000000)⟩⟩, ⟨.polynomial 15, [64, 10, 57, 84, 1, 21, 49], ⟨379, true, (126523/1000000)⟩⟩, ⟨.polynomial 63, [69, 80, 66, 11, 6, 81, 53], ⟨156, true, (151607/1000000)⟩⟩, ⟨.polynomial 87, [69, 9, 66, 79, 68, 77, 50], ⟨578, true, (93259/1000000)⟩⟩]
def state63 : List Endpoint := [⟨578, true, (93259/1000000)⟩, ⟨156, true, (151607/1000000)⟩, ⟨379, true, (126523/1000000)⟩, ⟨259, true, (275041/1000000)⟩, ⟨389, true, (113061/1000000)⟩, ⟨24, true, (2828/15625)⟩, ⟨25, true, (56159/250000)⟩, ⟨359, true, (50037/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 64, [87, 77, 8, 90, 85, 29, 46], ⟨36, true, (153493/1000000)⟩⟩, ⟨.polynomial 22, [6, 71, 79, 88, 18, 75, 51], ⟨47, true, (112969/1000000)⟩⟩, ⟨.polynomial 24, [81, 72, 11, 76, 80, 73, 52], ⟨147, true, (123/625)⟩⟩, ⟨.polynomial 28, [83, 19, 68, 32, 81, 74, 47], ⟨257, true, (69511/500000)⟩⟩, ⟨.polynomial 67, [66, 30, 80, 12, 7, 72, 50], ⟨369, true, (10037/50000)⟩⟩, ⟨.polynomial 69, [96, 33, 19, 90, 93, 13, 60], ⟨256, true, (200377/1000000)⟩⟩, ⟨.polynomial 32, [93, 66, 19, 73, 36, 6, 48], ⟨78, true, (34057/200000)⟩⟩, ⟨.polynomial 33, [19, 38, 86, 74, 36, 27, 51], ⟨278, true, (167037/1000000)⟩⟩]
def state64 : List Endpoint := [⟨278, true, (167037/1000000)⟩, ⟨78, true, (34057/200000)⟩, ⟨256, true, (200377/1000000)⟩, ⟨369, true, (10037/50000)⟩, ⟨257, true, (69511/500000)⟩, ⟨147, true, (123/625)⟩, ⟨47, true, (112969/1000000)⟩, ⟨36, true, (153493/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨278, true, (167037/1000000)⟩, ⟨78, true, (34057/200000)⟩, ⟨256, true, (200377/1000000)⟩, ⟨369, true, (10037/50000)⟩, ⟨257, true, (69511/500000)⟩, ⟨147, true, (123/625)⟩, ⟨47, true, (112969/1000000)⟩, ⟨36, true, (153493/1000000)⟩, ⟨578, true, (93259/1000000)⟩, ⟨156, true, (151607/1000000)⟩, ⟨379, true, (126523/1000000)⟩, ⟨127, true, (91923/250000)⟩, ⟨234, true, (373301/1000000)⟩, ⟨59, true, (72047/200000)⟩, ⟨137, true, (205531/1000000)⟩, ⟨27, true, (140547/1000000)⟩, ⟨478, true, (130829/1000000)⟩, ⟨157, true, (235081/1000000)⟩, ⟨579, true, (180797/1000000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨148, false, (23457/31250)⟩, ⟨359, false, (184879/250000)⟩, ⟨135, false, (109513/125000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨248, false, (2568846441/3906250000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨15, false, (2568846441/3906250000)⟩, ⟨48, false, (23457/31250)⟩, ⟨13, false, (2568846441/3906250000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125749/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 20, 21, 24, 25, 28, 30, 35, 47, 49, 50, 51, 52, 55, 56, 58, 59, 61, 62, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 71, [50, 32, 19, 0, 47, 16, 24], ⟨178, true, (121773/1000000)⟩⟩, ⟨.polynomial 36, [8, 54, 4], ⟨39, true, (447233/1000000)⟩⟩, ⟨.polynomial 43, [4, 50, 11], ⟨125, true, (55623/125000)⟩⟩, ⟨.polynomial 46, [44, 13, 21], ⟨359, true, (1251/3125)⟩⟩, ⟨.polynomial 47, [9, 20, 3], ⟨148, true, (224701/500000)⟩⟩, ⟨.polynomial 82, [22, 13, 4], ⟨158, true, (450113/1000000)⟩⟩, ⟨.polynomial 49, [14, 24, 38], ⟨589, true, (22941/62500)⟩⟩, ⟨.polynomial 74, [19], ⟨123, true, (373301/1000000)⟩⟩]
def state65 : List Endpoint := [⟨123, true, (373301/1000000)⟩, ⟨589, true, (22941/62500)⟩, ⟨158, true, (450113/1000000)⟩, ⟨148, true, (224701/500000)⟩, ⟨359, true, (1251/3125)⟩, ⟨125, true, (55623/125000)⟩, ⟨39, true, (447233/1000000)⟩, ⟨178, true, (121773/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [38, 47, 62, 15, 21, 4, 42], ⟨569, true, (43563/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [38, 25, 10, 15, 22, 44, 2], ⟨579, true, (90411/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [38, 19, 64, 65, 25, 14, 21], ⟨267, true, (171711/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [36, 27, 11, 60, 8, 48, 5], ⟨157, true, (235129/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [34, 0, 26, 53, 55, 48, 7], ⟨478, true, (8177/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [34, 3, 23, 54, 52, 22, 46], ⟨167, true, (103027/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [34, 13, 1, 19, 26, 6, 66], ⟨237, true, (2927/15625)⟩⟩, ⟨.polynomial 55, [70, 68, 6], ⟨59, true, (90063/250000)⟩⟩]
def state66 : List Endpoint := [⟨59, true, (90063/250000)⟩, ⟨237, true, (2927/15625)⟩, ⟨167, true, (103027/1000000)⟩, ⟨478, true, (8177/62500)⟩, ⟨157, true, (235129/1000000)⟩, ⟨267, true, (171711/1000000)⟩, ⟨579, true, (90411/500000)⟩, ⟨569, true, (43563/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨59, true, (90063/250000)⟩, ⟨237, true, (2927/15625)⟩, ⟨167, true, (103027/1000000)⟩, ⟨478, true, (8177/62500)⟩, ⟨267, true, (171711/1000000)⟩, ⟨123, true, (373301/1000000)⟩, ⟨39, true, (447233/1000000)⟩, ⟨178, true, (121773/1000000)⟩, ⟨278, true, (167037/1000000)⟩, ⟨149, true, (105331/1000000)⟩, ⟨359, false, (184879/250000)⟩, ⟨134, false, (874251/1000000)⟩, ⟨249, false, (217295131673/250000000000)⟩, ⟨235, false, (47013/62500)⟩, ⟨234, false, (41101162263/62500000000)⟩, ⟨29, false, (234970639393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (545499/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (15487/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (556430046203/1000000000000)⟩, ⟨245, true, (175634294309/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (545499/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 5, 8, 14, 15, 16, 35, 37, 39, 40, 42, 43, 47, 48, 50, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 57, [1, 29, 24], ⟨234, true, (23333/62500)⟩⟩, ⟨.polynomial 86, [30, 9, 4], ⟨248, true, (390869/1000000)⟩⟩, ⟨.polynomial 78, [30, 6, 4], ⟨127, true, (183869/500000)⟩⟩, ⟨.polynomial 87, [24, 1, 21, 34, 23, 32, 17], ⟨578, true, (46633/500000)⟩⟩, ⟨.polynomial 24, [34, 25, 1, 29, 33, 26, 17], ⟨147, true, (24601/125000)⟩⟩, ⟨.polynomial 32, [41, 21, 5, 23, 11, 1, 15], ⟨78, true, (170309/1000000)⟩⟩, ⟨.polynomial 33, [5, 13, 36, 24, 11, 9, 17], ⟨278, true, (10441/62500)⟩⟩, ⟨.polynomial 71, [37, 23, 16, 0, 34, 10, 19], ⟨178, true, (121777/1000000)⟩⟩]
def state67 : List Endpoint := [⟨178, true, (121777/1000000)⟩, ⟨278, true, (10441/62500)⟩, ⟨78, true, (170309/1000000)⟩, ⟨147, true, (24601/125000)⟩, ⟨578, true, (46633/500000)⟩, ⟨127, true, (183869/500000)⟩, ⟨248, true, (390869/1000000)⟩, ⟨234, true, (23333/62500)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 42, [37, 1, 11], ⟨248, true, (48861/125000)⟩⟩, ⟨.polynomial 47, [4, 12, 1], ⟨148, true, (449417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [25, 36, 43, 48, 4, 3, 26], ⟨678, true, (61477/500000)⟩⟩]
def state68 : List Endpoint := [⟨678, true, (61477/500000)⟩, ⟨148, true, (449417/1000000)⟩, ⟨248, true, (48861/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-90063/250000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-23333/62500),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-48861/125000),[])]
def factor3 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-449417/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-170309/1000000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-121777/1000000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
def factor22 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-61477/500000),[])]
def factor26 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [((10539972169/13689125000),[]), (-1,[6]), (-1,[7])]
def factor30 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (90063/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((90063/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (23333/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((23333/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (48861/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((48861/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (449417/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((449417/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨78, true, (170309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((170309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (121777/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((121777/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (61477/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((61477/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hh : h ≤ ((109513/125000) : ℝ) := by
      have hbnd := (hbox 5).2
      norm_num [Box.upper,BoundsRpmpmmmppm.Stage1.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have hc : c ≤ ((109513/125000) : ℝ) := by
      have hbnd := (hbox 2).2
      norm_num [Box.upper,BoundsRpmpmmmppm.Stage1.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have he := (p.sum_separation hh hc).1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    linarith only [he]
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((62043/500000),(6701/15625)), ((62679/500000),(444373/1000000)), ((625411/1000000),(874761/1000000)), ((570983/1000000),(216659/250000)), ((117277/200000),(874761/1000000)), ((309801/500000),(216659/250000)), ((142319/1000000),(181709/500000)), ((367521/1000000),(624611/1000000)), ((110007/200000),(390941/500000)), ((4917/15625),(109079/200000)), ((392987/500000),1), ((62043/500000),(389259/1000000)), ((177423/1000000),(463657/1000000)), ((802949/1000000),1)]

def box0 : Box := [((123627/1000000),(462277/1000000)), ((15487/125000),(224539/500000)), ((275461/500000),(109513/125000)), ((569793/1000000),(874251/1000000)), ((547659/1000000),(109513/125000)), ((282959/500000),(874251/1000000)), ((15487/125000),(189511/500000)), ((353709/1000000),(644469/1000000)), ((60347/125000),(12236/15625)), ((25197/100000),(275831/500000)), ((360401/500000),1), ((123627/1000000),(85617/200000)), ((148543/1000000),(465033/1000000)), ((23117/31250),1)]
def cutGroup0 : List Cut := [⟨0,4,true,(547659/1000000)⟩, ⟨0,12,false,(465033/1000000)⟩, ⟨1,1,false,(224539/500000)⟩, ⟨1,2,true,(275461/500000)⟩, ⟨2,3,true,(569793/1000000)⟩, ⟨2,11,false,(85617/200000)⟩, ⟨3,12,true,(148543/1000000)⟩, ⟨4,10,true,(360401/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmpmmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123627/1000000),(9191/20000)), ((15487/125000),(224539/500000)), ((275461/500000),(109513/125000)), ((569793/1000000),(874251/1000000)), ((547659/1000000),(109513/125000)), ((282959/500000),(54511/62500)), ((1553/12500),(189511/500000)), ((44257/125000),(321171/500000)), ((60347/125000),(12236/15625)), ((18371/62500),(275831/500000)), ((360401/500000),1), ((123627/1000000),(212417/500000)), ((148543/1000000),(465033/1000000)), ((186417/250000),1)]
def cutGroup1 : List Cut := [⟨5,11,false,(212417/500000)⟩, ⟨6,5,false,(54511/62500)⟩, ⟨6,13,true,(186417/250000)⟩, ⟨7,6,true,(1553/12500)⟩, ⟨8,7,false,(321171/500000)⟩, ⟨9,9,true,(18371/62500)⟩, ⟨10,0,false,(9191/20000)⟩, ⟨10,7,true,(44257/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123627/1000000),(9191/20000)), ((15487/125000),(224539/500000)), ((275461/500000),(10947/12500)), ((569793/1000000),(218029/250000)), ((547659/1000000),(10947/12500)), ((569793/1000000),(54511/62500)), ((1553/12500),(366327/1000000)), ((44257/125000),(321171/500000)), ((524831/1000000),(12236/15625)), ((18371/62500),(275831/500000)), ((360401/500000),1), ((123627/1000000),(52707/125000)), ((148543/1000000),(465033/1000000)), ((186417/250000),1)]
def cutGroup2 : List Cut := [⟨11,8,true,(524831/1000000)⟩, ⟨12,6,false,(366327/1000000)⟩, ⟨13,11,false,(52707/125000)⟩, ⟨14,3,false,(54511/62500)⟩, ⟨14,5,true,(569793/1000000)⟩, ⟨15,2,false,(10947/12500)⟩, ⟨16,4,false,(10947/12500)⟩, ⟨17,3,false,(218029/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((99/800),(9191/20000)), ((12427/100000),(224539/500000)), ((621481/1000000),(10947/12500)), ((569793/1000000),(218029/250000)), ((569793/1000000),(10947/12500)), ((123779/200000),(218029/250000)), ((1553/12500),(366327/1000000)), ((44257/125000),(321171/500000)), ((524831/1000000),(12236/15625)), ((18371/62500),(275831/500000)), ((360401/500000),1), ((123627/1000000),(52707/125000)), ((148543/1000000),(464631/1000000)), ((186417/250000),1)]
def cutGroup3 : List Cut := [⟨18,5,false,(218029/250000)⟩, ⟨19,1,true,(497/4000)⟩, ⟨20,2,true,(621481/1000000)⟩, ⟨20,5,true,(123779/200000)⟩, ⟨21,4,true,(569793/1000000)⟩, ⟨22,0,true,(99/800)⟩, ⟨23,1,true,(12427/100000)⟩, ⟨0,12,false,(464631/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((99/800),(9191/20000)), ((12427/100000),(447689/1000000)), ((621481/1000000),(875729/1000000)), ((57011/100000),(218029/250000)), ((569793/1000000),(10947/12500)), ((123779/200000),(13551/15625)), ((1553/12500),(366327/1000000)), ((44257/125000),(321171/500000)), ((524831/1000000),(12236/15625)), ((18371/62500),(275831/500000)), ((78183/100000),1), ((61877/500000),(52707/125000)), ((43781/250000),(464631/1000000)), ((801297/1000000),1)]
def cutGroup4 : List Cut := [⟨24,11,true,(61877/500000)⟩, ⟨1,1,false,(447689/1000000)⟩, ⟨2,3,true,(57011/100000)⟩, ⟨3,12,true,(43781/250000)⟩, ⟨4,2,false,(875729/1000000)⟩, ⟨4,10,true,(78183/100000)⟩, ⟨6,5,false,(13551/15625)⟩, ⟨6,13,true,(801297/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((99/800),(56607/125000)), ((12427/100000),(447689/1000000)), ((621481/1000000),(875729/1000000)), ((57011/100000),(218029/250000)), ((569793/1000000),(10947/12500)), ((123779/200000),(13551/15625)), ((125081/1000000),(366327/1000000)), ((177547/500000),(127439/200000)), ((108433/200000),(12236/15625)), ((154987/500000),(274959/500000)), ((78183/100000),1), ((61877/500000),(52707/125000)), ((43781/250000),(464631/1000000)), ((801297/1000000),1)]
def cutGroup5 : List Cut := [⟨7,6,true,(125081/1000000)⟩, ⟨8,7,false,(127439/200000)⟩, ⟨9,9,true,(294061/1000000)⟩, ⟨25,9,true,(154987/500000)⟩, ⟨10,0,false,(56607/125000)⟩, ⟨10,7,true,(177547/500000)⟩, ⟨11,8,true,(108433/200000)⟩, ⟨11,9,false,(274959/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((99/800),(56607/125000)), ((12427/100000),(447689/1000000)), ((621481/1000000),(437459/500000)), ((57011/100000),(13551/15625)), ((569793/1000000),(437459/500000)), ((123779/200000),(13551/15625)), ((13703/100000),(73097/200000)), ((177547/500000),(127439/200000)), ((108433/200000),(782747/1000000)), ((154987/500000),(274959/500000)), ((78183/100000),1), ((61877/500000),(197357/500000)), ((43781/250000),(464631/1000000)), ((801297/1000000),1)]
def cutGroup6 : List Cut := [⟨26,6,true,(13703/100000)⟩, ⟨12,6,false,(73097/200000)⟩, ⟨27,8,false,(782747/1000000)⟩, ⟨13,11,false,(197357/500000)⟩, ⟨14,3,false,(13551/15625)⟩, ⟨28,4,false,(875729/1000000)⟩, ⟨15,2,false,(437459/500000)⟩, ⟨16,4,false,(437459/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124031/1000000),(56607/125000)), ((31277/250000),(447689/1000000)), ((625073/1000000),(437459/500000)), ((57011/100000),(27097/31250)), ((57011/100000),(437459/500000)), ((619491/1000000),(27097/31250)), ((13703/100000),(73097/200000)), ((177547/500000),(632923/1000000)), ((108433/200000),(782747/1000000)), ((154987/500000),(274959/500000)), ((78183/100000),1), ((61877/500000),(197357/500000)), ((43781/250000),(464631/1000000)), ((801297/1000000),1)]
def cutGroup7 : List Cut := [⟨17,3,false,(27097/31250)⟩, ⟨18,5,false,(27097/31250)⟩, ⟨19,1,true,(31277/250000)⟩, ⟨20,2,true,(625073/1000000)⟩, ⟨20,5,true,(619491/1000000)⟩, ⟨29,7,false,(632923/1000000)⟩, ⟨21,4,true,(57011/100000)⟩, ⟨22,0,true,(124031/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124031/1000000),(56607/125000)), ((62679/500000),(444373/1000000)), ((625073/1000000),(437419/500000)), ((570983/1000000),(27097/31250)), ((117277/200000),(437459/500000)), ((619491/1000000),(27097/31250)), ((13703/100000),(73097/200000)), ((177547/500000),(632923/1000000)), ((108433/200000),(782747/1000000)), ((154987/500000),(274959/500000)), ((78183/100000),1), ((15509/125000),(197357/500000)), ((177423/1000000),(463657/1000000)), ((801297/1000000),1)]
def cutGroup8 : List Cut := [⟨30,1,true,(62679/500000)⟩, ⟨0,4,true,(117277/200000)⟩, ⟨0,12,false,(463657/1000000)⟩, ⟨24,11,true,(15509/125000)⟩, ⟨1,1,false,(444373/1000000)⟩, ⟨2,3,true,(570983/1000000)⟩, ⟨3,12,true,(177423/1000000)⟩, ⟨4,2,false,(437419/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((124031/1000000),(6701/15625)), ((62679/500000),(444373/1000000)), ((625073/1000000),(437419/500000)), ((570983/1000000),(27097/31250)), ((117277/200000),(437459/500000)), ((619491/1000000),(433333/500000)), ((13703/100000),(73097/200000)), ((367521/1000000),(624611/1000000)), ((110007/200000),(782747/1000000)), ((4917/15625),(274959/500000)), ((392987/500000),1), ((15509/125000),(197357/500000)), ((177423/1000000),(463657/1000000)), ((802949/1000000),1)]
def cutGroup9 : List Cut := [⟨4,10,true,(392987/500000)⟩, ⟨6,5,false,(433333/500000)⟩, ⟨6,13,true,(802949/1000000)⟩, ⟨8,7,false,(624611/1000000)⟩, ⟨25,9,true,(4917/15625)⟩, ⟨10,0,false,(6701/15625)⟩, ⟨10,7,true,(367521/1000000)⟩, ⟨11,8,true,(110007/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((62043/500000),(6701/15625)), ((62679/500000),(444373/1000000)), ((625073/1000000),(437419/500000)), ((570983/1000000),(433333/500000)), ((117277/200000),(437419/500000)), ((619491/1000000),(433333/500000)), ((142319/1000000),(181709/500000)), ((367521/1000000),(624611/1000000)), ((110007/200000),(390941/500000)), ((4917/15625),(109079/200000)), ((392987/500000),1), ((15509/125000),(389259/1000000)), ((177423/1000000),(463657/1000000)), ((802949/1000000),1)]
def cutGroup10 : List Cut := [⟨11,9,false,(109079/200000)⟩, ⟨26,6,true,(142319/1000000)⟩, ⟨12,6,false,(181709/500000)⟩, ⟨27,8,false,(390941/500000)⟩, ⟨13,11,false,(389259/1000000)⟩, ⟨14,3,false,(433333/500000)⟩, ⟨28,4,false,(437419/500000)⟩, ⟨31,0,true,(62043/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨32,11,true,(62043/500000)⟩, ⟨15,2,false,(874761/1000000)⟩, ⟨16,4,false,(874761/1000000)⟩, ⟨17,3,false,(216659/250000)⟩, ⟨18,5,false,(216659/250000)⟩, ⟨20,2,true,(625411/1000000)⟩, ⟨20,5,true,(309801/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck11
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  exact coordinate_bounds p hbox hs hstate68


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2125210911/15625000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-113238674841/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-37932357277/250000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-57568968161/500000000000))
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
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((68622895933/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-51326809287/250000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-135590923251/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((11917486977/250000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-37161900029/500000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-118808465557/500000000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((69451215311/1000000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-9398160591/125000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-2009997021/31250000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-52774650917/250000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((80504401913/1000000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((17737355447/1000000000000))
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

def seeds : List Endpoint := [⟨178, false, (164555134247/500000000000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨259, false, (348669/500000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨248, false, (6494654171/10000000000)⟩, ⟨124, false, (216659/250000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨59, false, (152702029233/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨25, false, (9827358113/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (404393737/1600000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨349, true, (335293925043/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (135590923251/1000000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (205505625627/500000000000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (60209584341/200000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (456482631583/1000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (90054057063/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,8) false (164555134247/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 false
              [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10])] ((164555134247/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (635486587121/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((635486587121/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (203464017919/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((203464017919/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (319673957407/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((319673957407/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (14851/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((14851/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (348669/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((348669/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (874761/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((874761/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (47676970523/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((47676970523/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (216659/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((216659/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (28817825539/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((28817825539/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (348669/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((348669/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51085170923/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51085170923/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (168982754021/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((168982754021/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (6494654171/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((6494654171/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (216659/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((216659/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (81744129837/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((81744129837/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (162364904577/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((162364904577/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (749403/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((749403/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (162364904577/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((162364904577/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (152702029233/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((152702029233/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (437957/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((437957/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (12991075611/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((12991075611/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (14851/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((14851/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (3217768551/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((3217768551/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (465565292001/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((465565292001/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (12991075611/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((12991075611/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (874761/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((874761/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (7072550209/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((7072550209/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (9827358113/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((9827358113/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (404393737/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-404393737/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (33341/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-33341/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (73948707933/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-73948707933/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (335293925043/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-335293925043/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (577071994941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-577071994941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (125239/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-125239/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (135590923251/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-135590923251/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (205505625627/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-205505625627/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (204555413547/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-204555413547/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (597997029113/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-597997029113/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11414829077/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11414829077/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (60209584341/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-60209584341/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (456482631583/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-456482631583/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (47047531877/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-47047531877/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (9510533649/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-9510533649/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,8) true (24382092441/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-24382092441/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (90054057063/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-90054057063/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(1,[124, 279]), (-1,[247, 129]), (-1,[249, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,5,7,9⟩
def clause : Clause := [[(1,[125, 179]), (-1,[127, 159]), (-1,[129, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,5,1,8,9⟩
def clause : Clause := [[(-1,[157, 789]), (-1,[578, 179]), (1,[579, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 5 7 8 9
def clause : Clause := [[(-1,[578, 39]), (-1,[789, 35]), (1,[589, 37]), (-1,[579, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 3 4 7
def clause : Clause := [[(1,[234, 57]), (-1,[347, 25]), (-1,[247, 35]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (-1,[168, 25]), (1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 7 8 9
def clause : Clause := [[(-1,[378, 249]), (-1,[789, 234]), (-1,[389, 247]), (1,[379, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 2 3 4 7
def clause : Clause := [[(-1,[234, 178]), (-1,[347, 128]), (-1,[247, 138]), (1,[237, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 2 4 5 7
def clause : Clause := [[(-1,[245, 178]), (-1,[457, 128]), (1,[257, 148]), (-1,[247, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 9 2 5 1 7
def clause : Clause := [[(1,[125, 679]), (-1,[157, 269]), (-1,[127, 569]), (-1,[257, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 0 3 5 9
def clause : Clause := [[(-1,[35, 789]), (1,[359, 78]), (-1,[59, 378]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (-1,[357, 89]), (-1,[57, 389]), (1,[37, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 8 9 3 5 1 7
def clause : Clause := [[(-1,[135, 789]), (-1,[157, 389]), (1,[137, 589]), (-1,[357, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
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
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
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
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,7,8,9⟩
def clause : Clause := [[(1,[37, 389]), (-1,[38, 379]), (-1,[39, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (-1,[239, 56]), (1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,0,2,3,9⟩
def clause : Clause := [[(-1,[25, 359]), (1,[35, 259]), (-1,[59, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 4 3 5 7 8
def clause : Clause := [[(-1,[357, 248]), (1,[578, 234]), (-1,[378, 245]), (-1,[358, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 1 0 5 6 8
def clause : Clause := [[(-1,[56, 128]), (-1,[568, 12]), (1,[68, 125]), (-1,[58, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 7 4 5 1 8
def clause : Clause := [[(-1,[145, 378]), (1,[158, 347]), (-1,[148, 357]), (-1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 6 8 2 5 1 9
def clause : Clause := [[(1,[125, 689]), (-1,[159, 268]), (-1,[129, 568]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C91

namespace C92
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 1 2 4 8 9
def clause : Clause := [[(-1,[248, 139]), (-1,[489, 123]), (1,[289, 134]), (-1,[249, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨3,2,1,7,8⟩
def clause : Clause := [[(-1,[123, 378]), (1,[237, 138]), (-1,[238, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 6 2 5 8 9
def clause : Clause := [[(-1,[258, 69]), (-1,[589, 26]), (-1,[289, 56]), (1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    signed_clause hs C91.terms (by simpa [C91.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [57, 54, 32], ⟨128, true, (32159/100000)⟩⟩, ⟨.polynomial 1, [36, 34, 31], ⟨158, true, (219373/500000)⟩⟩, ⟨.polynomial 2, [85, 74, 80, 79, 25], ⟨25, true, (237653/1000000)⟩⟩, ⟨.polynomial 2, [86, 75, 81, 80, 31], ⟨39, true, (311259/1000000)⟩⟩, ⟨.polynomial 3, [81, 72, 0, 78, 23], ⟨36, true, (70033/500000)⟩⟩, ⟨.polynomial 4, [65, 60, 64, 61, 19], ⟨279, true, (80823/500000)⟩⟩, ⟨.polynomial 5, [71, 55, 69, 57, 24], ⟨138, true, (61293/500000)⟩⟩, ⟨.polynomial 6, [68, 50, 64, 58, 23], ⟨146, true, (33653/200000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (33653/200000)⟩, ⟨138, true, (61293/500000)⟩, ⟨279, true, (80823/500000)⟩, ⟨36, true, (70033/500000)⟩, ⟨39, true, (311259/1000000)⟩, ⟨25, true, (237653/1000000)⟩, ⟨158, true, (219373/500000)⟩, ⟨128, true, (32159/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [66, 51, 65, 55, 24], ⟨156, true, (8973/62500)⟩⟩, ⟨.polynomial 8, [74, 43, 64, 56, 20], ⟨139, true, (233679/1000000)⟩⟩, ⟨.polynomial 9, [71, 44, 65, 50, 21], ⟨149, true, (113563/1000000)⟩⟩, ⟨.polynomial 10, [67, 45, 66, 46, 22], ⟨179, true, (118017/1000000)⟩⟩, ⟨.polynomial 11, [11, 46, 67, 10, 23], ⟨189, true, (186353/1000000)⟩⟩, ⟨.polynomial 12, [48, 42, 46, 1, 13], ⟨579, true, (10477/100000)⟩⟩, ⟨.polynomial 13, [47, 10, 43, 91, 0, 90, 15], ⟨37, true, (149959/1000000)⟩⟩, ⟨.polynomial 14, [65, 12, 75, 92, 79, 90, 33], ⟨57, true, (74069/500000)⟩⟩]
def state1 : List Endpoint := [⟨57, true, (74069/500000)⟩, ⟨37, true, (149959/1000000)⟩, ⟨579, true, (10477/100000)⟩, ⟨189, true, (186353/1000000)⟩, ⟨179, true, (118017/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨139, true, (233679/1000000)⟩, ⟨156, true, (8973/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [81, 90, 59, 13, 73, 93, 37], ⟨236, true, (80559/500000)⟩⟩, ⟨.polynomial 16, [74, 90, 49, 14, 16, 91, 38], ⟨268, true, (72713/500000)⟩⟩, ⟨.polynomial 17, [61, 90, 49, 95, 8, 92, 39], ⟨369, true, (160549/1000000)⟩⟩, ⟨.polynomial 18, [61, 91, 48, 96, 60, 3, 39], ⟨379, true, (109977/1000000)⟩⟩, ⟨.polynomial 19, [82, 91, 60, 100, 81, 94, 31], ⟨46, true, (20799/200000)⟩⟩, ⟨.polynomial 20, [98, 81, 67, 103, 6, 83, 39], ⟨57, true, (155121/1000000)⟩⟩, ⟨.polynomial 21, [68, 81, 2, 84, 66, 82, 40], ⟨579, true, (129461/1000000)⟩⟩, ⟨.polynomial 22, [65, 82, 52, 89, 64, 83, 36], ⟨379, true, (2237/20000)⟩⟩]
def state2 : List Endpoint := [⟨379, true, (2237/20000)⟩, ⟨579, true, (129461/1000000)⟩, ⟨57, true, (155121/1000000)⟩, ⟨46, true, (20799/200000)⟩, ⟨379, true, (109977/1000000)⟩, ⟨369, true, (160549/1000000)⟩, ⟨268, true, (72713/500000)⟩, ⟨236, true, (80559/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [101, 79, 68, 105, 96, 89, 35], ⟨39, true, (66949/200000)⟩⟩, ⟨.polynomial 24, [86, 71, 81, 77, 85, 72, 42], ⟨147, true, (48563/250000)⟩⟩, ⟨.polynomial 25, [86, 70, 20, 78, 85, 72, 43], ⟨479, true, (112407/1000000)⟩⟩, ⟨.polynomial 26, [56, 74, 14, 73, 15, 72, 32], ⟨178, true, (119489/1000000)⟩⟩, ⟨.polynomial 27, [25, 71, 102, 93, 108, 75, 53], ⟨256, true, (9917/62500)⟩⟩, ⟨.polynomial 28, [103, 19, 97, 76, 101, 72, 54], ⟨569, true, (158103/1000000)⟩⟩, ⟨.polynomial 29, [113, 69, 107, 90, 27, 80, 47], ⟨47, true, (116569/1000000)⟩⟩, ⟨.polynomial 30, [97, 3, 81, 30, 91, 24, 35], ⟨237, true, (50263/500000)⟩⟩]
def state3 : List Endpoint := [⟨237, true, (50263/500000)⟩, ⟨47, true, (116569/1000000)⟩, ⟨569, true, (158103/1000000)⟩, ⟨256, true, (9917/62500)⟩, ⟨178, true, (119489/1000000)⟩, ⟨479, true, (112407/1000000)⟩, ⟨147, true, (48563/250000)⟩, ⟨39, true, (66949/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [94, 4, 71, 31, 92, 30, 36], ⟨257, true, (124617/1000000)⟩⟩, ⟨.polynomial 32, [68, 86, 89, 3, 0, 64, 44], ⟨679, true, (96903/1000000)⟩⟩, ⟨.polynomial 33, [111, 63, 106, 76, 9, 67, 39], ⟨78, true, (163027/1000000)⟩⟩, ⟨.polynomial 34, [101, 7, 96, 77, 100, 71, 43], ⟨278, true, (132579/1000000)⟩⟩, ⟨.polynomial 35, [83, 65, 70, 78, 26, 69, 41], ⟨178, true, (3827/31250)⟩⟩, ⟨.polynomial 36, [114, 66, 83, 104, 15, 78, 38], ⟨37, true, (155833/1000000)⟩⟩, ⟨.polynomial 37, [85, 67, 73, 79, 84, 25, 39], ⟨137, true, (30167/200000)⟩⟩, ⟨.polynomial 38, [34, 107, 20], ⟨39, true, (78723/200000)⟩⟩]
def state4 : List Endpoint := [⟨39, true, (78723/200000)⟩, ⟨137, true, (30167/200000)⟩, ⟨37, true, (155833/1000000)⟩, ⟨178, true, (3827/31250)⟩, ⟨278, true, (132579/1000000)⟩, ⟨78, true, (163027/1000000)⟩, ⟨679, true, (96903/1000000)⟩, ⟨257, true, (124617/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [9, 5, 76], ⟨48, true, (93149/250000)⟩⟩, ⟨.polynomial 40, [115, 109, 11], ⟨59, true, (344103/1000000)⟩⟩, ⟨.polynomial 41, [111, 110, 8], ⟨79, true, (282903/1000000)⟩⟩, ⟨.polynomial 42, [11, 103, 93], ⟨234, true, (143263/500000)⟩⟩, ⟨.polynomial 43, [12, 11, 90], ⟨235, true, (318143/1000000)⟩⟩, ⟨.polynomial 44, [28, 102, 88], ⟨123, true, (173559/500000)⟩⟩, ⟨.polynomial 45, [13, 10, 79], ⟨258, true, (87549/250000)⟩⟩, ⟨.polynomial 46, [104, 29, 79], ⟨128, true, (165713/500000)⟩⟩]
def state5 : List Endpoint := [⟨128, true, (165713/500000)⟩, ⟨258, true, (87549/250000)⟩, ⟨123, true, (173559/500000)⟩, ⟨235, true, (318143/1000000)⟩, ⟨234, true, (143263/500000)⟩, ⟨79, true, (282903/1000000)⟩, ⟨59, true, (344103/1000000)⟩, ⟨48, true, (93149/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [94, 24, 25], ⟨359, true, (334311/1000000)⟩⟩, ⟨.polynomial 48, [23, 85, 12], ⟨148, true, (102429/250000)⟩⟩, ⟨.polynomial 49, [86, 23, 79], ⟨489, true, (298407/1000000)⟩⟩, ⟨.polynomial 50, [86, 84, 14], ⟨158, true, (46821/100000)⟩⟩, ⟨.polynomial 51, [85, 29, 81], ⟨589, true, (315461/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [80, 106, 121, 133, 130, 8, 4], ⟨356, true, (381157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [80, 100, 32, 16, 13, 103, 92], ⟨478, true, (4909/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [80, 98, 126, 50, 130, 107, 95], ⟨456, true, (34001/250000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (34001/250000)⟩, ⟨478, true, (4909/40000)⟩, ⟨356, true, (381157/1000000)⟩, ⟨589, true, (315461/1000000)⟩, ⟨158, true, (46821/100000)⟩, ⟨489, true, (298407/1000000)⟩, ⟨148, true, (102429/250000)⟩, ⟨359, true, (334311/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨456, true, (34001/250000)⟩, ⟨478, true, (4909/40000)⟩, ⟨356, true, (381157/1000000)⟩, ⟨589, true, (315461/1000000)⟩, ⟨158, true, (46821/100000)⟩, ⟨489, true, (298407/1000000)⟩, ⟨148, true, (102429/250000)⟩, ⟨359, true, (334311/1000000)⟩, ⟨128, true, (165713/500000)⟩, ⟨258, true, (87549/250000)⟩, ⟨123, true, (173559/500000)⟩, ⟨235, true, (318143/1000000)⟩, ⟨234, true, (143263/500000)⟩, ⟨79, true, (282903/1000000)⟩, ⟨59, true, (344103/1000000)⟩, ⟨39, true, (78723/200000)⟩, ⟨137, true, (30167/200000)⟩, ⟨178, true, (3827/31250)⟩, ⟨278, true, (132579/1000000)⟩, ⟨78, true, (163027/1000000)⟩, ⟨47, true, (116569/1000000)⟩, ⟨256, true, (9917/62500)⟩, ⟨147, true, (48563/250000)⟩, ⟨379, true, (2237/20000)⟩, ⟨46, true, (20799/200000)⟩, ⟨369, true, (160549/1000000)⟩, ⟨189, true, (186353/1000000)⟩, ⟨179, true, (118017/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨139, true, (233679/1000000)⟩, ⟨156, true, (8973/62500)⟩, ⟨146, true, (33653/200000)⟩, ⟨138, true, (61293/500000)⟩, ⟨36, true, (70033/500000)⟩, ⟨25, true, (237653/1000000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨259, false, (348669/500000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨248, false, (6494654171/10000000000)⟩, ⟨124, false, (216659/250000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨59, false, (152702029233/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (404393737/1600000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨349, true, (335293925043/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (90054057063/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 25, 27, 30, 32, 35, 37, 43, 44, 45, 46, 47, 48, 49, 51, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117, 118, 119, 124, 126, 127, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [59, 73, 92, 33, 14, 7, 66], ⟨569, true, (163501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [60, 74, 93, 34, 14, 24, 28], ⟨679, true, (13767/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [58, 3, 21, 22, 104, 14, 91], ⟨237, true, (2117/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [59, 4, 22, 23, 17, 71, 6], ⟨579, true, (10589/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [59, 34, 96, 97, 106, 15, 14], ⟨236, true, (80809/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [60, 35, 97, 98, 106, 93, 92], ⟨246, true, (240301/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [61, 36, 98, 99, 104, 15, 14], ⟨268, true, (20899/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [60, 6, 97, 100, 103, 22], ⟨36, true, (30521/200000)⟩⟩]
def state7 : List Endpoint := [⟨36, true, (30521/200000)⟩, ⟨268, true, (20899/125000)⟩, ⟨246, true, (240301/1000000)⟩, ⟨236, true, (80809/500000)⟩, ⟨579, true, (10589/62500)⟩, ⟨237, true, (2117/15625)⟩, ⟨679, true, (13767/100000)⟩, ⟨569, true, (163501/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [61, 7, 98, 101, 68, 47], ⟨356, false, (714559/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [61, 88, 95, 6, 43, 105, 103], ⟨57, true, (63871/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [62, 89, 96, 7, 109, 2, 34], ⟨67, true, (25957/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [63, 90, 97, 8, 32, 13, 11], ⟨567, true, (87177/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [62, 85, 96, 7, 97, 89, 40], ⟨469, true, (37527/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 44, 97, 7, 102, 91, 45], ⟨368, true, (101203/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [61, 15, 32, 100, 99, 19], ⟨479, true, (120037/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 1,9, true⟩, [62, 16, 33, 101, 98, 43, 41], ⟨179, true, (155247/1000000)⟩⟩]
def state8 : List Endpoint := [⟨179, true, (155247/1000000)⟩, ⟨479, true, (120037/1000000)⟩, ⟨368, true, (101203/1000000)⟩, ⟨469, true, (37527/200000)⟩, ⟨567, true, (87177/500000)⟩, ⟨67, true, (25957/250000)⟩, ⟨57, true, (63871/250000)⟩, ⟨356, false, (714559/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [57, 1, 39, 95, 26, 103, 99], ⟨127, true, (336491/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [57, 84, 33, 92, 95, 86, 23], ⟨478, true, (126671/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [56, 35, 0, 40, 30, 28, 107], ⟨237, true, (84133/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [56, 81, 4, 1, 120, 117, 116], ⟨27, true, (72747/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [57, 82, 5, 2, 100, 52, 49], ⟨137, true, (105353/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [56, 83, 17, 86, 117, 116, 36], ⟨37, true, (212459/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 84, 18, 87, 24, 8, 47], ⟨367, true, (150857/1000000)⟩⟩, ⟨.polynomial 52, [37, 84], ⟨259, true, (64973/250000)⟩⟩]
def state9 : List Endpoint := [⟨259, true, (64973/250000)⟩, ⟨367, true, (150857/1000000)⟩, ⟨37, true, (212459/1000000)⟩, ⟨137, true, (105353/500000)⟩, ⟨27, true, (72747/500000)⟩, ⟨237, true, (84133/500000)⟩, ⟨478, true, (126671/1000000)⟩, ⟨127, true, (336491/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨259, true, (64973/250000)⟩, ⟨367, true, (150857/1000000)⟩, ⟨37, true, (212459/1000000)⟩, ⟨137, true, (105353/500000)⟩, ⟨27, true, (72747/500000)⟩, ⟨237, true, (84133/500000)⟩, ⟨478, true, (126671/1000000)⟩, ⟨127, true, (336491/1000000)⟩, ⟨179, true, (155247/1000000)⟩, ⟨469, true, (37527/200000)⟩, ⟨567, true, (87177/500000)⟩, ⟨67, true, (25957/250000)⟩, ⟨57, true, (63871/250000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨36, true, (30521/200000)⟩, ⟨268, true, (20899/125000)⟩, ⟨236, true, (80809/500000)⟩, ⟨579, true, (10589/62500)⟩, ⟨679, true, (13767/100000)⟩, ⟨569, true, (163501/1000000)⟩, ⟨456, true, (34001/250000)⟩, ⟨158, true, (46821/100000)⟩, ⟨47, true, (116569/1000000)⟩, ⟨379, true, (2237/20000)⟩, ⟨46, true, (20799/200000)⟩, ⟨369, true, (160549/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨259, false, (348669/500000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨124, false, (216659/250000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨59, false, (152702029233/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (404393737/1600000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 28, 44, 47, 48, 49, 52, 55, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [2, 22, 70], ⟨34, true, (105507/250000)⟩⟩, ⟨.polynomial 54, [15, 82, 26], ⟨39, true, (203077/500000)⟩⟩, ⟨.polynomial 55, [26, 83, 11], ⟨49, true, (38463/100000)⟩⟩, ⟨.polynomial 56, [87, 84, 22], ⟨59, true, (349501/1000000)⟩⟩, ⟨.polynomial 57, [15, 85, 22], ⟨79, true, (167249/500000)⟩⟩, ⟨.polynomial 58, [10, 82, 75], ⟨234, true, (177133/500000)⟩⟩, ⟨.polynomial 59, [22, 81, 71], ⟨123, true, (173809/500000)⟩⟩, ⟨.polynomial 0, [82, 22, 63], ⟨128, true, (44149/125000)⟩⟩]
def state10 : List Endpoint := [⟨128, true, (44149/125000)⟩, ⟨123, true, (173809/500000)⟩, ⟨234, true, (177133/500000)⟩, ⟨79, true, (167249/500000)⟩, ⟨59, true, (349501/1000000)⟩, ⟨49, true, (38463/100000)⟩, ⟨39, true, (203077/500000)⟩, ⟨34, true, (105507/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [75, 9, 18], ⟨356, true, (418211/1000000)⟩⟩, ⟨.polynomial 61, [76, 32, 26], ⟨359, true, (187137/500000)⟩⟩, ⟨.polynomial 62, [67, 27, 64], ⟨589, true, (11107/31250)⟩⟩, ⟨.polynomial 63, [103, 8, 99, 10, 60], ⟨24, true, (186363/1000000)⟩⟩, ⟨.polynomial 2, [104, 8, 100, 99, 61], ⟨25, true, (245613/1000000)⟩⟩, ⟨.polynomial 64, [7, 87, 6, 89, 53], ⟨239, true, (278149/1000000)⟩⟩, ⟨.polynomial 65, [100, 37, 12, 78, 64], ⟨389, true, (4139/40000)⟩⟩, ⟨.polynomial 5, [8, 84, 95, 86, 59], ⟨138, true, (132411/1000000)⟩⟩]
def state11 : List Endpoint := [⟨138, true, (132411/1000000)⟩, ⟨389, true, (4139/40000)⟩, ⟨239, true, (278149/1000000)⟩, ⟨25, true, (245613/1000000)⟩, ⟨24, true, (186363/1000000)⟩, ⟨589, true, (11107/31250)⟩, ⟨359, true, (187137/500000)⟩, ⟨356, true, (418211/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 8, [9, 74, 90, 84, 54], ⟨139, true, (120743/500000)⟩⟩, ⟨.polynomial 11, [9, 75, 91, 38, 55], ⟨189, true, (40001/200000)⟩⟩, ⟨.polynomial 15, [11, 102, 83, 5, 93, 105, 65], ⟨236, true, (172083/1000000)⟩⟩, ⟨.polynomial 18, [83, 15, 73, 106, 4, 31, 65], ⟨379, true, (26383/200000)⟩⟩, ⟨.polynomial 66, [88, 101, 85, 16, 11, 102, 69], ⟨156, true, (153463/1000000)⟩⟩, ⟨.polynomial 67, [108, 96, 12, 112, 105, 14, 59], ⟨36, true, (156391/1000000)⟩⟩, ⟨.polynomial 68, [107, 97, 42, 113, 106, 100, 60], ⟨46, true, (104927/1000000)⟩⟩, ⟨.polynomial 69, [11, 90, 100, 110, 27, 95, 66], ⟨47, true, (122977/1000000)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (122977/1000000)⟩, ⟨46, true, (104927/1000000)⟩, ⟨36, true, (156391/1000000)⟩, ⟨156, true, (153463/1000000)⟩, ⟨379, true, (26383/200000)⟩, ⟨236, true, (172083/1000000)⟩, ⟨189, true, (40001/200000)⟩, ⟨139, true, (120743/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [0, 14, 19, 96, 21, 91, 76], ⟨479, true, (70699/500000)⟩⟩, ⟨.polynomial 24, [103, 92, 32, 97, 102, 93, 68], ⟨147, true, (10193/50000)⟩⟩, ⟨.polynomial 26, [80, 94, 8, 93, 34, 92, 58], ⟨178, true, (63137/500000)⟩⟩, ⟨.polynomial 28, [111, 10, 108, 95, 23, 92, 78], ⟨569, true, (33863/200000)⟩⟩, ⟨.polynomial 71, [107, 31, 90, 21, 105, 96, 63], ⟨257, true, (18149/125000)⟩⟩, ⟨.polynomial 72, [87, 10, 103, 20, 29, 94, 67], ⟨369, true, (191903/1000000)⟩⟩, ⟨.polynomial 73, [122, 2, 16, 114, 118, 21, 79], ⟨256, true, (48041/250000)⟩⟩, ⟨.polynomial 33, [118, 85, 27, 95, 29, 88, 63], ⟨78, true, (2843/15625)⟩⟩]
def state13 : List Endpoint := [⟨78, true, (2843/15625)⟩, ⟨256, true, (48041/250000)⟩, ⟨369, true, (191903/1000000)⟩, ⟨257, true, (18149/125000)⟩, ⟨569, true, (33863/200000)⟩, ⟨178, true, (63137/500000)⟩, ⟨147, true, (10193/50000)⟩, ⟨479, true, (70699/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [26, 5, 110, 96, 25, 38, 67], ⟨278, true, (166599/1000000)⟩⟩, ⟨.polynomial 74, [111, 87, 59, 0, 107, 39, 72], ⟨178, true, (65021/500000)⟩⟩, ⟨.polynomial 38, [12, 115, 4], ⟨39, true, (220647/500000)⟩⟩, ⟨.polynomial 39, [11, 3, 41], ⟨48, true, (1079/2500)⟩⟩, ⟨.polynomial 40, [120, 117, 8], ⟨59, true, (71063/200000)⟩⟩, ⟨.polynomial 43, [42, 8, 104], ⟨235, true, (203229/500000)⟩⟩, ⟨.polynomial 44, [19, 113, 103], ⟨123, true, (358083/1000000)⟩⟩, ⟨.polynomial 45, [10, 6, 96], ⟨258, true, (404791/1000000)⟩⟩]
def state14 : List Endpoint := [⟨258, true, (404791/1000000)⟩, ⟨123, true, (358083/1000000)⟩, ⟨235, true, (203229/500000)⟩, ⟨59, true, (71063/200000)⟩, ⟨48, true, (1079/2500)⟩, ⟨39, true, (220647/500000)⟩, ⟨178, true, (65021/500000)⟩, ⟨278, true, (166599/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [110, 20, 15], ⟨349, true, (366313/1000000)⟩⟩, ⟨.polynomial 47, [108, 21, 58], ⟨359, true, (394339/1000000)⟩⟩, ⟨.polynomial 48, [16, 48, 8], ⟨148, true, (460573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [96, 116, 124, 133, 130, 5, 1], ⟨356, true, (220433/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [97, 117, 125, 134, 12, 11, 98], ⟨678, true, (126397/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [97, 112, 57, 47, 9, 114, 106], ⟨478, true, (64499/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [97, 111, 129, 24, 131, 118, 109], ⟨456, true, (8513/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [98, 112, 130, 25, 10, 5, 105], ⟨569, true, (173701/1000000)⟩⟩]
def state15 : List Endpoint := [⟨569, true, (173701/1000000)⟩, ⟨456, true, (8513/62500)⟩, ⟨478, true, (64499/500000)⟩, ⟨678, true, (126397/1000000)⟩, ⟨356, true, (220433/500000)⟩, ⟨148, true, (460573/1000000)⟩, ⟨359, true, (394339/1000000)⟩, ⟨349, true, (366313/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨569, true, (173701/1000000)⟩, ⟨456, true, (8513/62500)⟩, ⟨478, true, (64499/500000)⟩, ⟨678, true, (126397/1000000)⟩, ⟨356, true, (220433/500000)⟩, ⟨148, true, (460573/1000000)⟩, ⟨349, true, (366313/1000000)⟩, ⟨258, true, (404791/1000000)⟩, ⟨123, true, (358083/1000000)⟩, ⟨235, true, (203229/500000)⟩, ⟨59, true, (71063/200000)⟩, ⟨39, true, (220647/500000)⟩, ⟨178, true, (65021/500000)⟩, ⟨278, true, (166599/1000000)⟩, ⟨78, true, (2843/15625)⟩, ⟨256, true, (48041/250000)⟩, ⟨369, true, (191903/1000000)⟩, ⟨257, true, (18149/125000)⟩, ⟨147, true, (10193/50000)⟩, ⟨479, true, (70699/500000)⟩, ⟨47, true, (122977/1000000)⟩, ⟨46, true, (104927/1000000)⟩, ⟨36, true, (156391/1000000)⟩, ⟨156, true, (153463/1000000)⟩, ⟨379, true, (26383/200000)⟩, ⟨139, true, (120743/500000)⟩, ⟨138, true, (132411/1000000)⟩, ⟨25, true, (245613/1000000)⟩, ⟨24, true, (186363/1000000)⟩, ⟨589, true, (11107/31250)⟩, ⟨128, true, (44149/125000)⟩, ⟨234, true, (177133/500000)⟩, ⟨79, true, (167249/500000)⟩, ⟨137, true, (105353/500000)⟩, ⟨27, true, (72747/500000)⟩, ⟨237, true, (84133/500000)⟩, ⟨127, true, (336491/1000000)⟩, ⟨179, true, (155247/1000000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨259, false, (348669/500000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨124, false, (216659/250000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨59, false, (152702029233/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (404393737/1600000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 31, 32, 35, 36, 37, 40, 42, 43, 51, 52, 53, 55, 56, 61, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 78, 96, 22, 32, 24, 37], ⟨679, true, (166537/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [62, 3, 15, 21, 11, 74, 30], ⟨579, true, (182031/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [62, 25, 98, 99, 107, 11, 10], ⟨236, true, (21979/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [63, 26, 99, 100, 31, 95, 94], ⟨246, true, (121493/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [64, 27, 100, 101, 38, 21, 40], ⟨267, true, (43163/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [65, 28, 101, 102, 107, 12, 35], ⟨268, true, (57/320)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [64, 6, 100, 103, 106, 17], ⟨36, true, (31973/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [64, 90, 97, 42, 34, 107, 105], ⟨57, true, (16039/62500)⟩⟩]
def state16 : List Endpoint := [⟨57, true, (16039/62500)⟩, ⟨36, true, (31973/200000)⟩, ⟨268, true, (57/320)⟩, ⟨267, true, (43163/250000)⟩, ⟨246, true, (121493/500000)⟩, ⟨236, true, (21979/125000)⟩, ⟨579, true, (182031/1000000)⟩, ⟨679, true, (166537/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [65, 91, 98, 43, 23, 12, 9], ⟨567, true, (93923/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [65, 89, 26, 44, 112, 2, 106], ⟨67, true, (52977/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 88, 98, 7, 99, 16, 49], ⟨469, true, (192077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 51, 99, 7, 104, 93, 37], ⟨368, true, (104049/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 31, 36, 95, 90, 52, 80], ⟨167, true, (21203/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [59, 85, 46, 93, 95, 87, 18], ⟨478, true, (66039/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [58, 26, 0, 32, 45, 22, 107], ⟨237, true, (37181/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [58, 82, 34, 1, 43, 117, 116], ⟨27, true, (147939/1000000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (147939/1000000)⟩, ⟨237, true, (37181/200000)⟩, ⟨478, true, (66039/500000)⟩, ⟨167, true, (21203/200000)⟩, ⟨368, true, (104049/1000000)⟩, ⟨469, true, (192077/1000000)⟩, ⟨67, true, (52977/500000)⟩, ⟨567, true, (93923/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [59, 83, 35, 2, 100, 42, 41], ⟨137, true, (27453/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [58, 84, 15, 87, 117, 116, 28], ⟨37, true, (219437/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 85, 16, 88, 22, 6, 34], ⟨367, true, (166197/1000000)⟩⟩, ⟨.polynomial 53, [1, 39, 102], ⟨34, true, (217707/500000)⟩⟩, ⟨.polynomial 54, [13, 114, 36], ⟨39, true, (13899/31250)⟩⟩, ⟨.polynomial 55, [42, 115, 10], ⟨49, true, (97501/250000)⟩⟩, ⟨.polynomial 76, [14, 36, 92], ⟨58, true, (66447/125000)⟩⟩, ⟨.polynomial 56, [120, 117, 23], ⟨59, true, (359701/1000000)⟩⟩]
def state18 : List Endpoint := [⟨59, true, (359701/1000000)⟩, ⟨58, true, (66447/125000)⟩, ⟨49, true, (97501/250000)⟩, ⟨39, true, (13899/31250)⟩, ⟨34, true, (217707/500000)⟩, ⟨367, true, (166197/1000000)⟩, ⟨37, true, (219437/1000000)⟩, ⟨137, true, (27453/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨59, true, (359701/1000000)⟩, ⟨58, true, (66447/125000)⟩, ⟨49, true, (97501/250000)⟩, ⟨39, true, (13899/31250)⟩, ⟨34, true, (217707/500000)⟩, ⟨367, true, (166197/1000000)⟩, ⟨137, true, (27453/125000)⟩, ⟨27, true, (147939/1000000)⟩, ⟨237, true, (37181/200000)⟩, ⟨478, true, (66039/500000)⟩, ⟨167, true, (21203/200000)⟩, ⟨67, true, (52977/500000)⟩, ⟨567, true, (93923/500000)⟩, ⟨57, true, (16039/62500)⟩, ⟨268, true, (57/320)⟩, ⟨267, true, (43163/250000)⟩, ⟨236, true, (21979/125000)⟩, ⟨579, true, (182031/1000000)⟩, ⟨679, true, (166537/1000000)⟩, ⟨569, true, (173701/1000000)⟩, ⟨456, true, (8513/62500)⟩, ⟨678, true, (126397/1000000)⟩, ⟨178, true, (65021/500000)⟩, ⟨278, true, (166599/1000000)⟩, ⟨257, true, (18149/125000)⟩, ⟨147, true, (10193/50000)⟩, ⟨379, true, (26383/200000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨259, false, (348669/500000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨124, false, (216659/250000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨59, false, (152702029233/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (404393737/1600000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 27, 36, 37, 41, 42, 48, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 57, [11, 83, 18], ⟨79, true, (365491/1000000)⟩⟩, ⟨.polynomial 58, [9, 80, 73], ⟨234, true, (74381/200000)⟩⟩, ⟨.polynomial 77, [10, 26, 71], ⟨235, true, (424097/1000000)⟩⟩, ⟨.polynomial 59, [19, 80, 70], ⟨123, true, (45229/125000)⟩⟩, ⟨.polynomial 78, [83, 27, 13], ⟨248, true, (391677/1000000)⟩⟩, ⟨.polynomial 79, [82, 20, 15], ⟨127, true, (371667/1000000)⟩⟩, ⟨.polynomial 0, [83, 20, 64], ⟨128, true, (2913/8000)⟩⟩, ⟨.polynomial 60, [76, 12, 19], ⟨356, true, (447043/1000000)⟩⟩]
def state19 : List Endpoint := [⟨356, true, (447043/1000000)⟩, ⟨128, true, (2913/8000)⟩, ⟨127, true, (371667/1000000)⟩, ⟨248, true, (391677/1000000)⟩, ⟨123, true, (45229/125000)⟩, ⟨235, true, (424097/1000000)⟩, ⟨234, true, (74381/200000)⟩, ⟨79, true, (365491/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 61, [77, 34, 25], ⟨359, true, (203473/500000)⟩⟩, ⟨.polynomial 80, [34, 18, 31], ⟨148, true, (23299/50000)⟩⟩, ⟨.polynomial 81, [22, 69, 31], ⟨568, true, (407243/1000000)⟩⟩, ⟨.polynomial 63, [105, 13, 101, 15, 62], ⟨24, true, (191503/1000000)⟩⟩, ⟨.polynomial 2, [106, 12, 102, 101, 63], ⟨25, true, (61691/250000)⟩⟩, ⟨.polynomial 64, [11, 89, 9, 91, 55], ⟨239, true, (145269/500000)⟩⟩, ⟨.polynomial 65, [102, 40, 17, 80, 66], ⟨389, true, (28799/250000)⟩⟩, ⟨.polynomial 5, [11, 86, 97, 88, 61], ⟨138, true, (134447/1000000)⟩⟩]
def state20 : List Endpoint := [⟨138, true, (134447/1000000)⟩, ⟨389, true, (28799/250000)⟩, ⟨239, true, (145269/500000)⟩, ⟨25, true, (61691/250000)⟩, ⟨24, true, (191503/1000000)⟩, ⟨568, true, (407243/1000000)⟩, ⟨148, true, (23299/50000)⟩, ⟨359, true, (203473/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 82, [3, 7, 16, 13, 70], ⟨259, true, (9037/31250)⟩⟩, ⟨.polynomial 8, [13, 77, 93, 87, 57], ⟨139, true, (243103/1000000)⟩⟩, ⟨.polynomial 18, [84, 18, 74, 107, 3, 31, 66], ⟨379, true, (136567/1000000)⟩⟩, ⟨.polynomial 66, [89, 102, 86, 19, 11, 103, 70], ⟨156, true, (157869/1000000)⟩⟩, ⟨.polynomial 83, [89, 15, 86, 101, 88, 99, 66], ⟨578, true, (23889/250000)⟩⟩, ⟨.polynomial 67, [110, 98, 13, 114, 107, 17, 61], ⟨36, true, (161289/1000000)⟩⟩, ⟨.polynomial 68, [109, 99, 42, 115, 108, 102, 62], ⟨46, true, (2099/20000)⟩⟩, ⟨.polynomial 84, [109, 16, 12, 116, 24, 100, 63], ⟨68, true, (148249/1000000)⟩⟩]
def state21 : List Endpoint := [⟨68, true, (148249/1000000)⟩, ⟨46, true, (2099/20000)⟩, ⟨36, true, (161289/1000000)⟩, ⟨578, true, (23889/250000)⟩, ⟨156, true, (157869/1000000)⟩, ⟨379, true, (136567/1000000)⟩, ⟨139, true, (243103/1000000)⟩, ⟨259, true, (9037/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 69, [12, 93, 103, 113, 31, 98, 69], ⟨47, true, (15503/125000)⟩⟩, ⟨.polynomial 70, [0, 16, 24, 99, 27, 94, 79], ⟨479, true, (151487/1000000)⟩⟩, ⟨.polynomial 24, [106, 95, 20, 100, 105, 96, 71], ⟨147, true, (104869/500000)⟩⟩, ⟨.polynomial 71, [108, 33, 91, 23, 106, 97, 64], ⟨257, true, (148597/1000000)⟩⟩, ⟨.polynomial 72, [88, 44, 104, 20, 11, 95, 68], ⟨369, true, (3211/15625)⟩⟩, ⟨.polynomial 85, [94, 95, 19, 98, 92, 35, 60], ⟨347, true, (5849/62500)⟩⟩, ⟨.polynomial 73, [124, 49, 16, 116, 120, 22, 81], ⟨256, true, (203823/1000000)⟩⟩, ⟨.polynomial 86, [102, 108, 26, 98, 113, 60, 77], ⟨168, true, (46749/500000)⟩⟩]
def state22 : List Endpoint := [⟨168, true, (46749/500000)⟩, ⟨256, true, (203823/1000000)⟩, ⟨347, true, (5849/62500)⟩, ⟨369, true, (3211/15625)⟩, ⟨257, true, (148597/1000000)⟩, ⟨147, true, (104869/500000)⟩, ⟨479, true, (151487/1000000)⟩, ⟨47, true, (15503/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 87, [92, 46, 108, 21, 15, 0, 72], ⟨689, true, (38471/200000)⟩⟩, ⟨.polynomial 33, [122, 89, 33, 99, 36, 12, 67], ⟨78, true, (190093/1000000)⟩⟩, ⟨.polynomial 34, [32, 56, 114, 100, 30, 43, 71], ⟨278, true, (87561/500000)⟩⟩, ⟨.polynomial 74, [115, 91, 63, 0, 111, 44, 76], ⟨178, true, (132973/1000000)⟩⟩, ⟨.polynomial 38, [14, 119, 7], ⟨39, true, (459793/1000000)⟩⟩, ⟨.polynomial 88, [50, 3, 16], ⟨58, true, (542273/1000000)⟩⟩, ⟨.polynomial 89, [14, 121, 5], ⟨89, true, (108401/250000)⟩⟩, ⟨.polynomial 42, [47, 118, 9], ⟨234, true, (372489/1000000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (372489/1000000)⟩, ⟨89, true, (108401/250000)⟩, ⟨58, true, (542273/1000000)⟩, ⟨39, true, (459793/1000000)⟩, ⟨178, true, (132973/1000000)⟩, ⟨278, true, (87561/500000)⟩, ⟨78, true, (190093/1000000)⟩, ⟨689, true, (38471/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨234, true, (372489/1000000)⟩, ⟨89, true, (108401/250000)⟩, ⟨58, true, (542273/1000000)⟩, ⟨39, true, (459793/1000000)⟩, ⟨178, true, (132973/1000000)⟩, ⟨278, true, (87561/500000)⟩, ⟨78, true, (190093/1000000)⟩, ⟨689, true, (38471/200000)⟩, ⟨168, true, (46749/500000)⟩, ⟨256, true, (203823/1000000)⟩, ⟨347, true, (5849/62500)⟩, ⟨369, true, (3211/15625)⟩, ⟨257, true, (148597/1000000)⟩, ⟨147, true, (104869/500000)⟩, ⟨479, true, (151487/1000000)⟩, ⟨47, true, (15503/125000)⟩, ⟨46, true, (2099/20000)⟩, ⟨36, true, (161289/1000000)⟩, ⟨578, true, (23889/250000)⟩, ⟨156, true, (157869/1000000)⟩, ⟨379, true, (136567/1000000)⟩, ⟨139, true, (243103/1000000)⟩, ⟨138, true, (134447/1000000)⟩, ⟨389, true, (28799/250000)⟩, ⟨25, true, (61691/250000)⟩, ⟨24, true, (191503/1000000)⟩, ⟨127, true, (371667/1000000)⟩, ⟨59, true, (359701/1000000)⟩, ⟨137, true, (27453/125000)⟩, ⟨27, true, (147939/1000000)⟩, ⟨237, true, (37181/200000)⟩, ⟨478, true, (66039/500000)⟩, ⟨268, true, (57/320)⟩, ⟨579, true, (182031/1000000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨259, false, (348669/500000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨124, false, (216659/250000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨59, false, (152702029233/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (404393737/1600000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 34, 40, 46, 47, 48, 49, 54, 57, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 43, [30, 12, 74], ⟨235, true, (213751/500000)⟩⟩, ⟨.polynomial 90, [84, 6, 32], ⟨248, true, (2001/5000)⟩⟩, ⟨.polynomial 45, [14, 7, 20], ⟨258, true, (16771/40000)⟩⟩, ⟨.polynomial 46, [84, 35, 11], ⟨128, true, (364623/1000000)⟩⟩, ⟨.polynomial 75, [14, 24, 18], ⟨349, true, (190819/500000)⟩⟩, ⟨.polynomial 47, [79, 25, 38], ⟨359, true, (205799/500000)⟩⟩, ⟨.polynomial 48, [19, 37, 10], ⟨148, true, (474789/1000000)⟩⟩, ⟨.polynomial 49, [38, 21, 70], ⟨489, true, (75313/200000)⟩⟩]
def state24 : List Endpoint := [⟨489, true, (75313/200000)⟩, ⟨148, true, (474789/1000000)⟩, ⟨359, true, (205799/500000)⟩, ⟨349, true, (190819/500000)⟩, ⟨128, true, (364623/1000000)⟩, ⟨258, true, (16771/40000)⟩, ⟨248, true, (2001/5000)⟩, ⟨235, true, (213751/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 51, [26, 41, 71], ⟨589, true, (370587/1000000)⟩⟩, ⟨.polynomial 91, [9], ⟨123, true, (372489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [72, 89, 97, 106, 103, 9, 4], ⟨356, true, (113839/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [73, 90, 98, 107, 17, 16, 74], ⟨678, true, (129821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [72, 84, 101, 29, 103, 90, 82], ⟨456, true, (136269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [73, 85, 102, 30, 40, 7, 78], ⟨569, true, (221/1250)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [71, 45, 20, 29, 41, 81, 5], ⟨579, true, (93401/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [71, 34, 104, 105, 113, 14, 5], ⟨236, true, (45227/250000)⟩⟩]
def state25 : List Endpoint := [⟨236, true, (45227/250000)⟩, ⟨579, true, (93401/500000)⟩, ⟨569, true, (221/1250)⟩, ⟨456, true, (136269/1000000)⟩, ⟨678, true, (129821/1000000)⟩, ⟨356, true, (113839/250000)⟩, ⟨123, true, (372489/1000000)⟩, ⟨589, true, (370587/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [72, 35, 105, 106, 45, 28, 42], ⟨267, true, (36013/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [73, 36, 106, 107, 112, 14, 13], ⟨268, true, (36367/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [72, 4, 105, 108, 111, 21], ⟨36, true, (162681/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [73, 5, 106, 109, 21, 20], ⟨68, true, (18573/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [73, 30, 103, 50, 44, 113, 111], ⟨57, true, (256841/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [74, 31, 104, 51, 30, 10, 8], ⟨567, true, (38339/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [73, 94, 103, 6, 104, 17, 57], ⟨469, true, (194271/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [68, 87, 102, 104, 109, 45, 46], ⟨368, true, (26459/250000)⟩⟩]
def state26 : List Endpoint := [⟨368, true, (26459/250000)⟩, ⟨469, true, (194271/1000000)⟩, ⟨567, true, (38339/200000)⟩, ⟨57, true, (256841/1000000)⟩, ⟨68, true, (18573/125000)⟩, ⟨36, true, (162681/1000000)⟩, ⟨268, true, (36367/200000)⟩, ⟨267, true, (36013/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [69, 88, 103, 105, 22, 17, 16], ⟨468, true, (401143/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 39, 45, 35, 97, 61, 89], ⟨167, true, (53237/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [68, 92, 54, 100, 102, 94, 19], ⟨478, true, (133589/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [67, 31, 0, 40, 27, 17, 113], ⟨237, true, (193331/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [67, 91, 42, 1, 53, 123, 122], ⟨27, true, (29823/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [68, 92, 43, 2, 106, 51, 50], ⟨137, true, (110767/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [67, 93, 15, 48, 123, 122, 33], ⟨37, true, (223619/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [68, 94, 16, 49, 20, 7, 42], ⟨367, true, (171973/1000000)⟩⟩]
def state27 : List Endpoint := [⟨367, true, (171973/1000000)⟩, ⟨37, true, (223619/1000000)⟩, ⟨137, true, (110767/500000)⟩, ⟨27, true, (29823/200000)⟩, ⟨237, true, (193331/1000000)⟩, ⟨478, true, (133589/1000000)⟩, ⟨167, true, (53237/500000)⟩, ⟨468, true, (401143/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 53, [1, 47, 42], ⟨34, true, (441227/1000000)⟩⟩, ⟨.polynomial 54, [14, 120, 44], ⟨39, true, (92237/200000)⟩⟩, ⟨.polynomial 55, [50, 121, 11], ⟨49, true, (392221/1000000)⟩⟩, ⟨.polynomial 76, [14, 41, 53], ⟨58, true, (54249/100000)⟩⟩, ⟨.polynomial 56, [126, 123, 22], ⟨59, true, (907/2500)⟩⟩, ⟨.polynomial 92, [17, 124, 44], ⟨89, true, (433939/1000000)⟩⟩, ⟨.polynomial 58, [10, 121, 48], ⟨234, true, (75983/200000)⟩⟩, ⟨.polynomial 77, [11, 51, 113], ⟨235, true, (27183/62500)⟩⟩]
def state28 : List Endpoint := [⟨235, true, (27183/62500)⟩, ⟨234, true, (75983/200000)⟩, ⟨89, true, (433939/1000000)⟩, ⟨59, true, (907/2500)⟩, ⟨58, true, (54249/100000)⟩, ⟨49, true, (392221/1000000)⟩, ⟨39, true, (92237/200000)⟩, ⟨34, true, (441227/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨235, true, (27183/62500)⟩, ⟨234, true, (75983/200000)⟩, ⟨89, true, (433939/1000000)⟩, ⟨59, true, (907/2500)⟩, ⟨58, true, (54249/100000)⟩, ⟨49, true, (392221/1000000)⟩, ⟨39, true, (92237/200000)⟩, ⟨34, true, (441227/1000000)⟩, ⟨367, true, (171973/1000000)⟩, ⟨137, true, (110767/500000)⟩, ⟨27, true, (29823/200000)⟩, ⟨237, true, (193331/1000000)⟩, ⟨478, true, (133589/1000000)⟩, ⟨167, true, (53237/500000)⟩, ⟨468, true, (401143/1000000)⟩, ⟨567, true, (38339/200000)⟩, ⟨57, true, (256841/1000000)⟩, ⟨268, true, (36367/200000)⟩, ⟨267, true, (36013/200000)⟩, ⟨236, true, (45227/250000)⟩, ⟨579, true, (93401/500000)⟩, ⟨456, true, (136269/1000000)⟩, ⟨678, true, (129821/1000000)⟩, ⟨123, true, (372489/1000000)⟩, ⟨178, true, (132973/1000000)⟩, ⟨278, true, (87561/500000)⟩, ⟨168, true, (46749/500000)⟩, ⟨147, true, (104869/500000)⟩, ⟨479, true, (151487/1000000)⟩, ⟨578, true, (23889/250000)⟩, ⟨379, true, (136567/1000000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨259, false, (348669/500000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨124, false, (216659/250000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨59, false, (152702029233/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (404393737/1600000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 24, 25, 27, 28, 30, 44, 45, 48, 53, 54, 58, 60, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 78, [80, 25, 12], ⟨248, true, (401711/1000000)⟩⟩, ⟨.polynomial 79, [79, 19, 14], ⟨127, true, (379539/1000000)⟩⟩, ⟨.polynomial 0, [80, 19, 28], ⟨128, true, (368333/1000000)⟩⟩, ⟨.polynomial 60, [74, 11, 18], ⟨356, true, (114167/250000)⟩⟩, ⟨.polynomial 61, [75, 34, 24], ⟨359, true, (416369/1000000)⟩⟩, ⟨.polynomial 80, [32, 17, 29], ⟨148, true, (4763/10000)⟩⟩, ⟨.polynomial 93, [18, 34, 66], ⟨489, true, (94519/250000)⟩⟩, ⟨.polynomial 81, [22, 36, 29], ⟨568, true, (26067/62500)⟩⟩]
def state29 : List Endpoint := [⟨568, true, (26067/62500)⟩, ⟨489, true, (94519/250000)⟩, ⟨148, true, (4763/10000)⟩, ⟨359, true, (416369/1000000)⟩, ⟨356, true, (114167/250000)⟩, ⟨128, true, (368333/1000000)⟩, ⟨127, true, (379539/1000000)⟩, ⟨248, true, (401711/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 62, [37, 28, 68], ⟨589, true, (187679/500000)⟩⟩, ⟨.polynomial 63, [104, 14, 100, 16, 64], ⟨24, true, (96861/500000)⟩⟩, ⟨.polynomial 2, [105, 13, 101, 100, 65], ⟨25, true, (123557/500000)⟩⟩, ⟨.polynomial 65, [100, 41, 17, 79, 67], ⟨389, true, (23881/200000)⟩⟩, ⟨.polynomial 5, [35, 85, 95, 86, 62], ⟨138, true, (135973/1000000)⟩⟩, ⟨.polynomial 82, [2, 8, 16, 13, 71], ⟨259, true, (74501/250000)⟩⟩, ⟨.polynomial 8, [37, 76, 91, 86, 58], ⟨139, true, (61079/250000)⟩⟩, ⟨.polynomial 18, [83, 18, 75, 105, 3, 31, 67], ⟨379, true, (69079/500000)⟩⟩]
def state30 : List Endpoint := [⟨379, true, (69079/500000)⟩, ⟨139, true, (61079/250000)⟩, ⟨259, true, (74501/250000)⟩, ⟨138, true, (135973/1000000)⟩, ⟨389, true, (23881/200000)⟩, ⟨25, true, (123557/500000)⟩, ⟨24, true, (96861/500000)⟩, ⟨589, true, (187679/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 66, [88, 100, 85, 19, 12, 101, 71], ⟨156, true, (79653/500000)⟩⟩, ⟨.polynomial 83, [88, 16, 85, 99, 87, 97, 67], ⟨578, true, (96993/1000000)⟩⟩, ⟨.polynomial 67, [108, 96, 14, 112, 105, 41, 62], ⟨36, true, (163597/1000000)⟩⟩, ⟨.polynomial 68, [107, 97, 40, 113, 106, 100, 63], ⟨46, true, (104957/1000000)⟩⟩, ⟨.polynomial 84, [107, 17, 12, 114, 24, 98, 64], ⟨68, true, (9443/62500)⟩⟩, ⟨.polynomial 69, [11, 92, 101, 111, 31, 96, 70], ⟨47, true, (7781/62500)⟩⟩, ⟨.polynomial 24, [103, 93, 20, 97, 102, 94, 71], ⟨147, true, (105527/500000)⟩⟩, ⟨.polynomial 71, [105, 32, 89, 46, 103, 95, 64], ⟨257, true, (150143/1000000)⟩⟩]
def state31 : List Endpoint := [⟨257, true, (150143/1000000)⟩, ⟨147, true, (105527/500000)⟩, ⟨47, true, (7781/62500)⟩, ⟨68, true, (9443/62500)⟩, ⟨46, true, (104957/1000000)⟩, ⟨36, true, (163597/1000000)⟩, ⟨578, true, (96993/1000000)⟩, ⟨156, true, (79653/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 94, [23, 9, 17, 47, 103, 11, 65], ⟨289, true, (10623/31250)⟩⟩, ⟨.polynomial 72, [87, 44, 102, 21, 11, 94, 69], ⟨369, true, (21037/100000)⟩⟩, ⟨.polynomial 85, [93, 94, 20, 97, 91, 35, 61], ⟨347, true, (94981/1000000)⟩⟩, ⟨.polynomial 95, [18, 5, 29, 93, 30, 39, 79], ⟨479, true, (38689/250000)⟩⟩, ⟨.polynomial 86, [101, 106, 27, 97, 111, 61, 78], ⟨168, true, (18987/200000)⟩⟩, ⟨.polynomial 96, [61, 46, 106, 43, 108, 0, 75], ⟨689, true, (24723/125000)⟩⟩, ⟨.polynomial 33, [120, 90, 33, 98, 36, 12, 68], ⟨78, true, (96853/500000)⟩⟩, ⟨.polynomial 34, [32, 55, 112, 99, 54, 43, 72], ⟨278, true, (89941/500000)⟩⟩]
def state32 : List Endpoint := [⟨278, true, (89941/500000)⟩, ⟨78, true, (96853/500000)⟩, ⟨689, true, (24723/125000)⟩, ⟨168, true, (18987/200000)⟩, ⟨479, true, (38689/250000)⟩, ⟨347, true, (94981/1000000)⟩, ⟨369, true, (21037/100000)⟩, ⟨289, true, (10623/31250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨278, true, (89941/500000)⟩, ⟨78, true, (96853/500000)⟩, ⟨689, true, (24723/125000)⟩, ⟨479, true, (38689/250000)⟩, ⟨347, true, (94981/1000000)⟩, ⟨369, true, (21037/100000)⟩, ⟨289, true, (10623/31250)⟩, ⟨257, true, (150143/1000000)⟩, ⟨147, true, (105527/500000)⟩, ⟨47, true, (7781/62500)⟩, ⟨68, true, (9443/62500)⟩, ⟨46, true, (104957/1000000)⟩, ⟨36, true, (163597/1000000)⟩, ⟨578, true, (96993/1000000)⟩, ⟨156, true, (79653/500000)⟩, ⟨379, true, (69079/500000)⟩, ⟨139, true, (61079/250000)⟩, ⟨138, true, (135973/1000000)⟩, ⟨25, true, (123557/500000)⟩, ⟨24, true, (96861/500000)⟩, ⟨127, true, (379539/1000000)⟩, ⟨59, true, (907/2500)⟩, ⟨137, true, (110767/500000)⟩, ⟨27, true, (29823/200000)⟩, ⟨237, true, (193331/1000000)⟩, ⟨478, true, (133589/1000000)⟩, ⟨57, true, (256841/1000000)⟩, ⟨579, true, (93401/500000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨259, false, (348669/500000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨59, false, (152702029233/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (404393737/1600000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 30, 35, 41, 42, 43, 44, 48, 52, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 74, [77, 56, 29, 0, 73, 25, 42], ⟨178, true, (134111/1000000)⟩⟩, ⟨.polynomial 38, [13, 81, 6], ⟨39, true, (466967/1000000)⟩⟩, ⟨.polynomial 88, [28, 3, 15], ⟨58, true, (27377/50000)⟩⟩, ⟨.polynomial 89, [13, 83, 5], ⟨89, true, (27617/62500)⟩⟩, ⟨.polynomial 42, [28, 80, 8], ⟨234, true, (5958/15625)⟩⟩, ⟨.polynomial 43, [29, 12, 72], ⟨235, true, (218237/500000)⟩⟩, ⟨.polynomial 45, [13, 6, 19], ⟨258, true, (213509/500000)⟩⟩, ⟨.polynomial 75, [11, 22, 10], ⟨349, true, (77579/200000)⟩⟩]
def state33 : List Endpoint := [⟨349, true, (77579/200000)⟩, ⟨258, true, (213509/500000)⟩, ⟨235, true, (218237/500000)⟩, ⟨234, true, (5958/15625)⟩, ⟨89, true, (27617/62500)⟩, ⟨58, true, (27377/50000)⟩, ⟨39, true, (466967/1000000)⟩, ⟨178, true, (134111/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 47, [75, 23, 35], ⟨359, true, (10449/25000)⟩⟩, ⟨.polynomial 48, [17, 34, 8], ⟨148, true, (239377/500000)⟩⟩, ⟨.polynomial 51, [23, 37, 66], ⟨589, true, (75359/200000)⟩⟩, ⟨.polynomial 91, [6], ⟨123, true, (5958/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [67, 84, 92, 101, 98, 6, 3], ⟨356, true, (460947/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [68, 85, 93, 102, 10, 6, 2], ⟨568, true, (84439/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [67, 79, 96, 26, 98, 85, 77], ⟨456, true, (68149/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [68, 80, 97, 27, 36, 6, 73], ⟨569, true, (89077/500000)⟩⟩]
def state34 : List Endpoint := [⟨569, true, (89077/500000)⟩, ⟨456, true, (68149/500000)⟩, ⟨568, true, (84439/200000)⟩, ⟨356, true, (460947/1000000)⟩, ⟨123, true, (5958/15625)⟩, ⟨589, true, (75359/200000)⟩, ⟨148, true, (239377/500000)⟩, ⟨359, true, (10449/25000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [66, 41, 17, 25, 37, 76, 5], ⟨579, true, (189119/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [66, 31, 99, 100, 108, 11, 5], ⟨236, true, (5733/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [67, 32, 100, 101, 41, 25, 38], ⟨267, true, (182253/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [66, 3, 99, 102, 105, 17], ⟨36, true, (81887/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [67, 4, 100, 103, 108, 13, 26], ⟨268, true, (184603/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [67, 25, 97, 45, 39, 107, 105], ⟨57, true, (257019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [66, 87, 96, 4, 97, 14, 51], ⟨469, true, (195167/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 26, 38, 27, 88, 53, 80], ⟨167, true, (106631/1000000)⟩⟩]
def state35 : List Endpoint := [⟨167, true, (106631/1000000)⟩, ⟨469, true, (195167/1000000)⟩, ⟨57, true, (257019/1000000)⟩, ⟨268, true, (184603/1000000)⟩, ⟨36, true, (81887/500000)⟩, ⟨267, true, (182253/1000000)⟩, ⟨236, true, (5733/31250)⟩, ⟨579, true, (189119/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [60, 83, 46, 91, 93, 85, 14], ⟨478, true, (134011/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [59, 24, 0, 33, 20, 13, 104], ⟨237, true, (12319/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [59, 82, 29, 1, 45, 114, 113], ⟨27, true, (74779/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [60, 83, 30, 2, 97, 44, 43], ⟨137, true, (55711/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [59, 84, 11, 41, 114, 113, 26], ⟨37, true, (225543/1000000)⟩⟩, ⟨.polynomial 53, [0, 38, 33], ⟨34, true, (22251/50000)⟩⟩, ⟨.polynomial 54, [10, 110, 35], ⟨39, true, (58393/125000)⟩⟩, ⟨.polynomial 55, [42, 111, 8], ⟨49, true, (98281/250000)⟩⟩]
def state36 : List Endpoint := [⟨49, true, (98281/250000)⟩, ⟨39, true, (58393/125000)⟩, ⟨34, true, (22251/50000)⟩, ⟨37, true, (225543/1000000)⟩, ⟨137, true, (55711/250000)⟩, ⟨27, true, (74779/500000)⟩, ⟨237, true, (12319/62500)⟩, ⟨478, true, (134011/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 56, [115, 112, 16], ⟨59, true, (182077/500000)⟩⟩, ⟨.polynomial 58, [7, 109, 37], ⟨234, true, (77017/200000)⟩⟩, ⟨.polynomial 77, [8, 41, 101], ⟨235, true, (440247/1000000)⟩⟩, ⟨.polynomial 78, [111, 35, 10], ⟨248, true, (406893/1000000)⟩⟩, ⟨.polynomial 79, [110, 17, 12], ⟨127, true, (95471/250000)⟩⟩, ⟨.polynomial 61, [104, 52, 20], ⟨359, true, (420277/1000000)⟩⟩, ⟨.polynomial 80, [46, 13, 37], ⟨148, true, (59897/125000)⟩⟩, ⟨.polynomial 93, [14, 42, 95], ⟨489, true, (381767/1000000)⟩⟩]
def state37 : List Endpoint := [⟨489, true, (381767/1000000)⟩, ⟨148, true, (59897/125000)⟩, ⟨359, true, (420277/1000000)⟩, ⟨127, true, (95471/250000)⟩, ⟨248, true, (406893/1000000)⟩, ⟨235, true, (440247/1000000)⟩, ⟨234, true, (77017/200000)⟩, ⟨59, true, (182077/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨489, true, (381767/1000000)⟩, ⟨148, true, (59897/125000)⟩, ⟨359, true, (420277/1000000)⟩, ⟨127, true, (95471/250000)⟩, ⟨248, true, (406893/1000000)⟩, ⟨235, true, (440247/1000000)⟩, ⟨234, true, (77017/200000)⟩, ⟨59, true, (182077/500000)⟩, ⟨49, true, (98281/250000)⟩, ⟨39, true, (58393/125000)⟩, ⟨34, true, (22251/50000)⟩, ⟨137, true, (55711/250000)⟩, ⟨27, true, (74779/500000)⟩, ⟨237, true, (12319/62500)⟩, ⟨478, true, (134011/1000000)⟩, ⟨57, true, (257019/1000000)⟩, ⟨268, true, (184603/1000000)⟩, ⟨236, true, (5733/31250)⟩, ⟨579, true, (189119/1000000)⟩, ⟨456, true, (68149/500000)⟩, ⟨568, true, (84439/200000)⟩, ⟨356, true, (460947/1000000)⟩, ⟨123, true, (5958/15625)⟩, ⟨258, true, (213509/500000)⟩, ⟨89, true, (27617/62500)⟩, ⟨178, true, (134111/1000000)⟩, ⟨289, true, (10623/31250)⟩, ⟨578, true, (96993/1000000)⟩, ⟨379, true, (69079/500000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨259, false, (348669/500000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨59, false, (152702029233/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (404393737/1600000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 22, 23, 25, 26, 27, 28, 33, 36, 39, 46, 53, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 62, [27, 18, 57], ⟨589, true, (47389/125000)⟩⟩, ⟨.polynomial 63, [93, 9, 89, 11, 53], ⟨24, true, (195109/1000000)⟩⟩, ⟨.polynomial 2, [94, 9, 90, 89, 54], ⟨25, true, (247267/1000000)⟩⟩, ⟨.polynomial 65, [89, 31, 12, 68, 56], ⟨389, true, (120913/1000000)⟩⟩, ⟨.polynomial 97, [26, 69, 84, 15, 48], ⟨138, true, (137469/1000000)⟩⟩, ⟨.polynomial 82, [2, 7, 12, 10, 60], ⟨259, true, (302069/1000000)⟩⟩, ⟨.polynomial 8, [28, 65, 80, 75, 48], ⟨139, true, (6133/25000)⟩⟩, ⟨.polynomial 18, [72, 14, 64, 94, 3, 22, 56], ⟨379, true, (138769/1000000)⟩⟩]
def state38 : List Endpoint := [⟨379, true, (138769/1000000)⟩, ⟨139, true, (6133/25000)⟩, ⟨259, true, (302069/1000000)⟩, ⟨138, true, (137469/1000000)⟩, ⟨389, true, (120913/1000000)⟩, ⟨25, true, (247267/1000000)⟩, ⟨24, true, (195109/1000000)⟩, ⟨589, true, (47389/125000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 98, [31, 89, 7, 98, 34, 92, 49], ⟨68, true, (38211/250000)⟩⟩, ⟨.polynomial 66, [78, 90, 75, 16, 30, 91, 61], ⟨156, true, (79971/500000)⟩⟩, ⟨.polynomial 83, [78, 14, 75, 89, 77, 87, 57], ⟨578, true, (19547/200000)⟩⟩, ⟨.polynomial 67, [98, 86, 32, 102, 95, 33, 53], ⟨36, true, (5159/31250)⟩⟩, ⟨.polynomial 68, [97, 87, 31, 103, 96, 90, 54], ⟨46, true, (328/3125)⟩⟩, ⟨.polynomial 69, [11, 81, 90, 100, 25, 85, 59], ⟨47, true, (62371/500000)⟩⟩, ⟨.polynomial 24, [92, 82, 17, 86, 91, 83, 60], ⟨147, true, (105723/500000)⟩⟩, ⟨.polynomial 71, [94, 26, 78, 37, 92, 84, 54], ⟨257, true, (75683/500000)⟩⟩]
def state39 : List Endpoint := [⟨257, true, (75683/500000)⟩, ⟨147, true, (105723/500000)⟩, ⟨47, true, (62371/500000)⟩, ⟨46, true, (328/3125)⟩, ⟨36, true, (5159/31250)⟩, ⟨578, true, (19547/200000)⟩, ⟨156, true, (79971/500000)⟩, ⟨68, true, (38211/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 94, [20, 9, 16, 38, 92, 11, 55], ⟨289, true, (21753/62500)⟩⟩, ⟨.polynomial 72, [76, 34, 91, 38, 11, 83, 59], ⟨369, true, (212583/1000000)⟩⟩, ⟨.polynomial 85, [82, 83, 19, 86, 80, 29, 51], ⟨347, true, (4773/50000)⟩⟩, ⟨.polynomial 95, [18, 5, 43, 82, 26, 33, 68], ⟨479, true, (7831/50000)⟩⟩, ⟨.polynomial 86, [90, 95, 24, 86, 100, 51, 67], ⟨168, true, (95677/1000000)⟩⟩, ⟨.polynomial 87, [80, 37, 95, 41, 15, 0, 63], ⟨689, true, (8019/40000)⟩⟩, ⟨.polynomial 33, [109, 79, 29, 87, 31, 11, 58], ⟨78, true, (48803/250000)⟩⟩, ⟨.polynomial 34, [29, 48, 101, 88, 45, 37, 62], ⟨278, true, (182727/1000000)⟩⟩]
def state40 : List Endpoint := [⟨278, true, (182727/1000000)⟩, ⟨78, true, (48803/250000)⟩, ⟨689, true, (8019/40000)⟩, ⟨168, true, (95677/1000000)⟩, ⟨479, true, (7831/50000)⟩, ⟨347, true, (4773/50000)⟩, ⟨369, true, (212583/1000000)⟩, ⟨289, true, (21753/62500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 74, [102, 81, 54, 0, 98, 38, 67], ⟨178, true, (134633/1000000)⟩⟩, ⟨.polynomial 38, [13, 106, 7], ⟨39, true, (470671/1000000)⟩⟩, ⟨.polynomial 88, [41, 3, 15], ⟨58, true, (274983/500000)⟩⟩, ⟨.polynomial 89, [18, 108, 5], ⟨89, true, (446319/1000000)⟩⟩, ⟨.polynomial 42, [41, 105, 9], ⟨234, true, (96391/250000)⟩⟩, ⟨.polynomial 43, [42, 13, 97], ⟨235, true, (44147/100000)⟩⟩, ⟨.polynomial 45, [14, 6, 19], ⟨258, true, (107957/250000)⟩⟩, ⟨.polynomial 75, [12, 23, 11], ⟨349, true, (390849/1000000)⟩⟩]
def state41 : List Endpoint := [⟨349, true, (390849/1000000)⟩, ⟨258, true, (107957/250000)⟩, ⟨235, true, (44147/100000)⟩, ⟨234, true, (96391/250000)⟩, ⟨89, true, (446319/1000000)⟩, ⟨58, true, (274983/500000)⟩, ⟨39, true, (470671/1000000)⟩, ⟨178, true, (134633/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 47, [100, 24, 50], ⟨359, true, (52611/125000)⟩⟩, ⟨.polynomial 48, [18, 47, 8], ⟨148, true, (48009/100000)⟩⟩, ⟨.polynomial 51, [23, 52, 91], ⟨589, true, (189927/500000)⟩⟩, ⟨.polynomial 91, [6], ⟨123, true, (96391/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [92, 109, 117, 126, 123, 6, 3], ⟨356, true, (463699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [93, 110, 118, 127, 10, 6, 2], ⟨568, true, (425483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [92, 104, 121, 26, 123, 110, 102], ⟨456, true, (136317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [93, 105, 122, 27, 46, 6, 98], ⟨569, true, (178767/1000000)⟩⟩]
def state42 : List Endpoint := [⟨569, true, (178767/1000000)⟩, ⟨456, true, (136317/1000000)⟩, ⟨568, true, (425483/1000000)⟩, ⟨356, true, (463699/1000000)⟩, ⟨123, true, (96391/250000)⟩, ⟨589, true, (189927/500000)⟩, ⟨148, true, (48009/100000)⟩, ⟨359, true, (52611/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨569, true, (178767/1000000)⟩, ⟨456, true, (136317/1000000)⟩, ⟨568, true, (425483/1000000)⟩, ⟨356, true, (463699/1000000)⟩, ⟨123, true, (96391/250000)⟩, ⟨589, true, (189927/500000)⟩, ⟨148, true, (48009/100000)⟩, ⟨349, true, (390849/1000000)⟩, ⟨258, true, (107957/250000)⟩, ⟨235, true, (44147/100000)⟩, ⟨234, true, (96391/250000)⟩, ⟨89, true, (446319/1000000)⟩, ⟨39, true, (470671/1000000)⟩, ⟨178, true, (134633/1000000)⟩, ⟨278, true, (182727/1000000)⟩, ⟨78, true, (48803/250000)⟩, ⟨479, true, (7831/50000)⟩, ⟨347, true, (4773/50000)⟩, ⟨289, true, (21753/62500)⟩, ⟨257, true, (75683/500000)⟩, ⟨147, true, (105723/500000)⟩, ⟨47, true, (62371/500000)⟩, ⟨46, true, (328/3125)⟩, ⟨578, true, (19547/200000)⟩, ⟨156, true, (79971/500000)⟩, ⟨379, true, (138769/1000000)⟩, ⟨139, true, (6133/25000)⟩, ⟨138, true, (137469/1000000)⟩, ⟨25, true, (247267/1000000)⟩, ⟨24, true, (195109/1000000)⟩, ⟨127, true, (95471/250000)⟩, ⟨59, true, (182077/500000)⟩, ⟨137, true, (55711/250000)⟩, ⟨27, true, (74779/500000)⟩, ⟨237, true, (12319/62500)⟩, ⟨478, true, (134011/1000000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨259, false, (348669/500000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨59, false, (152702029233/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (404393737/1600000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 23, 24, 25, 26, 27, 29, 30, 32, 33, 35, 37, 38, 43, 47, 51, 52, 53, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [58, 35, 15, 21, 31, 68, 5], ⟨579, true, (1521/8000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [58, 25, 91, 92, 100, 10, 5], ⟨236, true, (9239/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [59, 26, 92, 93, 35, 21, 32], ⟨267, true, (4577/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [58, 3, 91, 94, 99, 11, 21], ⟨268, true, (186571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [58, 21, 88, 38, 32, 98, 96], ⟨57, true, (51417/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [57, 78, 87, 3, 88, 12, 42], ⟨469, true, (19559/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 22, 31, 23, 79, 44, 71], ⟨167, true, (106691/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [51, 74, 39, 82, 84, 76, 13], ⟨478, true, (134153/1000000)⟩⟩]
def state43 : List Endpoint := [⟨478, true, (134153/1000000)⟩, ⟨167, true, (106691/1000000)⟩, ⟨469, true, (19559/100000)⟩, ⟨57, true, (51417/200000)⟩, ⟨268, true, (186571/1000000)⟩, ⟨267, true, (4577/25000)⟩, ⟨236, true, (9239/50000)⟩, ⟨579, true, (1521/8000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [50, 21, 0, 28, 18, 12, 95], ⟨237, true, (198901/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [50, 73, 25, 1, 38, 105, 104], ⟨27, true, (749/5000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [51, 74, 26, 2, 88, 37, 36], ⟨137, true, (56011/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [50, 75, 10, 34, 105, 104, 23], ⟨37, true, (4531/20000)⟩⟩, ⟨.polynomial 53, [0, 33, 29], ⟨34, true, (13961/31250)⟩⟩, ⟨.polynomial 55, [35, 101, 7], ⟨49, true, (7871/20000)⟩⟩, ⟨.polynomial 56, [105, 102, 14], ⟨59, true, (364767/1000000)⟩⟩, ⟨.polynomial 58, [6, 99, 32], ⟨234, true, (387361/1000000)⟩⟩]
def state44 : List Endpoint := [⟨234, true, (387361/1000000)⟩, ⟨59, true, (364767/1000000)⟩, ⟨49, true, (7871/20000)⟩, ⟨34, true, (13961/31250)⟩, ⟨37, true, (4531/20000)⟩, ⟨137, true, (56011/250000)⟩, ⟨27, true, (749/5000)⟩, ⟨237, true, (198901/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 77, [7, 35, 91], ⟨235, true, (443267/1000000)⟩⟩, ⟨.polynomial 78, [101, 31, 9], ⟨248, true, (10247/25000)⟩⟩, ⟨.polynomial 79, [100, 15, 11], ⟨127, true, (382771/1000000)⟩⟩, ⟨.polynomial 61, [94, 44, 18], ⟨359, true, (210947/500000)⟩⟩, ⟨.polynomial 80, [40, 12, 33], ⟨148, true, (60029/125000)⟩⟩, ⟨.polynomial 93, [13, 37, 85], ⟨489, true, (383773/1000000)⟩⟩, ⟨.polynomial 62, [45, 21, 86], ⟨589, true, (19043/50000)⟩⟩, ⟨.polynomial 63, [122, 9, 118, 10, 82], ⟨24, true, (6117/31250)⟩⟩]
def state45 : List Endpoint := [⟨24, true, (6117/31250)⟩, ⟨589, true, (19043/50000)⟩, ⟨489, true, (383773/1000000)⟩, ⟨148, true, (60029/125000)⟩, ⟨359, true, (210947/500000)⟩, ⟨127, true, (382771/1000000)⟩, ⟨248, true, (10247/25000)⟩, ⟨235, true, (443267/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨24, true, (6117/31250)⟩, ⟨589, true, (19043/50000)⟩, ⟨489, true, (383773/1000000)⟩, ⟨148, true, (60029/125000)⟩, ⟨359, true, (210947/500000)⟩, ⟨127, true, (382771/1000000)⟩, ⟨248, true, (10247/25000)⟩, ⟨235, true, (443267/1000000)⟩, ⟨234, true, (387361/1000000)⟩, ⟨59, true, (364767/1000000)⟩, ⟨137, true, (56011/250000)⟩, ⟨27, true, (749/5000)⟩, ⟨237, true, (198901/1000000)⟩, ⟨478, true, (134153/1000000)⟩, ⟨57, true, (51417/200000)⟩, ⟨268, true, (186571/1000000)⟩, ⟨236, true, (9239/50000)⟩, ⟨579, true, (1521/8000)⟩, ⟨456, true, (136317/1000000)⟩, ⟨568, true, (425483/1000000)⟩, ⟨356, true, (463699/1000000)⟩, ⟨123, true, (96391/250000)⟩, ⟨258, true, (107957/250000)⟩, ⟨89, true, (446319/1000000)⟩, ⟨39, true, (470671/1000000)⟩, ⟨178, true, (134633/1000000)⟩, ⟨289, true, (21753/62500)⟩, ⟨379, true, (138769/1000000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨259, false, (348669/500000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨59, false, (152702029233/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (404393737/1600000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 19, 20, 22, 23, 25, 26, 27, 28, 32, 35, 36, 37, 42, 49, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 2, [91, 9, 87, 86, 51], ⟨25, true, (30917/125000)⟩⟩, ⟨.polynomial 65, [86, 28, 25, 65, 53], ⟨389, true, (6087/50000)⟩⟩, ⟨.polynomial 97, [23, 66, 81, 12, 45], ⟨138, true, (138709/1000000)⟩⟩, ⟨.polynomial 82, [2, 7, 12, 10, 57], ⟨259, true, (304127/1000000)⟩⟩, ⟨.polynomial 8, [25, 62, 77, 72, 45], ⟨139, true, (245803/1000000)⟩⟩, ⟨.polynomial 18, [69, 14, 61, 91, 3, 19, 53], ⟨379, true, (69543/500000)⟩⟩, ⟨.polynomial 98, [28, 86, 7, 95, 32, 89, 46], ⟨68, true, (387/2500)⟩⟩, ⟨.polynomial 66, [75, 87, 72, 16, 27, 88, 58], ⟨156, true, (80161/500000)⟩⟩]
def state46 : List Endpoint := [⟨156, true, (80161/500000)⟩, ⟨68, true, (387/2500)⟩, ⟨379, true, (69543/500000)⟩, ⟨139, true, (245803/1000000)⟩, ⟨259, true, (304127/1000000)⟩, ⟨138, true, (138709/1000000)⟩, ⟨389, true, (6087/50000)⟩, ⟨25, true, (30917/125000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 83, [75, 14, 72, 86, 74, 84, 54], ⟨578, true, (98163/1000000)⟩⟩, ⟨.polynomial 67, [95, 83, 29, 99, 92, 30, 50], ⟨36, true, (41471/250000)⟩⟩, ⟨.polynomial 68, [94, 84, 28, 100, 93, 87, 51], ⟨46, true, (104963/1000000)⟩⟩, ⟨.polynomial 69, [11, 78, 87, 97, 22, 82, 56], ⟨47, true, (124861/1000000)⟩⟩, ⟨.polynomial 24, [89, 79, 17, 83, 88, 80, 57], ⟨147, true, (105797/500000)⟩⟩, ⟨.polynomial 71, [91, 23, 75, 34, 89, 81, 51], ⟨257, true, (6083/40000)⟩⟩, ⟨.polynomial 94, [20, 9, 16, 35, 89, 11, 52], ⟨289, true, (352473/1000000)⟩⟩, ⟨.polynomial 72, [73, 31, 88, 35, 11, 80, 56], ⟨369, true, (213907/1000000)⟩⟩]
def state47 : List Endpoint := [⟨369, true, (213907/1000000)⟩, ⟨289, true, (352473/1000000)⟩, ⟨257, true, (6083/40000)⟩, ⟨147, true, (105797/500000)⟩, ⟨47, true, (124861/1000000)⟩, ⟨46, true, (104963/1000000)⟩, ⟨36, true, (41471/250000)⟩, ⟨578, true, (98163/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 85, [79, 80, 19, 83, 77, 26, 48], ⟨347, true, (95717/1000000)⟩⟩, ⟨.polynomial 95, [18, 5, 40, 79, 26, 30, 65], ⟨479, true, (78773/500000)⟩⟩, ⟨.polynomial 86, [87, 92, 24, 83, 97, 48, 64], ⟨168, true, (19221/200000)⟩⟩, ⟨.polynomial 87, [77, 34, 92, 38, 15, 0, 60], ⟨689, true, (101111/500000)⟩⟩, ⟨.polynomial 33, [106, 76, 29, 84, 44, 11, 55], ⟨78, true, (196077/1000000)⟩⟩, ⟨.polynomial 34, [29, 46, 98, 85, 42, 34, 59], ⟨278, true, (184033/1000000)⟩⟩, ⟨.polynomial 74, [99, 78, 51, 0, 95, 35, 64], ⟨178, true, (16857/125000)⟩⟩, ⟨.polynomial 38, [13, 103, 7], ⟨39, true, (472791/1000000)⟩⟩]
def state48 : List Endpoint := [⟨39, true, (472791/1000000)⟩, ⟨178, true, (16857/125000)⟩, ⟨278, true, (184033/1000000)⟩, ⟨78, true, (196077/1000000)⟩, ⟨689, true, (101111/500000)⟩, ⟨168, true, (19221/200000)⟩, ⟨479, true, (78773/500000)⟩, ⟨347, true, (95717/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 88, [38, 3, 15], ⟨58, true, (22053/40000)⟩⟩, ⟨.polynomial 89, [18, 105, 5], ⟨89, true, (225011/500000)⟩⟩, ⟨.polynomial 42, [38, 102, 9], ⟨234, true, (193809/500000)⟩⟩, ⟨.polynomial 43, [39, 13, 94], ⟨235, true, (55497/125000)⟩⟩, ⟨.polynomial 45, [14, 6, 19], ⟨258, true, (434271/1000000)⟩⟩, ⟨.polynomial 75, [12, 23, 11], ⟨349, true, (392349/1000000)⟩⟩, ⟨.polynomial 47, [97, 24, 47], ⟨359, true, (422211/1000000)⟩⟩, ⟨.polynomial 48, [18, 44, 8], ⟨148, true, (480603/1000000)⟩⟩]
def state49 : List Endpoint := [⟨148, true, (480603/1000000)⟩, ⟨359, true, (422211/1000000)⟩, ⟨349, true, (392349/1000000)⟩, ⟨258, true, (434271/1000000)⟩, ⟨235, true, (55497/125000)⟩, ⟨234, true, (193809/500000)⟩, ⟨89, true, (225011/500000)⟩, ⟨58, true, (22053/40000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 51, [23, 49, 88], ⟨589, true, (47661/125000)⟩⟩, ⟨.polynomial 91, [6], ⟨123, true, (193809/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [89, 106, 114, 123, 120, 6, 3], ⟨356, true, (464993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [90, 107, 115, 124, 10, 6, 2], ⟨568, true, (427109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [89, 101, 118, 26, 120, 107, 99], ⟨456, true, (136327/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [90, 102, 119, 27, 46, 6, 95], ⟨569, true, (35809/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [88, 51, 17, 26, 47, 98, 5], ⟨579, true, (95287/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [88, 31, 121, 122, 130, 11, 5], ⟨236, true, (185433/1000000)⟩⟩]
def state50 : List Endpoint := [⟨236, true, (185433/1000000)⟩, ⟨579, true, (95287/500000)⟩, ⟨569, true, (35809/200000)⟩, ⟨456, true, (136327/1000000)⟩, ⟨568, true, (427109/1000000)⟩, ⟨356, true, (464993/1000000)⟩, ⟨123, true, (193809/500000)⟩, ⟨589, true, (47661/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨236, true, (185433/1000000)⟩, ⟨579, true, (95287/500000)⟩, ⟨569, true, (35809/200000)⟩, ⟨456, true, (136327/1000000)⟩, ⟨568, true, (427109/1000000)⟩, ⟨356, true, (464993/1000000)⟩, ⟨123, true, (193809/500000)⟩, ⟨148, true, (480603/1000000)⟩, ⟨349, true, (392349/1000000)⟩, ⟨258, true, (434271/1000000)⟩, ⟨234, true, (193809/500000)⟩, ⟨89, true, (225011/500000)⟩, ⟨39, true, (472791/1000000)⟩, ⟨178, true, (16857/125000)⟩, ⟨278, true, (184033/1000000)⟩, ⟨479, true, (78773/500000)⟩, ⟨347, true, (95717/1000000)⟩, ⟨369, true, (213907/1000000)⟩, ⟨289, true, (352473/1000000)⟩, ⟨257, true, (6083/40000)⟩, ⟨147, true, (105797/500000)⟩, ⟨47, true, (124861/1000000)⟩, ⟨46, true, (104963/1000000)⟩, ⟨578, true, (98163/1000000)⟩, ⟨156, true, (80161/500000)⟩, ⟨379, true, (69543/500000)⟩, ⟨139, true, (245803/1000000)⟩, ⟨138, true, (138709/1000000)⟩, ⟨389, true, (6087/50000)⟩, ⟨25, true, (30917/125000)⟩, ⟨24, true, (6117/31250)⟩, ⟨127, true, (382771/1000000)⟩, ⟨137, true, (56011/250000)⟩, ⟨27, true, (749/5000)⟩, ⟨237, true, (198901/1000000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨259, false, (348669/500000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨59, false, (152702029233/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (404393737/1600000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 37, 38, 39, 40, 45, 50, 51, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [56, 24, 89, 90, 33, 19, 31], ⟨267, true, (183481/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [55, 3, 88, 91, 96, 10, 19], ⟨268, true, (187617/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [55, 18, 85, 36, 31, 95, 93], ⟨57, true, (128559/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [54, 75, 84, 3, 85, 11, 39], ⟨469, true, (39161/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [50, 68, 83, 85, 90, 31, 32], ⟨368, true, (6751/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 20, 30, 21, 77, 42, 69], ⟨167, true, (53361/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 72, 38, 80, 82, 74, 13], ⟨478, true, (134207/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [48, 20, 0, 27, 17, 13, 93], ⟨237, true, (99877/500000)⟩⟩]
def state51 : List Endpoint := [⟨237, true, (99877/500000)⟩, ⟨478, true, (134207/1000000)⟩, ⟨167, true, (53361/500000)⟩, ⟨368, true, (6751/62500)⟩, ⟨469, true, (39161/200000)⟩, ⟨57, true, (128559/500000)⟩, ⟨268, true, (187617/1000000)⟩, ⟨267, true, (183481/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [48, 71, 23, 1, 38, 103, 102], ⟨27, true, (37477/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [49, 72, 24, 2, 86, 36, 35], ⟨137, true, (224953/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [48, 73, 11, 33, 103, 102, 22], ⟨37, true, (56783/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [49, 74, 12, 34, 16, 6, 28], ⟨367, true, (88307/500000)⟩⟩, ⟨.polynomial 53, [1, 33, 28], ⟨34, true, (44771/100000)⟩⟩, ⟨.polynomial 55, [35, 100, 9], ⟨49, true, (49221/125000)⟩⟩, ⟨.polynomial 56, [104, 101, 16], ⟨59, true, (73009/200000)⟩⟩, ⟨.polynomial 58, [7, 98, 31], ⟨234, true, (388471/1000000)⟩⟩]
def state52 : List Endpoint := [⟨234, true, (388471/1000000)⟩, ⟨59, true, (73009/200000)⟩, ⟨49, true, (49221/125000)⟩, ⟨34, true, (44771/100000)⟩, ⟨367, true, (88307/500000)⟩, ⟨37, true, (56783/250000)⟩, ⟨137, true, (224953/1000000)⟩, ⟨27, true, (37477/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 77, [8, 35, 90], ⟨235, true, (444829/1000000)⟩⟩, ⟨.polynomial 78, [100, 31, 10], ⟨248, true, (10281/25000)⟩⟩, ⟨.polynomial 79, [99, 17, 12], ⟨127, true, (383203/1000000)⟩⟩, ⟨.polynomial 61, [93, 44, 20], ⟨359, true, (21133/50000)⟩⟩, ⟨.polynomial 80, [40, 13, 33], ⟨148, true, (480657/1000000)⟩⟩, ⟨.polynomial 93, [14, 36, 84], ⟨489, true, (384753/1000000)⟩⟩, ⟨.polynomial 62, [45, 23, 85], ⟨589, true, (381737/1000000)⟩⟩, ⟨.polynomial 63, [121, 9, 117, 10, 81], ⟨24, true, (196093/1000000)⟩⟩]
def state53 : List Endpoint := [⟨24, true, (196093/1000000)⟩, ⟨589, true, (381737/1000000)⟩, ⟨489, true, (384753/1000000)⟩, ⟨148, true, (480657/1000000)⟩, ⟨359, true, (21133/50000)⟩, ⟨127, true, (383203/1000000)⟩, ⟨248, true, (10281/25000)⟩, ⟨235, true, (444829/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 2, [122, 9, 118, 117, 82], ⟨25, true, (30921/125000)⟩⟩, ⟨.polynomial 65, [117, 50, 37, 96, 84], ⟨389, true, (61113/500000)⟩⟩, ⟨.polynomial 99, [9, 52, 32, 6, 69], ⟨239, true, (7807/25000)⟩⟩, ⟨.polynomial 97, [33, 98, 113, 17, 77], ⟨138, true, (139383/1000000)⟩⟩, ⟨.polynomial 82, [3, 8, 13, 11, 89], ⟨259, true, (4768/15625)⟩⟩, ⟨.polynomial 8, [35, 94, 109, 104, 77], ⟨139, true, (246037/1000000)⟩⟩, ⟨.polynomial 18, [101, 15, 93, 123, 4, 27, 85], ⟨379, true, (69631/500000)⟩⟩, ⟨.polynomial 98, [40, 118, 8, 127, 49, 121, 78], ⟨68, true, (155833/1000000)⟩⟩]
def state54 : List Endpoint := [⟨68, true, (155833/1000000)⟩, ⟨379, true, (69631/500000)⟩, ⟨139, true, (246037/1000000)⟩, ⟨259, true, (4768/15625)⟩, ⟨138, true, (139383/1000000)⟩, ⟨239, true, (7807/25000)⟩, ⟨389, true, (61113/500000)⟩, ⟨25, true, (30921/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨68, true, (155833/1000000)⟩, ⟨379, true, (69631/500000)⟩, ⟨139, true, (246037/1000000)⟩, ⟨259, true, (4768/15625)⟩, ⟨138, true, (139383/1000000)⟩, ⟨239, true, (7807/25000)⟩, ⟨389, true, (61113/500000)⟩, ⟨25, true, (30921/125000)⟩, ⟨24, true, (196093/1000000)⟩, ⟨589, true, (381737/1000000)⟩, ⟨489, true, (384753/1000000)⟩, ⟨148, true, (480657/1000000)⟩, ⟨127, true, (383203/1000000)⟩, ⟨248, true, (10281/25000)⟩, ⟨234, true, (388471/1000000)⟩, ⟨59, true, (73009/200000)⟩, ⟨367, true, (88307/500000)⟩, ⟨137, true, (224953/1000000)⟩, ⟨27, true, (37477/250000)⟩, ⟨237, true, (99877/500000)⟩, ⟨478, true, (134207/1000000)⟩, ⟨57, true, (128559/500000)⟩, ⟨268, true, (187617/1000000)⟩, ⟨236, true, (185433/1000000)⟩, ⟨579, true, (95287/500000)⟩, ⟨569, true, (35809/200000)⟩, ⟨456, true, (136327/1000000)⟩, ⟨568, true, (427109/1000000)⟩, ⟨356, true, (464993/1000000)⟩, ⟨123, true, (193809/500000)⟩, ⟨89, true, (225011/500000)⟩, ⟨39, true, (472791/1000000)⟩, ⟨178, true, (16857/125000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨259, false, (348669/500000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨59, false, (152702029233/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 20, 22, 23, 24, 25, 29, 30, 32, 33, 34, 35, 36, 37, 38, 43, 44, 45, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 66, [72, 84, 69, 15, 28, 85, 56], ⟨156, true, (160499/1000000)⟩⟩, ⟨.polynomial 83, [72, 14, 69, 83, 71, 81, 52], ⟨578, true, (49179/500000)⟩⟩, ⟨.polynomial 67, [92, 80, 30, 96, 89, 31, 48], ⟨36, true, (33253/200000)⟩⟩, ⟨.polynomial 68, [91, 81, 29, 97, 90, 84, 49], ⟨46, true, (26241/250000)⟩⟩, ⟨.polynomial 69, [12, 75, 84, 94, 22, 79, 54], ⟨47, true, (124923/1000000)⟩⟩, ⟨.polynomial 24, [86, 76, 17, 80, 85, 77, 55], ⟨147, true, (105833/500000)⟩⟩, ⟨.polynomial 71, [88, 23, 72, 35, 86, 78, 49], ⟨257, true, (152487/1000000)⟩⟩, ⟨.polynomial 94, [20, 9, 17, 36, 86, 11, 50], ⟨289, true, (88659/250000)⟩⟩]
def state55 : List Endpoint := [⟨289, true, (88659/250000)⟩, ⟨257, true, (152487/1000000)⟩, ⟨147, true, (105833/500000)⟩, ⟨47, true, (124923/1000000)⟩, ⟨46, true, (26241/250000)⟩, ⟨36, true, (33253/200000)⟩, ⟨578, true, (49179/500000)⟩, ⟨156, true, (160499/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 72, [71, 31, 85, 36, 11, 77, 54], ⟨369, true, (10727/50000)⟩⟩, ⟨.polynomial 85, [76, 77, 20, 80, 74, 26, 46], ⟨347, true, (9587/100000)⟩⟩, ⟨.polynomial 95, [19, 5, 40, 76, 25, 30, 63], ⟨479, true, (39539/250000)⟩⟩, ⟨.polynomial 73, [106, 36, 16, 98, 102, 39, 67], ⟨256, true, (1331/6250)⟩⟩, ⟨.polynomial 86, [85, 90, 25, 81, 95, 47, 63], ⟨168, true, (963/10000)⟩⟩, ⟨.polynomial 87, [76, 35, 90, 40, 16, 0, 59], ⟨689, true, (203089/1000000)⟩⟩, ⟨.polynomial 33, [104, 75, 29, 82, 45, 12, 54], ⟨78, true, (39309/200000)⟩⟩, ⟨.polynomial 34, [29, 47, 96, 83, 44, 35, 58], ⟨278, true, (184647/1000000)⟩⟩]
def state56 : List Endpoint := [⟨278, true, (184647/1000000)⟩, ⟨78, true, (39309/200000)⟩, ⟨689, true, (203089/1000000)⟩, ⟨168, true, (963/10000)⟩, ⟨256, true, (1331/6250)⟩, ⟨479, true, (39539/250000)⟩, ⟨347, true, (9587/100000)⟩, ⟨369, true, (10727/50000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 74, [97, 77, 50, 0, 93, 36, 63], ⟨178, true, (33739/250000)⟩⟩, ⟨.polynomial 38, [14, 101, 8], ⟨39, true, (94761/200000)⟩⟩, ⟨.polynomial 88, [39, 3, 16], ⟨58, true, (552021/1000000)⟩⟩, ⟨.polynomial 89, [19, 103, 5], ⟨89, true, (225961/500000)⟩⟩, ⟨.polynomial 42, [39, 100, 10], ⟨234, true, (24289/62500)⟩⟩, ⟨.polynomial 43, [40, 14, 92], ⟨235, true, (445241/1000000)⟩⟩, ⟨.polynomial 90, [102, 6, 42], ⟨248, true, (205927/500000)⟩⟩, ⟨.polynomial 45, [16, 7, 21], ⟨258, true, (108873/250000)⟩⟩]
def state57 : List Endpoint := [⟨258, true, (108873/250000)⟩, ⟨248, true, (205927/500000)⟩, ⟨235, true, (445241/1000000)⟩, ⟨234, true, (24289/62500)⟩, ⟨89, true, (225961/500000)⟩, ⟨58, true, (552021/1000000)⟩, ⟨39, true, (94761/200000)⟩, ⟨178, true, (33739/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 75, [14, 25, 13], ⟨349, true, (49161/125000)⟩⟩, ⟨.polynomial 47, [96, 26, 49], ⟨359, true, (105709/250000)⟩⟩, ⟨.polynomial 48, [20, 46, 9], ⟨148, true, (480829/1000000)⟩⟩, ⟨.polynomial 49, [47, 16, 88], ⟨489, true, (385363/1000000)⟩⟩, ⟨.polynomial 51, [26, 52, 89], ⟨589, true, (95483/250000)⟩⟩, ⟨.polynomial 91, [8], ⟨123, true, (24289/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [90, 106, 114, 123, 120, 8, 4], ⟨356, true, (465621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [91, 107, 115, 124, 12, 7, 2], ⟨568, true, (213941/500000)⟩⟩]
def state58 : List Endpoint := [⟨568, true, (213941/500000)⟩, ⟨356, true, (465621/1000000)⟩, ⟨123, true, (24289/62500)⟩, ⟨589, true, (95483/250000)⟩, ⟨489, true, (385363/1000000)⟩, ⟨148, true, (480829/1000000)⟩, ⟨359, true, (105709/250000)⟩, ⟨349, true, (49161/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [90, 101, 118, 29, 120, 107, 99], ⟨456, true, (136331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [91, 102, 119, 30, 48, 7, 96], ⟨569, true, (89587/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [89, 54, 19, 29, 49, 98, 5], ⟨579, true, (190777/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [89, 34, 121, 122, 130, 13, 5], ⟨236, true, (92879/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [90, 35, 122, 123, 54, 29, 48], ⟨267, true, (183679/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [89, 3, 121, 124, 129, 13, 29], ⟨268, true, (47033/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [89, 28, 118, 57, 45, 128, 126], ⟨57, true, (257137/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [90, 29, 119, 58, 27, 8, 6], ⟨567, true, (38959/200000)⟩⟩]
def state59 : List Endpoint := [⟨567, true, (38959/200000)⟩, ⟨57, true, (257137/1000000)⟩, ⟨268, true, (47033/250000)⟩, ⟨267, true, (183679/1000000)⟩, ⟨236, true, (92879/500000)⟩, ⟨579, true, (190777/1000000)⟩, ⟨569, true, (89587/500000)⟩, ⟨456, true, (136331/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨567, true, (38959/200000)⟩, ⟨57, true, (257137/1000000)⟩, ⟨268, true, (47033/250000)⟩, ⟨267, true, (183679/1000000)⟩, ⟨236, true, (92879/500000)⟩, ⟨579, true, (190777/1000000)⟩, ⟨569, true, (89587/500000)⟩, ⟨568, true, (213941/500000)⟩, ⟨356, true, (465621/1000000)⟩, ⟨123, true, (24289/62500)⟩, ⟨489, true, (385363/1000000)⟩, ⟨148, true, (480829/1000000)⟩, ⟨349, true, (49161/125000)⟩, ⟨258, true, (108873/250000)⟩, ⟨248, true, (205927/500000)⟩, ⟨234, true, (24289/62500)⟩, ⟨89, true, (225961/500000)⟩, ⟨39, true, (94761/200000)⟩, ⟨178, true, (33739/250000)⟩, ⟨278, true, (184647/1000000)⟩, ⟨479, true, (39539/250000)⟩, ⟨347, true, (9587/100000)⟩, ⟨369, true, (10727/50000)⟩, ⟨289, true, (88659/250000)⟩, ⟨257, true, (152487/1000000)⟩, ⟨147, true, (105833/500000)⟩, ⟨47, true, (124923/1000000)⟩, ⟨46, true, (26241/250000)⟩, ⟨578, true, (49179/500000)⟩, ⟨379, true, (69631/500000)⟩, ⟨139, true, (246037/1000000)⟩, ⟨138, true, (139383/1000000)⟩, ⟨389, true, (61113/500000)⟩, ⟨24, true, (196093/1000000)⟩, ⟨367, true, (88307/500000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨259, false, (348669/500000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 17, 19, 20, 22, 23, 24, 29, 30, 31, 32, 33, 34, 35, 36, 38, 41, 42, 44, 46, 48, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [51, 70, 79, 4, 80, 12, 36], ⟨469, true, (195939/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [47, 64, 78, 80, 16, 76, 13], ⟨346, true, (213787/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [48, 65, 79, 81, 86, 33, 34], ⟨368, true, (433/4000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [49, 66, 80, 82, 17, 14, 13], ⟨468, true, (409961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [48, 24, 33, 25, 74, 41, 67], ⟨167, true, (5337/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [40, 5, 39, 77, 79, 71, 1], ⟨478, true, (33563/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [47, 24, 0, 31, 21, 15, 90], ⟨237, true, (200177/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [47, 69, 27, 1, 40, 100, 99], ⟨27, true, (149971/1000000)⟩⟩]
def state60 : List Endpoint := [⟨27, true, (149971/1000000)⟩, ⟨237, true, (200177/1000000)⟩, ⟨478, true, (33563/250000)⟩, ⟨167, true, (5337/50000)⟩, ⟨468, true, (409961/1000000)⟩, ⟨368, true, (433/4000)⟩, ⟨346, true, (213787/500000)⟩, ⟨469, true, (195939/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [48, 70, 28, 2, 83, 39, 38], ⟨137, true, (45089/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [49, 71, 29, 3, 7, 6, 31], ⟨367, true, (88509/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [48, 72, 15, 38, 101, 100, 27], ⟨37, true, (45481/200000)⟩⟩, ⟨.polynomial 53, [0, 37, 32], ⟨34, true, (224099/500000)⟩⟩, ⟨.polynomial 55, [39, 97, 11], ⟨49, true, (393903/1000000)⟩⟩, ⟨.polynomial 56, [101, 98, 19], ⟨59, true, (182587/500000)⟩⟩, ⟨.polynomial 58, [7, 95, 35], ⟨234, true, (389047/1000000)⟩⟩, ⟨.polynomial 77, [8, 39, 87], ⟨235, true, (13927/31250)⟩⟩]
def state61 : List Endpoint := [⟨235, true, (13927/31250)⟩, ⟨234, true, (389047/1000000)⟩, ⟨59, true, (182587/500000)⟩, ⟨49, true, (393903/1000000)⟩, ⟨34, true, (224099/500000)⟩, ⟨37, true, (45481/200000)⟩, ⟨367, true, (88509/500000)⟩, ⟨137, true, (45089/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 78, [97, 35, 10], ⟨248, true, (411899/1000000)⟩⟩, ⟨.polynomial 79, [96, 20, 12], ⟨127, true, (383419/1000000)⟩⟩, ⟨.polynomial 61, [90, 47, 23], ⟨359, true, (423039/1000000)⟩⟩, ⟨.polynomial 80, [44, 13, 37], ⟨148, true, (240437/500000)⟩⟩, ⟨.polynomial 62, [48, 25, 82], ⟨589, true, (76427/200000)⟩⟩, ⟨.polynomial 63, [117, 8, 113, 9, 78], ⟨24, true, (196273/1000000)⟩⟩, ⟨.polynomial 2, [118, 8, 114, 113, 79], ⟨25, true, (123691/500000)⟩⟩, ⟨.polynomial 65, [113, 52, 40, 92, 81], ⟨389, true, (3827/31250)⟩⟩]
def state62 : List Endpoint := [⟨389, true, (3827/31250)⟩, ⟨25, true, (123691/500000)⟩, ⟨24, true, (196273/1000000)⟩, ⟨589, true, (76427/200000)⟩, ⟨148, true, (240437/500000)⟩, ⟨359, true, (423039/1000000)⟩, ⟨127, true, (383419/1000000)⟩, ⟨248, true, (411899/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 99, [8, 54, 33, 5, 67], ⟨239, true, (39161/125000)⟩⟩, ⟨.polynomial 97, [34, 94, 109, 16, 75], ⟨138, true, (34931/250000)⟩⟩, ⟨.polynomial 82, [3, 7, 12, 10, 86], ⟨259, true, (3821/12500)⟩⟩, ⟨.polynomial 8, [36, 91, 105, 100, 75], ⟨139, true, (30769/125000)⟩⟩, ⟨.polynomial 18, [97, 14, 90, 119, 4, 29, 82], ⟨379, true, (139349/1000000)⟩⟩, ⟨.polynomial 98, [42, 114, 8, 123, 52, 117, 76], ⟨68, true, (78169/500000)⟩⟩, ⟨.polynomial 66, [103, 115, 100, 16, 38, 116, 87], ⟨156, true, (32117/200000)⟩⟩, ⟨.polynomial 83, [103, 14, 100, 114, 102, 112, 84], ⟨578, true, (24613/250000)⟩⟩]
def state63 : List Endpoint := [⟨578, true, (24613/250000)⟩, ⟨156, true, (32117/200000)⟩, ⟨68, true, (78169/500000)⟩, ⟨379, true, (139349/1000000)⟩, ⟨139, true, (30769/125000)⟩, ⟨259, true, (3821/12500)⟩, ⟨138, true, (34931/250000)⟩, ⟨239, true, (39161/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨578, true, (24613/250000)⟩, ⟨156, true, (32117/200000)⟩, ⟨68, true, (78169/500000)⟩, ⟨379, true, (139349/1000000)⟩, ⟨139, true, (30769/125000)⟩, ⟨259, true, (3821/12500)⟩, ⟨138, true, (34931/250000)⟩, ⟨239, true, (39161/125000)⟩, ⟨389, true, (3827/31250)⟩, ⟨25, true, (123691/500000)⟩, ⟨24, true, (196273/1000000)⟩, ⟨589, true, (76427/200000)⟩, ⟨148, true, (240437/500000)⟩, ⟨127, true, (383419/1000000)⟩, ⟨248, true, (411899/1000000)⟩, ⟨234, true, (389047/1000000)⟩, ⟨59, true, (182587/500000)⟩, ⟨367, true, (88509/500000)⟩, ⟨137, true, (45089/200000)⟩, ⟨27, true, (149971/1000000)⟩, ⟨237, true, (200177/1000000)⟩, ⟨478, true, (33563/250000)⟩, ⟨268, true, (47033/250000)⟩, ⟨236, true, (92879/500000)⟩, ⟨579, true, (190777/1000000)⟩, ⟨569, true, (89587/500000)⟩, ⟨568, true, (213941/500000)⟩, ⟨356, true, (465621/1000000)⟩, ⟨123, true, (24289/62500)⟩, ⟨89, true, (225961/500000)⟩, ⟨39, true, (94761/200000)⟩, ⟨178, true, (33739/250000)⟩, ⟨46, true, (26241/250000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 22, 23, 24, 25, 26, 34, 36, 37, 38, 39, 40, 41, 48, 49, 50, 59, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 67, [88, 76, 27, 92, 85, 28, 45], ⟨36, true, (166451/1000000)⟩⟩, ⟨.polynomial 69, [11, 70, 79, 89, 20, 74, 50], ⟨47, true, (24991/200000)⟩⟩, ⟨.polynomial 24, [81, 71, 15, 75, 80, 72, 51], ⟨147, true, (105851/500000)⟩⟩, ⟨.polynomial 71, [83, 21, 67, 31, 81, 73, 46], ⟨257, true, (152699/1000000)⟩⟩, ⟨.polynomial 72, [65, 27, 79, 31, 9, 71, 49], ⟨369, true, (214851/1000000)⟩⟩, ⟨.polynomial 85, [70, 71, 17, 74, 68, 23, 42], ⟨347, true, (95951/1000000)⟩⟩, ⟨.polynomial 95, [17, 4, 35, 70, 22, 27, 57], ⟨479, true, (158467/1000000)⟩⟩, ⟨.polynomial 73, [100, 32, 14, 92, 96, 34, 61], ⟨256, true, (213301/1000000)⟩⟩]
def state64 : List Endpoint := [⟨256, true, (213301/1000000)⟩, ⟨479, true, (158467/1000000)⟩, ⟨347, true, (95951/1000000)⟩, ⟨369, true, (214851/1000000)⟩, ⟨257, true, (152699/1000000)⟩, ⟨147, true, (105851/500000)⟩, ⟨47, true, (24991/200000)⟩, ⟨36, true, (166451/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 86, [79, 84, 22, 75, 89, 43, 58], ⟨168, true, (48197/500000)⟩⟩, ⟨.polynomial 87, [70, 31, 84, 35, 14, 0, 54], ⟨689, true, (203509/1000000)⟩⟩, ⟨.polynomial 33, [98, 69, 26, 76, 40, 10, 50], ⟨78, true, (196769/1000000)⟩⟩, ⟨.polynomial 34, [26, 42, 90, 77, 39, 32, 54], ⟨278, true, (92479/500000)⟩⟩, ⟨.polynomial 74, [91, 71, 46, 0, 87, 33, 58], ⟨178, true, (135013/1000000)⟩⟩, ⟨.polynomial 38, [12, 95, 8], ⟨39, true, (237151/500000)⟩⟩, ⟨.polynomial 89, [16, 96, 4], ⟨89, true, (452847/1000000)⟩⟩, ⟨.polynomial 42, [35, 93, 9], ⟨234, true, (48641/125000)⟩⟩]
def state65 : List Endpoint := [⟨234, true, (48641/125000)⟩, ⟨89, true, (452847/1000000)⟩, ⟨39, true, (237151/500000)⟩, ⟨178, true, (135013/1000000)⟩, ⟨278, true, (92479/500000)⟩, ⟨78, true, (196769/1000000)⟩, ⟨689, true, (203509/1000000)⟩, ⟨168, true, (48197/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 43, [36, 12, 85], ⟨235, true, (111469/250000)⟩⟩, ⟨.polynomial 90, [95, 5, 38], ⟨248, true, (41221/100000)⟩⟩, ⟨.polynomial 75, [12, 21, 11], ⟨349, true, (393767/1000000)⟩⟩, ⟨.polynomial 47, [88, 22, 43], ⟨359, true, (211563/500000)⟩⟩, ⟨.polynomial 48, [17, 41, 7], ⟨148, true, (480967/1000000)⟩⟩, ⟨.polynomial 49, [42, 14, 80], ⟨489, true, (385719/1000000)⟩⟩, ⟨.polynomial 51, [22, 46, 81], ⟨589, true, (382229/1000000)⟩⟩, ⟨.polynomial 91, [7], ⟨123, true, (48641/125000)⟩⟩]
def state66 : List Endpoint := [⟨123, true, (48641/125000)⟩, ⟨589, true, (382229/1000000)⟩, ⟨489, true, (385719/1000000)⟩, ⟨148, true, (480967/1000000)⟩, ⟨359, true, (211563/500000)⟩, ⟨349, true, (393767/1000000)⟩, ⟨248, true, (41221/100000)⟩, ⟨235, true, (111469/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [82, 98, 106, 115, 112, 7, 4], ⟨356, true, (232961/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [81, 92, 109, 24, 111, 98, 90], ⟨456, true, (68167/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [82, 93, 110, 25, 42, 6, 87], ⟨569, true, (89617/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [80, 48, 16, 25, 43, 89, 4], ⟨579, true, (190879/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [80, 29, 112, 113, 121, 11, 4], ⟨236, true, (185921/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [81, 30, 113, 114, 48, 25, 42], ⟨267, true, (36757/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [80, 24, 108, 50, 39, 118, 116], ⟨57, true, (128573/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [81, 25, 109, 51, 23, 6, 5], ⟨567, true, (1949/10000)⟩⟩]
def state67 : List Endpoint := [⟨567, true, (1949/10000)⟩, ⟨57, true, (128573/500000)⟩, ⟨267, true, (36757/200000)⟩, ⟨236, true, (185921/1000000)⟩, ⟨579, true, (190879/1000000)⟩, ⟨569, true, (89617/500000)⟩, ⟨456, true, (68167/500000)⟩, ⟨356, true, (232961/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨567, true, (1949/10000)⟩, ⟨57, true, (128573/500000)⟩, ⟨267, true, (36757/200000)⟩, ⟨236, true, (185921/1000000)⟩, ⟨579, true, (190879/1000000)⟩, ⟨569, true, (89617/500000)⟩, ⟨356, true, (232961/500000)⟩, ⟨123, true, (48641/125000)⟩, ⟨489, true, (385719/1000000)⟩, ⟨148, true, (480967/1000000)⟩, ⟨349, true, (393767/1000000)⟩, ⟨248, true, (41221/100000)⟩, ⟨234, true, (48641/125000)⟩, ⟨89, true, (452847/1000000)⟩, ⟨39, true, (237151/500000)⟩, ⟨178, true, (135013/1000000)⟩, ⟨278, true, (92479/500000)⟩, ⟨479, true, (158467/1000000)⟩, ⟨347, true, (95951/1000000)⟩, ⟨369, true, (214851/1000000)⟩, ⟨257, true, (152699/1000000)⟩, ⟨147, true, (105851/500000)⟩, ⟨47, true, (24991/200000)⟩, ⟨578, true, (24613/250000)⟩, ⟨379, true, (139349/1000000)⟩, ⟨139, true, (30769/125000)⟩, ⟨138, true, (34931/250000)⟩, ⟨389, true, (3827/31250)⟩, ⟨24, true, (196273/1000000)⟩, ⟨367, true, (88509/500000)⟩, ⟨46, true, (26241/250000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨135, false, (874761/1000000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨237, false, (81744129837/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨35, false, (874761/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 18, 19, 20, 25, 26, 27, 28, 29, 30, 32, 35, 36, 38, 40, 42, 49, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [46, 65, 74, 3, 75, 10, 32], ⟨469, true, (24501/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [43, 59, 73, 75, 13, 71, 11], ⟨346, true, (427971/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [44, 60, 74, 76, 81, 28, 29], ⟨368, true, (54183/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [45, 61, 75, 77, 14, 12, 11], ⟨468, true, (410273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 21, 28, 22, 69, 37, 62], ⟨167, true, (26687/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [36, 5, 34, 72, 74, 66, 1], ⟨478, true, (134293/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [43, 21, 0, 27, 18, 13, 85], ⟨237, true, (100199/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [43, 64, 24, 1, 35, 95, 94], ⟨27, true, (150009/1000000)⟩⟩]
def state68 : List Endpoint := [⟨27, true, (150009/1000000)⟩, ⟨237, true, (100199/500000)⟩, ⟨478, true, (134293/1000000)⟩, ⟨167, true, (26687/250000)⟩, ⟨468, true, (410273/1000000)⟩, ⟨368, true, (54183/500000)⟩, ⟨346, true, (427971/1000000)⟩, ⟨469, true, (24501/125000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [44, 65, 25, 2, 78, 34, 33], ⟨137, true, (45139/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [45, 66, 26, 3, 7, 6, 28], ⟨367, true, (88611/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [44, 67, 14, 33, 96, 95, 24], ⟨37, true, (113769/500000)⟩⟩, ⟨.polynomial 53, [0, 33, 29], ⟨34, true, (112111/250000)⟩⟩, ⟨.polynomial 55, [42, 92, 11], ⟨49, true, (98493/250000)⟩⟩, ⟨.polynomial 56, [96, 93, 18], ⟨59, true, (182617/500000)⟩⟩, ⟨.polynomial 58, [7, 90, 32], ⟨234, true, (389349/1000000)⟩⟩, ⟨.polynomial 77, [8, 35, 82], ⟨235, true, (446097/1000000)⟩⟩]
def state69 : List Endpoint := [⟨235, true, (446097/1000000)⟩, ⟨234, true, (389349/1000000)⟩, ⟨59, true, (182617/500000)⟩, ⟨49, true, (98493/250000)⟩, ⟨34, true, (112111/250000)⟩, ⟨37, true, (113769/500000)⟩, ⟨367, true, (88611/500000)⟩, ⟨137, true, (45139/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 78, [92, 32, 10], ⟨248, true, (412251/1000000)⟩⟩, ⟨.polynomial 79, [91, 19, 12], ⟨127, true, (383533/1000000)⟩⟩, ⟨.polynomial 61, [85, 42, 22], ⟨359, true, (105807/250000)⟩⟩, ⟨.polynomial 80, [40, 13, 34], ⟨148, true, (30063/62500)⟩⟩, ⟨.polynomial 62, [43, 24, 77], ⟨589, true, (382331/1000000)⟩⟩, ⟨.polynomial 63, [112, 8, 108, 9, 73], ⟨24, true, (49091/250000)⟩⟩, ⟨.polynomial 2, [113, 8, 109, 108, 74], ⟨25, true, (247389/1000000)⟩⟩, ⟨.polynomial 65, [108, 47, 37, 87, 76], ⟨389, true, (122581/1000000)⟩⟩]
def state70 : List Endpoint := [⟨389, true, (122581/1000000)⟩, ⟨25, true, (247389/1000000)⟩, ⟨24, true, (49091/250000)⟩, ⟨589, true, (382331/1000000)⟩, ⟨148, true, (30063/62500)⟩, ⟨359, true, (105807/250000)⟩, ⟨127, true, (383533/1000000)⟩, ⟨248, true, (412251/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 99, [8, 49, 31, 5, 63], ⟨239, true, (313797/1000000)⟩⟩, ⟨.polynomial 97, [32, 89, 104, 16, 70], ⟨138, true, (17487/125000)⟩⟩, ⟨.polynomial 82, [3, 7, 12, 10, 81], ⟨259, true, (76487/250000)⟩⟩, ⟨.polynomial 8, [34, 86, 100, 95, 70], ⟨139, true, (246209/1000000)⟩⟩, ⟨.polynomial 18, [92, 14, 85, 114, 4, 29, 77], ⟨379, true, (139391/1000000)⟩⟩, ⟨.polynomial 66, [97, 109, 94, 15, 35, 110, 81], ⟨156, true, (257/1600)⟩⟩, ⟨.polynomial 83, [97, 13, 94, 108, 96, 106, 78], ⟨578, true, (49251/500000)⟩⟩, ⟨.polynomial 67, [117, 105, 37, 121, 114, 38, 74], ⟨36, true, (166543/1000000)⟩⟩]
def state71 : List Endpoint := [⟨36, true, (166543/1000000)⟩, ⟨578, true, (49251/500000)⟩, ⟨156, true, (257/1600)⟩, ⟨379, true, (139391/1000000)⟩, ⟨139, true, (246209/1000000)⟩, ⟨259, true, (76487/250000)⟩, ⟨138, true, (17487/125000)⟩, ⟨239, true, (313797/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨36, true, (166543/1000000)⟩, ⟨578, true, (49251/500000)⟩, ⟨156, true, (257/1600)⟩, ⟨379, true, (139391/1000000)⟩, ⟨139, true, (246209/1000000)⟩, ⟨259, true, (76487/250000)⟩, ⟨138, true, (17487/125000)⟩, ⟨239, true, (313797/1000000)⟩, ⟨25, true, (247389/1000000)⟩, ⟨24, true, (49091/250000)⟩, ⟨589, true, (382331/1000000)⟩, ⟨148, true, (30063/62500)⟩, ⟨127, true, (383533/1000000)⟩, ⟨234, true, (389349/1000000)⟩, ⟨59, true, (182617/500000)⟩, ⟨367, true, (88611/500000)⟩, ⟨137, true, (45139/200000)⟩, ⟨27, true, (150009/1000000)⟩, ⟨237, true, (100199/500000)⟩, ⟨478, true, (134293/1000000)⟩, ⟨236, true, (185921/1000000)⟩, ⟨579, true, (190879/1000000)⟩, ⟨569, true, (89617/500000)⟩, ⟨356, true, (232961/500000)⟩, ⟨123, true, (48641/125000)⟩, ⟨89, true, (452847/1000000)⟩, ⟨39, true, (237151/500000)⟩, ⟨178, true, (135013/1000000)⟩, ⟨46, true, (26241/250000)⟩, ⟨356, false, (714559/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨146, true, (33653/200000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨349, false, (47676970523/62500000000)⟩, ⟨134, false, (216659/250000)⟩, ⟨129, false, (28817825539/62500000000)⟩, ⟨125, false, (51085170923/62500000000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨123, false, (162364904577/250000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨15, false, (12991075611/20000000000)⟩, ⟨48, false, (14851/20000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨13, false, (12991075611/20000000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (204555413547/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (47047531877/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 17, 18, 22, 23, 24, 25, 26, 35, 36, 37, 38, 39, 45, 46, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 123] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 69, [9, 62, 71, 80, 17, 66, 43], ⟨47, true, (124973/1000000)⟩⟩, ⟨.polynomial 24, [73, 63, 13, 67, 72, 64, 44], ⟨147, true, (211721/1000000)⟩⟩, ⟨.polynomial 71, [75, 18, 59, 26, 73, 65, 40], ⟨257, true, (30561/200000)⟩⟩, ⟨.polynomial 72, [57, 23, 71, 26, 8, 63, 43], ⟨369, true, (215003/1000000)⟩⟩, ⟨.polynomial 85, [62, 63, 15, 66, 60, 20, 37], ⟨347, true, (19199/200000)⟩⟩, ⟨.polynomial 95, [15, 4, 30, 62, 19, 24, 50], ⟨479, true, (158627/1000000)⟩⟩, ⟨.polynomial 73, [90, 28, 13, 83, 87, 29, 54], ⟨256, true, (53367/250000)⟩⟩, ⟨.polynomial 33, [87, 59, 21, 66, 33, 8, 43], ⟨78, true, (196881/1000000)⟩⟩]
def state72 : List Endpoint := [⟨78, true, (196881/1000000)⟩, ⟨256, true, (53367/250000)⟩, ⟨479, true, (158627/1000000)⟩, ⟨347, true, (19199/200000)⟩, ⟨369, true, (215003/1000000)⟩, ⟨257, true, (30561/200000)⟩, ⟨147, true, (211721/1000000)⟩, ⟨47, true, (124973/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 34, [21, 35, 80, 67, 32, 27, 46], ⟨278, true, (185127/1000000)⟩⟩, ⟨.polynomial 74, [81, 61, 39, 0, 77, 28, 50], ⟨178, true, (135049/1000000)⟩⟩, ⟨.polynomial 38, [10, 85, 6], ⟨39, true, (237273/500000)⟩⟩, ⟨.polynomial 42, [29, 82, 6], ⟨234, true, (389393/1000000)⟩⟩, ⟨.polynomial 43, [30, 9, 74], ⟨235, true, (446203/1000000)⟩⟩, ⟨.polynomial 90, [84, 4, 32], ⟨248, true, (20621/50000)⟩⟩, ⟨.polynomial 75, [9, 17, 8], ⟨349, true, (394013/1000000)⟩⟩, ⟨.polynomial 47, [77, 18, 36], ⟨359, true, (42327/100000)⟩⟩]
def state73 : List Endpoint := [⟨359, true, (42327/100000)⟩, ⟨349, true, (394013/1000000)⟩, ⟨248, true, (20621/50000)⟩, ⟨235, true, (446203/1000000)⟩, ⟨234, true, (389393/1000000)⟩, ⟨39, true, (237273/500000)⟩, ⟨178, true, (135049/1000000)⟩, ⟨278, true, (185127/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 48, [14, 35, 6], ⟨148, true, (481063/1000000)⟩⟩, ⟨.polynomial 49, [36, 11, 69], ⟨489, true, (1206/3125)⟩⟩, ⟨.polynomial 51, [19, 39, 70], ⟨589, true, (382381/1000000)⟩⟩, ⟨.polynomial 91, [7], ⟨123, true, (389393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [71, 87, 95, 103, 100, 7, 4], ⟨356, true, (233037/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [71, 81, 97, 21, 99, 87, 79], ⟨456, true, (27267/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [72, 82, 98, 22, 36, 6, 76], ⟨569, true, (179263/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [70, 42, 15, 22, 37, 78, 4], ⟨579, true, (95469/500000)⟩⟩]
def state74 : List Endpoint := [⟨579, true, (95469/500000)⟩, ⟨569, true, (179263/1000000)⟩, ⟨456, true, (27267/200000)⟩, ⟨356, true, (233037/500000)⟩, ⟨123, true, (389393/1000000)⟩, ⟨589, true, (382381/1000000)⟩, ⟨489, true, (1206/3125)⟩, ⟨148, true, (481063/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [70, 26, 100, 101, 108, 11, 4], ⟨236, true, (93003/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [71, 27, 101, 102, 42, 22, 37], ⟨267, true, (45961/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [70, 21, 97, 44, 34, 106, 104], ⟨57, true, (257151/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [71, 22, 98, 45, 20, 6, 5], ⟨567, true, (194953/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [70, 88, 97, 3, 98, 13, 58], ⟨469, true, (196043/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [68, 82, 96, 98, 15, 12, 11], ⟨468, true, (82091/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 24, 33, 25, 90, 61, 83], ⟨167, true, (106753/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [60, 3, 46, 93, 95, 87, 1], ⟨478, true, (33579/250000)⟩⟩]
def state75 : List Endpoint := [⟨478, true, (33579/250000)⟩, ⟨167, true, (106753/1000000)⟩, ⟨468, true, (82091/200000)⟩, ⟨469, true, (196043/1000000)⟩, ⟨567, true, (194953/1000000)⟩, ⟨57, true, (257151/1000000)⟩, ⟨267, true, (45961/250000)⟩, ⟨236, true, (93003/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨478, true, (33579/250000)⟩, ⟨167, true, (106753/1000000)⟩, ⟨469, true, (196043/1000000)⟩, ⟨57, true, (257151/1000000)⟩, ⟨267, true, (45961/250000)⟩, ⟨579, true, (95469/500000)⟩, ⟨569, true, (179263/1000000)⟩, ⟨123, true, (389393/1000000)⟩, ⟨234, true, (389393/1000000)⟩, ⟨39, true, (237273/500000)⟩, ⟨178, true, (135049/1000000)⟩, ⟨278, true, (185127/1000000)⟩, ⟨479, true, (158627/1000000)⟩, ⟨347, true, (19199/200000)⟩, ⟨147, true, (211721/1000000)⟩, ⟨47, true, (124973/1000000)⟩, ⟨578, true, (49251/500000)⟩, ⟨379, true, (139391/1000000)⟩, ⟨139, true, (246209/1000000)⟩, ⟨138, true, (17487/125000)⟩, ⟨24, true, (49091/250000)⟩, ⟨46, true, (26241/250000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨589, false, (635486587121/1000000000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨489, false, (319673957407/500000000000)⟩, ⟨148, false, (14851/20000)⟩, ⟨359, false, (348669/500000)⟩, ⟨134, false, (216659/250000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨234, false, (162364904577/250000000000)⟩, ⟨58, false, (437957/500000)⟩, ⟨39, false, (3217768551/3906250000)⟩, ⟨37, false, (465565292001/1000000000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (577071994941/1000000000000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨245, true, (11414829077/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (24382092441/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 3, 5, 6, 8, 9, 12, 20, 21, 22, 23, 26, 27, 30, 31, 33, 35, 36, 38, 41, 60, 62, 64, 65, 66, 67, 68, 70, 73, 75, 76, 77, 80, 81, 83, 84, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 109, 111, 112, 113, 114, 115, 116] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [26, 10, 0, 14, 8, 7, 54], ⟨237, true, (100259/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [26, 37, 13, 1, 21, 61, 60], ⟨27, true, (150029/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [27, 38, 14, 2, 48, 21, 20], ⟨137, true, (112911/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [26, 39, 8, 19, 61, 60, 12], ⟨37, true, (113803/500000)⟩⟩, ⟨.polynomial 53, [0, 19, 17], ⟨34, true, (224287/500000)⟩⟩, ⟨.polynomial 55, [26, 60, 7], ⟨49, true, (394007/1000000)⟩⟩, ⟨.polynomial 56, [62, 61, 12], ⟨59, true, (365263/1000000)⟩⟩, ⟨.polynomial 58, [6, 58, 20], ⟨234, true, (389513/1000000)⟩⟩]
def state76 : List Endpoint := [⟨234, true, (389513/1000000)⟩, ⟨59, true, (365263/1000000)⟩, ⟨49, true, (394007/1000000)⟩, ⟨34, true, (224287/500000)⟩, ⟨37, true, (113803/500000)⟩, ⟨137, true, (112911/500000)⟩, ⟨27, true, (150029/1000000)⟩, ⟨237, true, (100259/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 78, [59, 19, 8], ⟨248, true, (412443/1000000)⟩⟩, ⟨.polynomial 79, [59, 13, 10], ⟨127, true, (383597/1000000)⟩⟩, ⟨.polynomial 80, [24, 10, 20], ⟨148, true, (240543/500000)⟩⟩, ⟨.polynomial 63, [73, 5, 70, 6, 44], ⟨24, true, (49103/250000)⟩⟩, ⟨.polynomial 65, [69, 29, 21, 52, 46], ⟨389, true, (61319/500000)⟩⟩, ⟨.polynomial 18, [53, 6, 49, 71, 0, 16, 45], ⟨379, true, (139411/1000000)⟩⟩, ⟨.polynomial 83, [57, 5, 54, 67, 56, 65, 45], ⟨578, true, (9853/100000)⟩⟩, ⟨.polynomial 69, [3, 58, 66, 73, 13, 62, 45], ⟨47, true, (62491/500000)⟩⟩]
def state77 : List Endpoint := [⟨47, true, (62491/500000)⟩, ⟨578, true, (9853/100000)⟩, ⟨379, true, (139411/1000000)⟩, ⟨389, true, (61319/500000)⟩, ⟨24, true, (49103/250000)⟩, ⟨148, true, (240543/500000)⟩, ⟨127, true, (383597/1000000)⟩, ⟨248, true, (412443/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨47, true, (62491/500000)⟩, ⟨578, true, (9853/100000)⟩, ⟨379, true, (139411/1000000)⟩, ⟨148, true, (240543/500000)⟩, ⟨127, true, (383597/1000000)⟩, ⟨234, true, (389513/1000000)⟩, ⟨59, true, (365263/1000000)⟩, ⟨137, true, (112911/500000)⟩, ⟨237, true, (100259/500000)⟩, ⟨478, true, (33579/250000)⟩, ⟨579, true, (95469/500000)⟩, ⟨123, true, (389393/1000000)⟩, ⟨39, true, (237273/500000)⟩, ⟨178, true, (135049/1000000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨158, false, (203464017919/250000000000)⟩, ⟨359, false, (348669/500000)⟩, ⟨134, false, (216659/250000)⟩, ⟨249, false, (168982754021/200000000000)⟩, ⟨235, false, (749403/1000000)⟩, ⟨29, false, (7072550209/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (33341/250000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (73948707933/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125239/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (597997029113/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (9510533649/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 5, 6, 8, 9, 13, 15, 16, 21, 23, 25, 26, 38, 40, 43, 44, 45, 46, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 77, 78] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 24, [35, 27, 4, 30, 34, 28, 19], ⟨147, true, (52933/250000)⟩⟩, ⟨.polynomial 85, [25, 26, 4, 28, 24, 8, 16], ⟨347, true, (48009/500000)⟩⟩, ⟨.polynomial 33, [41, 23, 8, 27, 14, 3, 18], ⟨78, true, (196939/1000000)⟩⟩, ⟨.polynomial 34, [8, 16, 38, 28, 14, 12, 20], ⟨278, true, (9261/50000)⟩⟩, ⟨.polynomial 74, [39, 25, 18, 0, 36, 13, 22], ⟨178, true, (135069/1000000)⟩⟩, ⟨.polynomial 39, [5, 2, 14], ⟨48, true, (456237/1000000)⟩⟩, ⟨.polynomial 42, [14, 40, 4], ⟨234, true, (12173/31250)⟩⟩, ⟨.polynomial 90, [41, 3, 16], ⟨248, true, (51567/125000)⟩⟩]
def state78 : List Endpoint := [⟨248, true, (51567/125000)⟩, ⟨234, true, (12173/31250)⟩, ⟨48, true, (456237/1000000)⟩, ⟨178, true, (135069/1000000)⟩, ⟨278, true, (9261/50000)⟩, ⟨78, true, (196939/1000000)⟩, ⟨347, true, (48009/500000)⟩, ⟨147, true, (52933/250000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 47, [35, 10, 18], ⟨359, true, (423349/1000000)⟩⟩, ⟨.polynomial 48, [8, 18, 4], ⟨148, true, (481117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [30, 41, 47, 51, 7, 6, 31], ⟨678, true, (66651/500000)⟩⟩]
def state79 : List Endpoint := [⟨678, true, (66651/500000)⟩, ⟨148, true, (481117/1000000)⟩, ⟨359, true, (423349/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-456237/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-365263/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-12173/31250),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-51567/125000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-423349/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-481117/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-196939/1000000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-66651/500000),[])]
def factor15 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-135069/1000000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨48, true, (456237/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((456237/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (365263/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((365263/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (12173/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((12173/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (51567/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((51567/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨359, true, (423349/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((423349/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (481117/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((481117/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (196939/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((196939/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (66651/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((66651/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (135069/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((135069/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((65447/500000),(394581/1000000)), ((40653/250000),(422357/1000000)), ((78453/125000),(873079/1000000)), ((623499/1000000),(43179/50000)), ((623499/1000000),(873079/1000000)), ((623499/1000000),(43179/50000)), ((15353/100000),(69223/200000)), ((1212/3125),(303287/500000)), ((603387/1000000),(780227/1000000)), ((171799/500000),(526473/1000000)), ((791593/1000000),1), ((65447/500000),(351987/1000000)), ((38273/200000),(7031/15625)), ((405117/500000),1)]

def box0 : Box := [((62049/500000),(6701/15625)), ((140341/1000000),(425281/1000000)), ((625411/1000000),(874761/1000000)), ((606513/1000000),(216659/250000)), ((148609/250000),(874761/1000000)), ((309801/500000),(216659/250000)), ((142319/1000000),(181709/500000)), ((367521/1000000),(624611/1000000)), ((110007/200000),(390941/500000)), ((4917/15625),(109079/200000)), ((392987/500000),1), ((12663/100000),(389259/1000000)), ((177423/1000000),(114437/250000)), ((802949/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(62049/500000)⟩, ⟨1,1,true,(140341/1000000)⟩, ⟨2,3,true,(580323/1000000)⟩, ⟨3,4,true,(148609/250000)⟩, ⟨3,12,false,(114437/250000)⟩, ⟨4,11,true,(12663/100000)⟩, ⟨5,1,false,(425281/1000000)⟩, ⟨6,3,true,(606513/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((62049/500000),(6701/15625)), ((140341/1000000),(425281/1000000)), ((625411/1000000),(437163/500000)), ((606513/1000000),(216659/250000)), ((148609/250000),(874761/1000000)), ((309801/500000),(864347/1000000)), ((142319/1000000),(181709/500000)), ((367521/1000000),(624611/1000000)), ((110007/200000),(390941/500000)), ((4917/15625),(109079/200000)), ((12304/15625),1), ((12663/100000),(385519/1000000)), ((23649/125000),(112853/250000)), ((202047/250000),1)]
def cutGroup1 : List Cut := [⟨6,11,false,(386753/1000000)⟩, ⟨7,12,true,(23649/125000)⟩, ⟨8,2,false,(437163/500000)⟩, ⟨8,10,true,(12304/15625)⟩, ⟨9,12,false,(112853/250000)⟩, ⟨10,11,false,(385519/1000000)⟩, ⟨11,5,false,(864347/1000000)⟩, ⟨11,13,true,(202047/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62049/500000),(415949/1000000)), ((140341/1000000),(425281/1000000)), ((625411/1000000),(437163/500000)), ((606513/1000000),(216659/250000)), ((148609/250000),(874761/1000000)), ((309801/500000),(864347/1000000)), ((14771/100000),(181709/500000)), ((372917/1000000),(123457/200000)), ((580289/1000000),(390941/500000)), ((335337/1000000),(269283/500000)), ((12304/15625),1), ((12663/100000),(385519/1000000)), ((23649/125000),(112853/250000)), ((202047/250000),1)]
def cutGroup2 : List Cut := [⟨12,7,false,(123457/200000)⟩, ⟨13,9,true,(322429/1000000)⟩, ⟨14,9,true,(335337/1000000)⟩, ⟨15,0,false,(415949/1000000)⟩, ⟨15,7,true,(372917/1000000)⟩, ⟨16,8,true,(580289/1000000)⟩, ⟨16,9,false,(269283/500000)⟩, ⟨17,6,true,(14771/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((25341/200000),(415949/1000000)), ((140341/1000000),(425281/1000000)), ((625411/1000000),(873923/1000000)), ((606513/1000000),(864347/1000000)), ((148609/250000),(437163/500000)), ((309801/500000),(864347/1000000)), ((14771/100000),(87103/250000)), ((372917/1000000),(123457/200000)), ((580289/1000000),(781561/1000000)), ((335337/1000000),(269283/500000)), ((12304/15625),1), ((25341/200000),(22821/62500)), ((23649/125000),(112853/250000)), ((202047/250000),1)]
def cutGroup3 : List Cut := [⟨18,6,false,(87103/250000)⟩, ⟨19,8,false,(781561/1000000)⟩, ⟨20,11,false,(22821/62500)⟩, ⟨21,3,false,(864347/1000000)⟩, ⟨22,4,false,(437163/500000)⟩, ⟨23,0,true,(25341/200000)⟩, ⟨24,11,true,(25341/200000)⟩, ⟨25,2,false,(873923/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((5071/40000),(415949/1000000)), ((156211/1000000),(425281/1000000)), ((156797/250000),(873923/1000000)), ((606513/1000000),(864181/1000000)), ((606513/1000000),(873923/1000000)), ((155049/250000),(864181/1000000)), ((14771/100000),(87103/250000)), ((372917/1000000),(123457/200000)), ((580289/1000000),(781561/1000000)), ((335337/1000000),(269283/500000)), ((12304/15625),1), ((25341/200000),(22821/62500)), ((23649/125000),(112853/250000)), ((202047/250000),1)]
def cutGroup4 : List Cut := [⟨26,4,false,(873923/1000000)⟩, ⟨27,3,false,(864181/1000000)⟩, ⟨28,5,false,(864181/1000000)⟩, ⟨29,2,true,(156797/250000)⟩, ⟨29,5,true,(155049/250000)⟩, ⟨30,4,true,(606513/1000000)⟩, ⟨0,0,true,(5071/40000)⟩, ⟨1,1,true,(156211/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((5071/40000),(415949/1000000)), ((156211/1000000),(211583/500000)), ((156797/250000),(436701/500000)), ((309243/500000),(864181/1000000)), ((607483/1000000),(873923/1000000)), ((155049/250000),(864181/1000000)), ((14771/100000),(87103/250000)), ((372917/1000000),(123457/200000)), ((580289/1000000),(781561/1000000)), ((335337/1000000),(269283/500000)), ((49419/62500),1), ((64789/500000),(22821/62500)), ((190713/1000000),(225287/500000)), ((202047/250000),1)]
def cutGroup5 : List Cut := [⟨3,4,true,(607483/1000000)⟩, ⟨4,11,true,(64789/500000)⟩, ⟨5,1,false,(211583/500000)⟩, ⟨6,3,true,(309243/500000)⟩, ⟨7,12,true,(190713/1000000)⟩, ⟨8,2,false,(436701/500000)⟩, ⟨8,10,true,(49419/62500)⟩, ⟨9,12,false,(225287/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((5071/40000),(404177/1000000)), ((156211/1000000),(211583/500000)), ((156797/250000),(436701/500000)), ((309243/500000),(864181/1000000)), ((607483/1000000),(873923/1000000)), ((155049/250000),(431939/500000)), ((14771/100000),(87103/250000)), ((380783/1000000),(611299/1000000)), ((149037/250000),(781561/1000000)), ((5318/15625),(265123/500000)), ((49419/62500),1), ((64789/500000),(22821/62500)), ((190713/1000000),(225287/500000)), ((161899/200000),1)]
def cutGroup6 : List Cut := [⟨11,5,false,(431939/500000)⟩, ⟨11,13,true,(161899/200000)⟩, ⟨12,7,false,(611299/1000000)⟩, ⟨14,9,true,(5318/15625)⟩, ⟨15,0,false,(404177/1000000)⟩, ⟨15,7,true,(380783/1000000)⟩, ⟨16,8,true,(149037/250000)⟩, ⟨16,9,false,(265123/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((16209/125000),(404177/1000000)), ((156211/1000000),(211583/500000)), ((156797/250000),(436701/500000)), ((309243/500000),(431939/500000)), ((607483/1000000),(436701/500000)), ((155049/250000),(431939/500000)), ((152193/1000000),(346921/1000000)), ((380783/1000000),(611299/1000000)), ((149037/250000),(780679/1000000)), ((5318/15625),(265123/500000)), ((49419/62500),1), ((16209/125000),(356077/1000000)), ((190713/1000000),(225287/500000)), ((161899/200000),1)]
def cutGroup7 : List Cut := [⟨17,6,true,(152193/1000000)⟩, ⟨18,6,false,(346921/1000000)⟩, ⟨19,8,false,(780679/1000000)⟩, ⟨20,11,false,(356077/1000000)⟩, ⟨21,3,false,(431939/500000)⟩, ⟨22,4,false,(436701/500000)⟩, ⟨23,0,true,(16209/125000)⟩, ⟨24,11,true,(16209/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((25937/200000),(404177/1000000)), ((156211/1000000),(211583/500000)), ((627493/1000000),(873333/1000000)), ((309243/500000),(863761/1000000)), ((309243/500000),(873333/1000000)), ((124123/200000),(863761/1000000)), ((152193/1000000),(346921/1000000)), ((380783/1000000),(611299/1000000)), ((149037/250000),(780679/1000000)), ((5318/15625),(265123/500000)), ((49419/62500),1), ((16209/125000),(356077/1000000)), ((190713/1000000),(225287/500000)), ((161899/200000),1)]
def cutGroup8 : List Cut := [⟨25,2,false,(873333/1000000)⟩, ⟨26,4,false,(873333/1000000)⟩, ⟨27,3,false,(863761/1000000)⟩, ⟨28,5,false,(863761/1000000)⟩, ⟨29,2,true,(627493/1000000)⟩, ⟨29,5,true,(124123/200000)⟩, ⟨30,4,true,(309243/500000)⟩, ⟨0,0,true,(25937/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((25937/200000),(404177/1000000)), ((40653/250000),(422357/1000000)), ((627493/1000000),(873109/1000000)), ((623499/1000000),(863761/1000000)), ((309243/500000),(873333/1000000)), ((124123/200000),(863761/1000000)), ((152193/1000000),(346921/1000000)), ((380783/1000000),(611299/1000000)), ((149037/250000),(780679/1000000)), ((5318/15625),(265123/500000)), ((791593/1000000),1), ((130853/1000000),(356077/1000000)), ((38273/200000),(7031/15625)), ((161899/200000),1)]
def cutGroup9 : List Cut := [⟨1,1,true,(40653/250000)⟩, ⟨4,11,true,(130853/1000000)⟩, ⟨5,1,false,(422357/1000000)⟩, ⟨6,3,true,(623499/1000000)⟩, ⟨7,12,true,(38273/200000)⟩, ⟨8,2,false,(873109/1000000)⟩, ⟨8,10,true,(791593/1000000)⟩, ⟨9,12,false,(7031/15625)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((25937/200000),(394581/1000000)), ((40653/250000),(422357/1000000)), ((627493/1000000),(873109/1000000)), ((623499/1000000),(863761/1000000)), ((309243/500000),(873333/1000000)), ((124123/200000),(86363/100000)), ((152193/1000000),(346921/1000000)), ((1212/3125),(303287/500000)), ((603387/1000000),(780679/1000000)), ((171799/500000),(526473/1000000)), ((791593/1000000),1), ((130853/1000000),(356077/1000000)), ((38273/200000),(7031/15625)), ((405117/500000),1)]
def cutGroup10 : List Cut := [⟨11,5,false,(86363/100000)⟩, ⟨11,13,true,(405117/500000)⟩, ⟨12,7,false,(303287/500000)⟩, ⟨14,9,true,(171799/500000)⟩, ⟨15,0,false,(394581/1000000)⟩, ⟨15,7,true,(1212/3125)⟩, ⟨16,8,true,(603387/1000000)⟩, ⟨16,9,false,(526473/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((65447/500000),(394581/1000000)), ((40653/250000),(422357/1000000)), ((627493/1000000),(873109/1000000)), ((623499/1000000),(86363/100000)), ((309243/500000),(873109/1000000)), ((623499/1000000),(86363/100000)), ((15353/100000),(69223/200000)), ((1212/3125),(303287/500000)), ((603387/1000000),(780227/1000000)), ((171799/500000),(526473/1000000)), ((791593/1000000),1), ((130853/1000000),(351987/1000000)), ((38273/200000),(7031/15625)), ((405117/500000),1)]
def cutGroup11 : List Cut := [⟨17,6,true,(15353/100000)⟩, ⟨18,6,false,(69223/200000)⟩, ⟨19,8,false,(780227/1000000)⟩, ⟨20,11,false,(351987/1000000)⟩, ⟨21,3,false,(86363/100000)⟩, ⟨21,5,true,(623499/1000000)⟩, ⟨22,4,false,(873109/1000000)⟩, ⟨23,0,true,(65447/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨24,11,true,(65447/500000)⟩, ⟨25,2,false,(873079/1000000)⟩, ⟨26,4,false,(873079/1000000)⟩, ⟨27,3,false,(43179/50000)⟩, ⟨28,5,false,(43179/50000)⟩, ⟨29,2,true,(78453/125000)⟩, ⟨30,4,true,(623499/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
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
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  exact coordinate_bounds p hbox hs hstate79


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-19357285919/100000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-179035544281/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-191450326983/1000000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8315152059/50000000000))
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
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((14851831/3125000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((28131481753/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-32249130557/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-38296027647/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((1275837367/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-132131791449/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1116027529/4000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((913380089/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-24050405869/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-94405163571/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-61470247009/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((5661619763/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-427864237/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨178, false, (307538618917/1000000000000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨147, false, (259991/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨124, false, (43179/50000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨37, false, (447498750679/1000000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (249624693/400000000)⟩, ⟨349, true, (366635018919/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (319942887831/1000000000000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨289, true, (2315545731/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (38296027647/250000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (449974583613/1000000000000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (337179006039/1000000000000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (494946570511/1000000000000)⟩, ⟨57, true, (179035544281/1000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨39, true, (336382791537/1000000000000)⟩, ⟨37, true, (19357285919/100000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨27, true, (56783980413/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10549874213/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,8) false (307538618917/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 false
              [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10])] ((307538618917/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (61656701817/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((61656701817/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (161316816159/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((161316816159/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (12418128531/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((12418128531/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (366343/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((366343/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,7) true (259991/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((259991/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (340857/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((340857/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (873079/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((873079/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (37456027361/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((37456027361/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (43179/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((43179/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (22310756233/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((22310756233/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (340857/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((340857/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (20289787619/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((20289787619/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (819460533253/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((819460533253/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (76692808021/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((76692808021/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (43179/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((43179/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (710467/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((710467/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (374041692891/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((374041692891/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (30677254593/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((30677254593/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (710467/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((710467/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (30677254593/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((30677254593/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (395579/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((395579/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (148120431921/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((148120431921/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (434553/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((434553/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (319846380097/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((319846380097/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (366343/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((366343/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (366343/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((366343/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (81769840307/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((81769840307/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (447498750679/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((447498750679/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (319846380097/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((319846380097/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (873079/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((873079/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (433258089287/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((433258089287/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (287671422861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-287671422861/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (6821/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-6821/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (249624693/400000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-249624693/400000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (366635018919/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-366635018919/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (319942887831/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-319942887831/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (623499/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-623499/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (126921/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-126921/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (2315545731/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-2315545731/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (38296027647/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-38296027647/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (449974583613/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-449974583613/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (53788939629/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-53788939629/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (623499/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-623499/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (4710212381/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-4710212381/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (337179006039/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-337179006039/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (494946570511/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-494946570511/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,7) false (179035544281/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 true
              [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-179035544281/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (195945822079/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-195945822079/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (336382791537/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-336382791537/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (19357285919/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-19357285919/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (5007970827/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5007970827/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,8) true (51807387071/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-51807387071/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (56783980413/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-56783980413/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (10549874213/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10549874213/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(1,[124, 279]), (-1,[247, 129]), (-1,[249, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,5,7,9⟩
def clause : Clause := [[(1,[125, 179]), (-1,[127, 159]), (-1,[129, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,3,1,7,9⟩
def clause : Clause := [[(-1,[138, 789]), (-1,[378, 189]), (1,[389, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [[(-1,[126, 58]), (-1,[168, 25]), (1,[268, 15]), (-1,[128, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 2 4 5 7
def clause : Clause := [[(-1,[245, 178]), (-1,[457, 128]), (1,[257, 148]), (-1,[247, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 2 5 1 7
def clause : Clause := [[(1,[125, 679]), (-1,[157, 269]), (-1,[127, 569]), (-1,[257, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 0 3 5 9
def clause : Clause := [[(-1,[35, 789]), (1,[359, 78]), (-1,[59, 378]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 8 9 2 3 5 7
def clause : Clause := [[(-1,[235, 789]), (-1,[357, 289]), (-1,[257, 389]), (1,[237, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 8 9 3 5 1 7
def clause : Clause := [[(-1,[135, 789]), (-1,[157, 389]), (1,[137, 589]), (-1,[357, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,2,3,9⟩
def clause : Clause := [[(-1,[25, 359]), (1,[35, 259]), (-1,[59, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨8,0,3,7,9⟩
def clause : Clause := [[(-1,[38, 789]), (1,[78, 389]), (-1,[89, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 1 0 5 6 8
def clause : Clause := [[(-1,[56, 128]), (-1,[568, 12]), (1,[68, 125]), (-1,[58, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 1 2 4 8 9
def clause : Clause := [[(-1,[248, 139]), (-1,[489, 123]), (1,[289, 134]), (-1,[249, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (-1,[239, 56]), (1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,0,7,8,9⟩
def clause : Clause := [[(1,[37, 389]), (-1,[38, 379]), (-1,[39, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,2,1,7,8⟩
def clause : Clause := [[(-1,[123, 378]), (1,[237, 138]), (-1,[238, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 4 3 5 7 8
def clause : Clause := [[(-1,[357, 248]), (1,[578, 234]), (-1,[378, 245]), (-1,[358, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 6 2 5 8 9
def clause : Clause := [[(-1,[258, 69]), (-1,[589, 26]), (-1,[289, 56]), (1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 7 4 5 1 8
def clause : Clause := [[(-1,[145, 378]), (1,[158, 347]), (-1,[148, 357]), (-1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 8 2 5 1 9
def clause : Clause := [[(1,[125, 689]), (-1,[159, 268]), (-1,[129, 568]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 6 2 3 5 9
def clause : Clause := [[(-1,[235, 69]), (-1,[359, 26]), (1,[259, 36]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    signed_clause hs C86.terms (by simpa [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [62, 59, 35], ⟨128, true, (21199/62500)⟩⟩, ⟨.polynomial 1, [39, 37, 34], ⟨158, true, (473671/1000000)⟩⟩, ⟨.polynomial 2, [93, 79, 87, 86, 29], ⟨25, true, (122661/500000)⟩⟩, ⟨.polynomial 3, [87, 76, 85, 83, 25], ⟨36, true, (151061/1000000)⟩⟩, ⟨.polynomial 4, [84, 75, 82, 77, 26], ⟨68, true, (16327/125000)⟩⟩, ⟨.polynomial 5, [70, 65, 69, 66, 20], ⟨279, true, (42267/250000)⟩⟩, ⟨.polynomial 6, [97, 54, 90, 74, 25], ⟨38, true, (23529/250000)⟩⟩, ⟨.polynomial 7, [76, 59, 75, 62, 27], ⟨138, true, (136799/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (136799/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨279, true, (42267/250000)⟩, ⟨68, true, (16327/125000)⟩, ⟨36, true, (151061/1000000)⟩, ⟨25, true, (122661/500000)⟩, ⟨158, true, (473671/1000000)⟩, ⟨128, true, (21199/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 54, 70, 63, 26], ⟨146, true, (189017/1000000)⟩⟩, ⟨.polynomial 9, [72, 55, 71, 59, 27], ⟨156, true, (407/2500)⟩⟩, ⟨.polynomial 10, [79, 47, 70, 60, 22], ⟨139, true, (246503/1000000)⟩⟩, ⟨.polynomial 11, [77, 48, 71, 55, 23], ⟨149, true, (118343/1000000)⟩⟩, ⟨.polynomial 12, [73, 49, 72, 50, 24], ⟨179, true, (130863/1000000)⟩⟩, ⟨.polynomial 13, [12, 50, 73, 11, 25], ⟨189, true, (2017/10000)⟩⟩, ⟨.polynomial 14, [6, 46, 59, 0, 14], ⟨389, true, (51181/500000)⟩⟩, ⟨.polynomial 15, [84, 95, 61, 12, 77, 99, 39], ⟨236, true, (33447/200000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (33447/200000)⟩, ⟨389, true, (51181/500000)⟩, ⟨189, true, (2017/10000)⟩, ⟨179, true, (130863/1000000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨139, true, (246503/1000000)⟩, ⟨156, true, (407/2500)⟩, ⟨146, true, (189017/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [78, 94, 51, 13, 15, 96, 40], ⟨268, true, (156933/1000000)⟩⟩, ⟨.polynomial 17, [62, 94, 49, 101, 2, 96, 40], ⟨379, true, (117927/1000000)⟩⟩, ⟨.polynomial 18, [85, 94, 62, 106, 84, 98, 30], ⟨46, true, (27167/250000)⟩⟩, ⟨.polynomial 19, [103, 84, 68, 109, 102, 86, 39], ⟨57, true, (23289/125000)⟩⟩, ⟨.polynomial 20, [69, 84, 2, 87, 67, 85, 40], ⟨579, true, (143729/1000000)⟩⟩, ⟨.polynomial 21, [105, 81, 68, 110, 98, 90, 33], ⟨39, true, (8577/25000)⟩⟩, ⟨.polynomial 22, [112, 71, 87, 106, 109, 78, 41], ⟨47, true, (2597/20000)⟩⟩, ⟨.polynomial 23, [55, 107, 94, 72, 95, 71, 44], ⟨359, true, (292033/1000000)⟩⟩]
def state2 : List Endpoint := [⟨359, true, (292033/1000000)⟩, ⟨47, true, (2597/20000)⟩, ⟨39, true, (8577/25000)⟩, ⟨579, true, (143729/1000000)⟩, ⟨57, true, (23289/125000)⟩, ⟨46, true, (27167/250000)⟩, ⟨379, true, (117927/1000000)⟩, ⟨268, true, (156933/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [90, 73, 85, 80, 89, 74, 43], ⟨147, true, (213147/1000000)⟩⟩, ⟨.polynomial 24, [91, 74, 86, 81, 90, 75, 30], ⟨235, true, (291229/1000000)⟩⟩, ⟨.polynomial 25, [91, 2, 20, 82, 90, 75, 45], ⟨479, true, (124757/1000000)⟩⟩, ⟨.polynomial 26, [59, 77, 13, 76, 14, 75, 33], ⟨178, true, (130503/1000000)⟩⟩, ⟨.polynomial 27, [25, 74, 108, 97, 116, 78, 57], ⟨256, true, (83477/500000)⟩⟩, ⟨.polynomial 28, [109, 18, 102, 79, 106, 75, 58], ⟨569, true, (83563/500000)⟩⟩, ⟨.polynomial 29, [18, 14, 90, 84, 94, 76, 45], ⟨369, true, (172623/1000000)⟩⟩, ⟨.polynomial 30, [76, 19, 63, 86, 16, 6, 35], ⟨379, true, (6197/50000)⟩⟩]
def state3 : List Endpoint := [⟨379, true, (6197/50000)⟩, ⟨369, true, (172623/1000000)⟩, ⟨569, true, (83563/500000)⟩, ⟨256, true, (83477/500000)⟩, ⟨178, true, (130503/1000000)⟩, ⟨479, true, (124757/1000000)⟩, ⟨235, true, (291229/1000000)⟩, ⟨147, true, (213147/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [99, 4, 75, 31, 97, 30, 36], ⟨257, true, (68367/500000)⟩⟩, ⟨.polynomial 32, [21, 16, 93, 73, 97, 68, 48], ⟨689, true, (4937/31250)⟩⟩, ⟨.polynomial 33, [72, 92, 95, 4, 1, 68, 46], ⟨679, true, (21217/200000)⟩⟩, ⟨.polynomial 34, [119, 67, 112, 80, 13, 71, 41], ⟨78, true, (170263/1000000)⟩⟩, ⟨.polynomial 35, [106, 8, 102, 81, 105, 75, 45], ⟨278, true, (139353/1000000)⟩⟩, ⟨.polynomial 36, [87, 69, 74, 82, 26, 73, 43], ⟨178, true, (2629/20000)⟩⟩, ⟨.polynomial 37, [12, 70, 87, 95, 5, 23, 39], ⟨237, true, (55143/500000)⟩⟩, ⟨.polynomial 38, [89, 71, 77, 24, 88, 25, 40], ⟨137, true, (21539/125000)⟩⟩]
def state4 : List Endpoint := [⟨137, true, (21539/125000)⟩, ⟨237, true, (55143/500000)⟩, ⟨178, true, (2629/20000)⟩, ⟨278, true, (139353/1000000)⟩, ⟨78, true, (170263/1000000)⟩, ⟨679, true, (21217/200000)⟩, ⟨689, true, (4937/31250)⟩, ⟨257, true, (68367/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [36, 113, 9], ⟨39, true, (104171/250000)⟩⟩, ⟨.polynomial 40, [18, 5, 80], ⟨48, true, (393113/1000000)⟩⟩, ⟨.polynomial 41, [122, 115, 12], ⟨59, true, (176563/500000)⟩⟩, ⟨.polynomial 42, [117, 116, 8], ⟨79, true, (58417/200000)⟩⟩, ⟨.polynomial 43, [39, 117, 10], ⟨89, true, (477/1250)⟩⟩, ⟨.polynomial 44, [6, 110, 98], ⟨234, true, (148143/500000)⟩⟩, ⟨.polynomial 45, [7, 13, 95], ⟨235, true, (17001/50000)⟩⟩, ⟨.polynomial 46, [31, 109, 93], ⟨123, true, (70647/200000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (70647/200000)⟩, ⟨235, true, (17001/50000)⟩, ⟨234, true, (148143/500000)⟩, ⟨89, true, (477/1250)⟩, ⟨79, true, (58417/200000)⟩, ⟨59, true, (176563/500000)⟩, ⟨48, true, (393113/1000000)⟩, ⟨39, true, (104171/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨123, true, (70647/200000)⟩, ⟨235, true, (17001/50000)⟩, ⟨234, true, (148143/500000)⟩, ⟨89, true, (477/1250)⟩, ⟨79, true, (58417/200000)⟩, ⟨59, true, (176563/500000)⟩, ⟨48, true, (393113/1000000)⟩, ⟨39, true, (104171/250000)⟩, ⟨137, true, (21539/125000)⟩, ⟨178, true, (2629/20000)⟩, ⟨278, true, (139353/1000000)⟩, ⟨78, true, (170263/1000000)⟩, ⟨257, true, (68367/500000)⟩, ⟨379, true, (6197/50000)⟩, ⟨369, true, (172623/1000000)⟩, ⟨256, true, (83477/500000)⟩, ⟨479, true, (124757/1000000)⟩, ⟨147, true, (213147/1000000)⟩, ⟨47, true, (2597/20000)⟩, ⟨579, true, (143729/1000000)⟩, ⟨57, true, (23289/125000)⟩, ⟨46, true, (27167/250000)⟩, ⟨268, true, (156933/1000000)⟩, ⟨236, true, (33447/200000)⟩, ⟨389, true, (51181/500000)⟩, ⟨189, true, (2017/10000)⟩, ⟨179, true, (130863/1000000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨139, true, (246503/1000000)⟩, ⟨156, true, (407/2500)⟩, ⟨146, true, (189017/1000000)⟩, ⟨138, true, (136799/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨36, true, (151061/1000000)⟩, ⟨25, true, (122661/500000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨124, false, (43179/50000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨37, false, (447498750679/1000000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (249624693/400000000)⟩, ⟨349, true, (366635018919/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (494946570511/1000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨37, true, (19357285919/100000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10549874213/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 17, 19, 21, 23, 25, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 106, 108, 110, 112, 113, 114, 115, 116, 121, 123, 124, 126, 128, 129, 131, 132, 133, 134, 136, 137, 138, 139] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [12, 10, 68], ⟨258, true, (369087/1000000)⟩⟩, ⟨.polynomial 48, [89, 23, 68], ⟨128, true, (342933/1000000)⟩⟩, ⟨.polynomial 49, [81, 15, 21], ⟨359, true, (360669/1000000)⟩⟩, ⟨.polynomial 50, [20, 74, 12], ⟨148, true, (437597/1000000)⟩⟩, ⟨.polynomial 51, [75, 20, 69], ⟨489, true, (310757/1000000)⟩⟩, ⟨.polynomial 52, [75, 73, 14], ⟨158, true, (512121/1000000)⟩⟩, ⟨.polynomial 53, [74, 25, 71], ⟨589, true, (329729/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [71, 93, 101, 111, 108, 8, 4], ⟨356, true, (405837/1000000)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (405837/1000000)⟩, ⟨589, true, (329729/1000000)⟩, ⟨158, true, (512121/1000000)⟩, ⟨489, true, (310757/1000000)⟩, ⟨148, true, (437597/1000000)⟩, ⟨359, true, (360669/1000000)⟩, ⟨128, true, (342933/1000000)⟩, ⟨258, true, (369087/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [72, 94, 102, 112, 19, 18, 73], ⟨678, true, (59767/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [72, 88, 29, 109, 15, 91, 82], ⟨478, true, (124967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [72, 87, 106, 43, 109, 95, 85], ⟨456, true, (139199/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [73, 88, 107, 44, 16, 8, 80], ⟨569, true, (42433/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [74, 89, 108, 45, 16, 25, 38], ⟨679, true, (7501/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [75, 90, 109, 46, 16, 37, 38], ⟨689, true, (10401/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [72, 4, 25, 32, 19, 86, 7], ⟨579, true, (179321/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [72, 44, 111, 113, 121, 107, 106], ⟨246, true, (257411/1000000)⟩⟩]
def state7 : List Endpoint := [⟨246, true, (257411/1000000)⟩, ⟨579, true, (179321/1000000)⟩, ⟨689, true, (10401/62500)⟩, ⟨679, true, (7501/50000)⟩, ⟨569, true, (42433/250000)⟩, ⟨456, true, (139199/1000000)⟩, ⟨478, true, (124967/1000000)⟩, ⟨678, true, (59767/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [73, 45, 112, 114, 119, 15, 14], ⟨268, true, (88501/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [73, 85, 28, 37, 124, 18, 110], ⟨237, true, (8837/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [73, 6, 112, 116, 119, 25], ⟨36, true, (81833/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [74, 7, 113, 117, 116, 22], ⟨68, true, (34397/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [73, 103, 110, 2, 54, 121, 119], ⟨57, true, (33577/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [74, 104, 111, 3, 125, 2, 42], ⟨67, true, (53661/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [75, 105, 112, 4, 37, 14, 11], ⟨567, true, (91911/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [74, 100, 111, 46, 112, 104, 50], ⟨469, true, (101633/500000)⟩⟩]
def state8 : List Endpoint := [⟨469, true, (101633/500000)⟩, ⟨567, true, (91911/500000)⟩, ⟨67, true, (53661/500000)⟩, ⟨57, true, (33577/125000)⟩, ⟨68, true, (34397/250000)⟩, ⟨36, true, (81833/500000)⟩, ⟨237, true, (8837/62500)⟩, ⟨268, true, (88501/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 54, 112, 8, 117, 106, 55], ⟨368, true, (21211/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [72, 15, 35, 115, 114, 20], ⟨479, true, (539/4000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 1,9, true⟩, [73, 16, 36, 116, 113, 53, 51], ⟨179, true, (1637/10000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [70, 93, 113, 115, 117, 44, 1], ⟨467, true, (63371/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [69, 2, 41, 111, 28, 119, 115], ⟨127, true, (349349/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [69, 99, 37, 108, 111, 102, 25], ⟨478, true, (64853/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [68, 39, 0, 47, 32, 30, 123], ⟨237, true, (8777/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [68, 96, 5, 1, 137, 134, 133], ⟨27, true, (9771/62500)⟩⟩]
def state9 : List Endpoint := [⟨27, true, (9771/62500)⟩, ⟨237, true, (8777/50000)⟩, ⟨478, true, (64853/500000)⟩, ⟨127, true, (349349/1000000)⟩, ⟨467, true, (63371/500000)⟩, ⟨179, true, (1637/10000)⟩, ⟨479, true, (539/4000)⟩, ⟨368, true, (21211/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [69, 97, 6, 2, 116, 63, 60], ⟨137, true, (116307/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [68, 98, 18, 101, 134, 65, 40], ⟨37, true, (55749/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [69, 99, 19, 102, 26, 9, 48], ⟨367, true, (161313/1000000)⟩⟩, ⟨.polynomial 54, [16, 129, 49], ⟨39, true, (429289/1000000)⟩⟩, ⟨.polynomial 55, [57, 130, 12], ⟨49, true, (202467/500000)⟩⟩, ⟨.polynomial 56, [16, 48, 105], ⟨58, true, (531879/1000000)⟩⟩, ⟨.polynomial 57, [136, 132, 26], ⟨59, true, (88933/250000)⟩⟩, ⟨.polynomial 58, [17, 133, 26], ⟨79, true, (175171/500000)⟩⟩]
def state10 : List Endpoint := [⟨79, true, (175171/500000)⟩, ⟨59, true, (88933/250000)⟩, ⟨58, true, (531879/1000000)⟩, ⟨49, true, (202467/500000)⟩, ⟨39, true, (429289/1000000)⟩, ⟨367, true, (161313/1000000)⟩, ⟨37, true, (55749/250000)⟩, ⟨137, true, (116307/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨79, true, (175171/500000)⟩, ⟨59, true, (88933/250000)⟩, ⟨58, true, (531879/1000000)⟩, ⟨49, true, (202467/500000)⟩, ⟨39, true, (429289/1000000)⟩, ⟨367, true, (161313/1000000)⟩, ⟨37, true, (55749/250000)⟩, ⟨137, true, (116307/500000)⟩, ⟨27, true, (9771/62500)⟩, ⟨237, true, (8777/50000)⟩, ⟨478, true, (64853/500000)⟩, ⟨127, true, (349349/1000000)⟩, ⟨467, true, (63371/500000)⟩, ⟨179, true, (1637/10000)⟩, ⟨479, true, (539/4000)⟩, ⟨567, true, (91911/500000)⟩, ⟨57, true, (33577/125000)⟩, ⟨68, true, (34397/250000)⟩, ⟨268, true, (88501/500000)⟩, ⟨246, true, (257411/1000000)⟩, ⟨579, true, (179321/1000000)⟩, ⟨689, true, (10401/62500)⟩, ⟨456, true, (139199/1000000)⟩, ⟨678, true, (59767/500000)⟩, ⟨158, true, (512121/1000000)⟩, ⟨123, true, (70647/200000)⟩, ⟨178, true, (2629/20000)⟩, ⟨278, true, (139353/1000000)⟩, ⟨257, true, (68367/500000)⟩, ⟨379, true, (6197/50000)⟩, ⟨147, true, (213147/1000000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨156, true, (407/2500)⟩, ⟨146, true, (189017/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨124, false, (43179/50000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨37, false, (447498750679/1000000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (249624693/400000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10549874213/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 23, 24, 25, 26, 29, 31, 34, 40, 49, 50, 52, 53, 57, 67, 69, 70, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 139, 141, 142, 143, 144, 145, 146, 147] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [17, 92, 21], ⟨89, true, (99251/250000)⟩⟩, ⟨.polynomial 60, [10, 89, 82], ⟨234, true, (18077/50000)⟩⟩, ⟨.polynomial 61, [11, 30, 80], ⟨235, true, (202637/500000)⟩⟩, ⟨.polynomial 62, [91, 30, 13], ⟨248, true, (362059/1000000)⟩⟩, ⟨.polynomial 0, [90, 22, 71], ⟨128, true, (181501/500000)⟩⟩, ⟨.polynomial 63, [83, 10, 20], ⟨356, true, (87627/200000)⟩⟩, ⟨.polynomial 64, [84, 35, 26], ⟨359, true, (396261/1000000)⟩⟩, ⟨.polynomial 65, [37, 17, 33], ⟨148, true, (474303/1000000)⟩⟩]
def state11 : List Endpoint := [⟨148, true, (474303/1000000)⟩, ⟨359, true, (396261/1000000)⟩, ⟨356, true, (87627/200000)⟩, ⟨128, true, (181501/500000)⟩, ⟨248, true, (362059/1000000)⟩, ⟨235, true, (202637/500000)⟩, ⟨234, true, (18077/50000)⟩, ⟨89, true, (99251/250000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [20, 18, 31], ⟨468, true, (187991/500000)⟩⟩, ⟨.polynomial 67, [19, 23, 74], ⟨489, true, (22341/62500)⟩⟩, ⟨.polynomial 68, [25, 78, 33], ⟨568, true, (99089/250000)⟩⟩, ⟨.polynomial 2, [114, 12, 109, 108, 71], ⟨25, true, (254049/1000000)⟩⟩, ⟨.polynomial 3, [109, 104, 16, 107, 67], ⟨36, true, (41411/250000)⟩⟩, ⟨.polynomial 69, [11, 98, 38, 100, 61], ⟨239, true, (18301/62500)⟩⟩, ⟨.polynomial 7, [39, 94, 105, 96, 67], ⟨138, true, (148051/1000000)⟩⟩, ⟨.polynomial 70, [98, 22, 97, 93, 55], ⟨347, true, (10023/100000)⟩⟩]
def state12 : List Endpoint := [⟨347, true, (10023/100000)⟩, ⟨138, true, (148051/1000000)⟩, ⟨239, true, (18301/62500)⟩, ⟨36, true, (41411/250000)⟩, ⟨25, true, (254049/1000000)⟩, ⟨568, true, (99089/250000)⟩, ⟨489, true, (22341/62500)⟩, ⟨468, true, (187991/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [4, 9, 17, 13, 79], ⟨259, true, (280431/1000000)⟩⟩, ⟨.polynomial 10, [42, 86, 102, 96, 62], ⟨139, true, (25501/100000)⟩⟩, ⟨.polynomial 13, [13, 87, 103, 42, 63], ⟨189, true, (217647/1000000)⟩⟩, ⟨.polynomial 72, [53, 84, 18, 94, 73], ⟨389, true, (115461/1000000)⟩⟩, ⟨.polynomial 15, [45, 115, 96, 8, 106, 117, 77], ⟨236, true, (179297/1000000)⟩⟩, ⟨.polynomial 17, [96, 22, 86, 118, 1, 37, 77], ⟨379, true, (140737/1000000)⟩⟩, ⟨.polynomial 73, [118, 108, 44, 123, 117, 111, 67], ⟨46, true, (2197/20000)⟩⟩, ⟨.polynomial 74, [118, 18, 12, 124, 25, 109, 68], ⟨68, true, (73981/500000)⟩⟩]
def state13 : List Endpoint := [⟨68, true, (73981/500000)⟩, ⟨46, true, (2197/20000)⟩, ⟨379, true, (140737/1000000)⟩, ⟨236, true, (179297/1000000)⟩, ⟨389, true, (115461/1000000)⟩, ⟨189, true, (217647/1000000)⟩, ⟨139, true, (25501/100000)⟩, ⟨259, true, (280431/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 22, [126, 102, 112, 121, 32, 107, 76], ⟨47, true, (13749/100000)⟩⟩, ⟨.polynomial 75, [0, 18, 25, 108, 28, 103, 88], ⟨479, true, (31293/200000)⟩⟩, ⟨.polynomial 24, [115, 104, 37, 109, 114, 105, 78], ⟨147, true, (112857/500000)⟩⟩, ⟨.polynomial 26, [92, 106, 8, 105, 40, 104, 66], ⟨178, true, (68579/500000)⟩⟩, ⟨.polynomial 28, [123, 10, 120, 107, 29, 104, 90], ⟨569, true, (89759/500000)⟩⟩, ⟨.polynomial 76, [119, 36, 102, 54, 117, 108, 71], ⟨257, true, (38999/250000)⟩⟩, ⟨.polynomial 77, [26, 12, 20, 55, 117, 15, 72], ⟨289, true, (163449/500000)⟩⟩, ⟨.polynomial 78, [100, 10, 116, 25, 14, 107, 76], ⟨369, true, (203297/1000000)⟩⟩]
def state14 : List Endpoint := [⟨369, true, (203297/1000000)⟩, ⟨289, true, (163449/500000)⟩, ⟨257, true, (38999/250000)⟩, ⟨569, true, (89759/500000)⟩, ⟨178, true, (68579/500000)⟩, ⟨147, true, (112857/500000)⟩, ⟨479, true, (31293/200000)⟩, ⟨47, true, (13749/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [135, 3, 18, 127, 130, 26, 92], ⟨256, true, (50803/250000)⟩⟩, ⟨.polynomial 80, [25, 111, 18, 106, 113, 103, 75], ⟨578, true, (98001/1000000)⟩⟩, ⟨.polynomial 81, [114, 120, 30, 110, 125, 67, 87], ⟨168, true, (97627/1000000)⟩⟩, ⟨.polynomial 32, [66, 53, 120, 26, 122, 0, 83], ⟨689, true, (48593/250000)⟩⟩, ⟨.polynomial 34, [133, 101, 37, 111, 40, 2, 75], ⟨78, true, (195641/1000000)⟩⟩, ⟨.polynomial 35, [35, 9, 126, 112, 62, 47, 79], ⟨278, true, (177621/1000000)⟩⟩, ⟨.polynomial 82, [127, 103, 69, 0, 123, 48, 84], ⟨178, true, (35143/250000)⟩⟩, ⟨.polynomial 39, [26, 131, 7], ⟨39, true, (461941/1000000)⟩⟩]
def state15 : List Endpoint := [⟨39, true, (461941/1000000)⟩, ⟨178, true, (35143/250000)⟩, ⟨278, true, (177621/1000000)⟩, ⟨78, true, (195641/1000000)⟩, ⟨689, true, (48593/250000)⟩, ⟨168, true, (97627/1000000)⟩, ⟨578, true, (98001/1000000)⟩, ⟨256, true, (50803/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨39, true, (461941/1000000)⟩, ⟨178, true, (35143/250000)⟩, ⟨278, true, (177621/1000000)⟩, ⟨78, true, (195641/1000000)⟩, ⟨689, true, (48593/250000)⟩, ⟨168, true, (97627/1000000)⟩, ⟨578, true, (98001/1000000)⟩, ⟨256, true, (50803/250000)⟩, ⟨369, true, (203297/1000000)⟩, ⟨289, true, (163449/500000)⟩, ⟨257, true, (38999/250000)⟩, ⟨569, true, (89759/500000)⟩, ⟨147, true, (112857/500000)⟩, ⟨479, true, (31293/200000)⟩, ⟨47, true, (13749/100000)⟩, ⟨68, true, (73981/500000)⟩, ⟨46, true, (2197/20000)⟩, ⟨379, true, (140737/1000000)⟩, ⟨189, true, (217647/1000000)⟩, ⟨139, true, (25501/100000)⟩, ⟨347, true, (10023/100000)⟩, ⟨138, true, (148051/1000000)⟩, ⟨36, true, (41411/250000)⟩, ⟨25, true, (254049/1000000)⟩, ⟨79, true, (175171/500000)⟩, ⟨37, true, (55749/250000)⟩, ⟨137, true, (116307/500000)⟩, ⟨27, true, (9771/62500)⟩, ⟨237, true, (8777/50000)⟩, ⟨478, true, (64853/500000)⟩, ⟨127, true, (349349/1000000)⟩, ⟨179, true, (1637/10000)⟩, ⟨57, true, (33577/125000)⟩, ⟨246, true, (257411/1000000)⟩, ⟨579, true, (179321/1000000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨156, true, (407/2500)⟩, ⟨146, true, (189017/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨124, false, (43179/50000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨37, false, (447498750679/1000000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (249624693/400000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (10549874213/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25, 27, 28, 40, 46, 47, 48, 49, 50, 51, 53, 56, 59, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 142, 143] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [14, 3, 29], ⟨48, true, (462837/1000000)⟩⟩, ⟨.polynomial 41, [97, 94, 12], ⟨59, true, (182759/500000)⟩⟩, ⟨.polynomial 83, [34, 5, 8], ⟨58, true, (281129/500000)⟩⟩, ⟨.polynomial 43, [18, 96, 7], ⟨89, true, (217667/500000)⟩⟩, ⟨.polynomial 44, [32, 93, 24], ⟨234, true, (36877/100000)⟩⟩, ⟨.polynomial 45, [33, 15, 85], ⟨235, true, (53067/125000)⟩⟩, ⟨.polynomial 84, [95, 8, 35], ⟨248, true, (400327/1000000)⟩⟩, ⟨.polynomial 47, [17, 9, 13], ⟨258, true, (215809/500000)⟩⟩]
def state16 : List Endpoint := [⟨258, true, (215809/500000)⟩, ⟨248, true, (400327/1000000)⟩, ⟨235, true, (53067/125000)⟩, ⟨234, true, (36877/100000)⟩, ⟨89, true, (217667/500000)⟩, ⟨58, true, (281129/500000)⟩, ⟨59, true, (182759/500000)⟩, ⟨48, true, (462837/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 85, [28, 25, 21], ⟨349, true, (49679/125000)⟩⟩, ⟨.polynomial 49, [89, 26, 43], ⟨359, true, (206529/500000)⟩⟩, ⟨.polynomial 50, [22, 39, 11], ⟨148, true, (61999/125000)⟩⟩, ⟨.polynomial 51, [40, 24, 80], ⟨489, true, (379171/1000000)⟩⟩, ⟨.polynomial 52, [84, 18, 13], ⟨158, true, (131561/250000)⟩⟩, ⟨.polynomial 53, [19, 47, 82], ⟨589, true, (185161/500000)⟩⟩, ⟨.polynomial 86, [9], ⟨123, true, (36877/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [83, 100, 108, 116, 113, 9, 5], ⟨356, true, (461229/1000000)⟩⟩]
def state17 : List Endpoint := [⟨356, true, (461229/1000000)⟩, ⟨123, true, (36877/100000)⟩, ⟨589, true, (185161/500000)⟩, ⟨158, true, (131561/250000)⟩, ⟨489, true, (379171/1000000)⟩, ⟨148, true, (61999/125000)⟩, ⟨359, true, (206529/500000)⟩, ⟨349, true, (49679/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [83, 96, 48, 41, 15, 98, 90], ⟨478, true, (66197/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [83, 95, 112, 39, 114, 101, 93], ⟨456, true, (27883/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [84, 96, 113, 40, 42, 35, 49], ⟨679, true, (35431/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [81, 2, 22, 33, 17, 92, 5], ⟨579, true, (194283/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [81, 56, 115, 116, 123, 14, 5], ⟨236, true, (181291/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [82, 57, 116, 117, 48, 31, 51], ⟨267, true, (2878/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [81, 33, 115, 118, 120, 22], ⟨36, true, (17077/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [82, 34, 116, 119, 20, 19], ⟨68, true, (39147/250000)⟩⟩]
def state18 : List Endpoint := [⟨68, true, (39147/250000)⟩, ⟨36, true, (17077/100000)⟩, ⟨267, true, (2878/15625)⟩, ⟨236, true, (181291/1000000)⟩, ⟨579, true, (194283/1000000)⟩, ⟨679, true, (35431/200000)⟩, ⟨456, true, (27883/200000)⟩, ⟨478, true, (66197/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [83, 35, 117, 120, 124, 16, 33], ⟨268, true, (47537/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [82, 45, 114, 53, 48, 123, 122], ⟨57, true, (270623/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [83, 46, 115, 54, 33, 10, 8], ⟨567, true, (24827/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [83, 107, 37, 55, 128, 4, 123], ⟨67, true, (4403/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [84, 108, 38, 56, 21, 110, 102], ⟨478, true, (133229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [84, 107, 116, 8, 117, 20, 64], ⟨469, true, (103967/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [82, 67, 117, 63, 122, 112, 51], ⟨368, true, (109409/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 1,9, true⟩, [82, 2, 33, 120, 117, 66, 49], ⟨179, true, (168281/1000000)⟩⟩]
def state19 : List Endpoint := [⟨179, true, (168281/1000000)⟩, ⟨368, true, (109409/1000000)⟩, ⟨469, true, (103967/500000)⟩, ⟨478, true, (133229/1000000)⟩, ⟨67, true, (4403/40000)⟩, ⟨567, true, (24827/125000)⟩, ⟨57, true, (270623/1000000)⟩, ⟨268, true, (47537/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨179, true, (168281/1000000)⟩, ⟨368, true, (109409/1000000)⟩, ⟨469, true, (103967/500000)⟩, ⟨67, true, (4403/40000)⟩, ⟨567, true, (24827/125000)⟩, ⟨57, true, (270623/1000000)⟩, ⟨268, true, (47537/250000)⟩, ⟨68, true, (39147/250000)⟩, ⟨36, true, (17077/100000)⟩, ⟨267, true, (2878/15625)⟩, ⟨579, true, (194283/1000000)⟩, ⟨679, true, (35431/200000)⟩, ⟨123, true, (36877/100000)⟩, ⟨158, true, (131561/250000)⟩, ⟨489, true, (379171/1000000)⟩, ⟨148, true, (61999/125000)⟩, ⟨349, true, (49679/125000)⟩, ⟨248, true, (400327/1000000)⟩, ⟨234, true, (36877/100000)⟩, ⟨59, true, (182759/500000)⟩, ⟨178, true, (35143/250000)⟩, ⟨278, true, (177621/1000000)⟩, ⟨78, true, (195641/1000000)⟩, ⟨689, true, (48593/250000)⟩, ⟨168, true, (97627/1000000)⟩, ⟨578, true, (98001/1000000)⟩, ⟨369, true, (203297/1000000)⟩, ⟨257, true, (38999/250000)⟩, ⟨147, true, (112857/500000)⟩, ⟨479, true, (31293/200000)⟩, ⟨46, true, (2197/20000)⟩, ⟨379, true, (140737/1000000)⟩, ⟨139, true, (25501/100000)⟩, ⟨347, true, (10023/100000)⟩, ⟨138, true, (148051/1000000)⟩, ⟨137, true, (116307/500000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨124, false, (43179/50000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨37, false, (447498750679/1000000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (249624693/400000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (10549874213/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 19, 20, 21, 23, 25, 27, 30, 33, 34, 35, 36, 37, 38, 40, 42, 44, 45, 48, 49, 51, 52, 53, 58, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [47, 70, 85, 87, 18, 83, 16], ⟨346, true, (213917/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [48, 71, 86, 88, 18, 16, 15], ⟨468, true, (50991/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 31, 33, 35, 80, 39, 72], ⟨167, true, (55519/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 75, 38, 83, 85, 77, 18], ⟨478, true, (67963/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [46, 24, 0, 32, 22, 16, 96], ⟨237, true, (49267/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [46, 74, 34, 1, 107, 105, 104], ⟨27, true, (158093/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [47, 75, 35, 2, 89, 40, 38], ⟨137, true, (242679/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [48, 76, 36, 3, 6, 8, 33], ⟨367, true, (22207/125000)⟩⟩]
def state20 : List Endpoint := [⟨367, true, (22207/125000)⟩, ⟨137, true, (242679/1000000)⟩, ⟨27, true, (158093/1000000)⟩, ⟨237, true, (49267/250000)⟩, ⟨478, true, (67963/500000)⟩, ⟨167, true, (55519/500000)⟩, ⟨468, true, (50991/125000)⟩, ⟨346, true, (213917/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 54, [16, 101, 34], ⟨39, true, (467067/1000000)⟩⟩, ⟨.polynomial 55, [39, 102, 11], ⟨49, true, (12837/31250)⟩⟩, ⟨.polynomial 56, [15, 32, 35], ⟨58, true, (112853/200000)⟩⟩, ⟨.polynomial 58, [14, 104, 22], ⟨79, true, (38023/100000)⟩⟩, ⟨.polynomial 59, [19, 105, 35], ⟨89, true, (11099/25000)⟩⟩, ⟨.polynomial 60, [8, 102, 46], ⟨234, true, (195149/500000)⟩⟩, ⟨.polynomial 61, [9, 41, 94], ⟨235, true, (27879/62500)⟩⟩, ⟨.polynomial 62, [104, 36, 11], ⟨248, true, (406547/1000000)⟩⟩]
def state21 : List Endpoint := [⟨248, true, (406547/1000000)⟩, ⟨235, true, (27879/62500)⟩, ⟨234, true, (195149/500000)⟩, ⟨89, true, (11099/25000)⟩, ⟨79, true, (38023/100000)⟩, ⟨58, true, (112853/200000)⟩, ⟨49, true, (12837/31250)⟩, ⟨39, true, (467067/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 87, [103, 25, 13], ⟨127, true, (38823/100000)⟩⟩, ⟨.polynomial 0, [104, 23, 41], ⟨128, true, (15231/40000)⟩⟩, ⟨.polynomial 63, [98, 10, 22], ⟨356, true, (58659/125000)⟩⟩, ⟨.polynomial 64, [99, 50, 29], ⟨359, true, (21401/50000)⟩⟩, ⟨.polynomial 67, [16, 49, 89], ⟨489, true, (385391/1000000)⟩⟩, ⟨.polynomial 2, [124, 40, 120, 119, 85], ⟨25, true, (127581/500000)⟩⟩, ⟨.polynomial 3, [120, 115, 13, 118, 81], ⟨36, true, (85787/500000)⟩⟩, ⟨.polynomial 4, [119, 10, 12, 116, 82], ⟨68, true, (158257/1000000)⟩⟩]
def state22 : List Endpoint := [⟨68, true, (158257/1000000)⟩, ⟨36, true, (85787/500000)⟩, ⟨25, true, (127581/500000)⟩, ⟨489, true, (385391/1000000)⟩, ⟨359, true, (21401/50000)⟩, ⟨356, true, (58659/125000)⟩, ⟨128, true, (15231/40000)⟩, ⟨127, true, (38823/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 88, [62, 55, 15, 101, 89], ⟨389, true, (25333/200000)⟩⟩, ⟨.polynomial 89, [10, 57, 37, 5, 69], ⟨239, true, (311073/1000000)⟩⟩, ⟨.polynomial 90, [38, 103, 118, 19, 80], ⟨138, true, (152027/1000000)⟩⟩, ⟨.polynomial 70, [111, 20, 110, 107, 71], ⟨347, true, (101693/1000000)⟩⟩, ⟨.polynomial 71, [6, 8, 47, 13, 95], ⟨259, true, (311837/1000000)⟩⟩, ⟨.polynomial 10, [41, 100, 115, 110, 78], ⟨139, true, (25679/100000)⟩⟩, ⟨.polynomial 13, [12, 101, 116, 43, 79], ⟨189, true, (224539/1000000)⟩⟩, ⟨.polynomial 15, [43, 127, 109, 9, 118, 129, 92], ⟨236, true, (181717/1000000)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (181717/1000000)⟩, ⟨189, true, (224539/1000000)⟩, ⟨139, true, (25679/100000)⟩, ⟨259, true, (311837/1000000)⟩, ⟨347, true, (101693/1000000)⟩, ⟨138, true, (152027/1000000)⟩, ⟨239, true, (311073/1000000)⟩, ⟨389, true, (25333/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨236, true, (181717/1000000)⟩, ⟨189, true, (224539/1000000)⟩, ⟨139, true, (25679/100000)⟩, ⟨259, true, (311837/1000000)⟩, ⟨347, true, (101693/1000000)⟩, ⟨138, true, (152027/1000000)⟩, ⟨239, true, (311073/1000000)⟩, ⟨389, true, (25333/200000)⟩, ⟨68, true, (158257/1000000)⟩, ⟨36, true, (85787/500000)⟩, ⟨25, true, (127581/500000)⟩, ⟨489, true, (385391/1000000)⟩, ⟨359, true, (21401/50000)⟩, ⟨356, true, (58659/125000)⟩, ⟨127, true, (38823/100000)⟩, ⟨248, true, (406547/1000000)⟩, ⟨234, true, (195149/500000)⟩, ⟨79, true, (38023/100000)⟩, ⟨49, true, (12837/31250)⟩, ⟨39, true, (467067/1000000)⟩, ⟨137, true, (242679/1000000)⟩, ⟨27, true, (158093/1000000)⟩, ⟨237, true, (49267/250000)⟩, ⟨478, true, (67963/500000)⟩, ⟨468, true, (50991/125000)⟩, ⟨179, true, (168281/1000000)⟩, ⟨57, true, (270623/1000000)⟩, ⟨268, true, (47537/250000)⟩, ⟨579, true, (194283/1000000)⟩, ⟨123, true, (36877/100000)⟩, ⟨59, true, (182759/500000)⟩, ⟨178, true, (35143/250000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨124, false, (43179/50000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (249624693/400000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (10549874213/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 22, 23, 25, 26, 27, 28, 30, 32, 37, 38, 42, 44, 51, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 17, [72, 30, 64, 93, 7, 26, 56], ⟨379, true, (145539/1000000)⟩⟩, ⟨.polynomial 91, [77, 89, 74, 31, 14, 90, 61], ⟨156, true, (1037/6250)⟩⟩, ⟨.polynomial 92, [77, 17, 74, 88, 76, 86, 55], ⟨578, true, (52139/500000)⟩⟩, ⟨.polynomial 22, [100, 78, 87, 96, 24, 82, 55], ⟨47, true, (34451/250000)⟩⟩, ⟨.polynomial 75, [0, 16, 21, 83, 22, 79, 66], ⟨479, true, (41647/250000)⟩⟩, ⟨.polynomial 24, [90, 80, 19, 84, 89, 81, 57], ⟨147, true, (11633/50000)⟩⟩, ⟨.polynomial 28, [97, 8, 94, 82, 36, 79, 67], ⟨569, true, (453/2500)⟩⟩, ⟨.polynomial 76, [93, 27, 77, 36, 91, 83, 49], ⟨257, true, (19983/125000)⟩⟩]
def state24 : List Endpoint := [⟨257, true, (19983/125000)⟩, ⟨569, true, (453/2500)⟩, ⟨147, true, (11633/50000)⟩, ⟨479, true, (41647/250000)⟩, ⟨47, true, (34451/250000)⟩, ⟨578, true, (52139/500000)⟩, ⟨156, true, (1037/6250)⟩, ⟨379, true, (145539/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 77, [23, 10, 19, 37, 91, 13, 50], ⟨289, true, (361213/1000000)⟩⟩, ⟨.polynomial 78, [75, 9, 90, 22, 12, 82, 54], ⟨369, true, (217877/1000000)⟩⟩, ⟨.polynomial 79, [108, 3, 16, 101, 104, 23, 70], ⟨256, true, (27013/125000)⟩⟩, ⟨.polynomial 81, [88, 93, 26, 84, 98, 44, 64], ⟨168, true, (104371/1000000)⟩⟩, ⟨.polynomial 32, [44, 39, 93, 36, 95, 0, 60], ⟨689, true, (41971/200000)⟩⟩, ⟨.polynomial 34, [106, 77, 43, 85, 32, 10, 52], ⟨78, true, (206707/1000000)⟩⟩, ⟨.polynomial 35, [30, 45, 99, 86, 43, 37, 56], ⟨278, true, (188721/1000000)⟩⟩, ⟨.polynomial 82, [100, 79, 47, 0, 96, 38, 61], ⟨178, true, (144293/1000000)⟩⟩]
def state25 : List Endpoint := [⟨178, true, (144293/1000000)⟩, ⟨278, true, (188721/1000000)⟩, ⟨78, true, (206707/1000000)⟩, ⟨689, true, (41971/200000)⟩, ⟨168, true, (104371/1000000)⟩, ⟨256, true, (27013/125000)⟩, ⟨369, true, (217877/1000000)⟩, ⟨289, true, (361213/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [25, 104, 6], ⟨39, true, (482451/1000000)⟩⟩, ⟨.polynomial 41, [108, 105, 10], ⟨59, true, (459/1250)⟩⟩, ⟨.polynomial 83, [44, 4, 15], ⟨58, true, (72701/125000)⟩⟩, ⟨.polynomial 43, [27, 107, 6], ⟨89, true, (57639/125000)⟩⟩, ⟨.polynomial 44, [42, 104, 24], ⟨234, true, (391761/1000000)⟩⟩, ⟨.polynomial 45, [43, 13, 96], ⟨235, true, (112483/250000)⟩⟩, ⟨.polynomial 47, [14, 7, 19], ⟨258, true, (452863/1000000)⟩⟩, ⟨.polynomial 85, [27, 22, 18], ⟨349, true, (20691/50000)⟩⟩]
def state26 : List Endpoint := [⟨349, true, (20691/50000)⟩, ⟨258, true, (452863/1000000)⟩, ⟨235, true, (112483/250000)⟩, ⟨234, true, (391761/1000000)⟩, ⟨89, true, (57639/125000)⟩, ⟨58, true, (72701/125000)⟩, ⟨59, true, (459/1250)⟩, ⟨39, true, (482451/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 49, [99, 23, 52], ⟨359, true, (216411/500000)⟩⟩, ⟨.polynomial 50, [19, 48, 9], ⟨148, true, (512879/1000000)⟩⟩, ⟨.polynomial 52, [93, 23, 10], ⟨158, true, (268121/500000)⟩⟩, ⟨.polynomial 53, [24, 55, 91], ⟨589, true, (391561/1000000)⟩⟩, ⟨.polynomial 86, [7], ⟨123, true, (391761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [92, 109, 117, 125, 122, 7, 4], ⟨356, true, (11949/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [93, 110, 118, 126, 16, 15, 94], ⟨678, true, (68977/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [92, 104, 121, 40, 123, 110, 102], ⟨456, true, (139503/1000000)⟩⟩]
def state27 : List Endpoint := [⟨456, true, (139503/1000000)⟩, ⟨678, true, (68977/500000)⟩, ⟨356, true, (11949/25000)⟩, ⟨123, true, (391761/1000000)⟩, ⟨589, true, (391561/1000000)⟩, ⟨158, true, (268121/500000)⟩, ⟨148, true, (512879/1000000)⟩, ⟨359, true, (216411/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [93, 105, 122, 41, 14, 7, 98], ⟨569, true, (182267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [94, 106, 123, 42, 50, 32, 58], ⟨679, true, (92879/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [92, 57, 20, 30, 16, 102, 6], ⟨579, true, (100011/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [92, 33, 125, 126, 133, 13, 6], ⟨236, true, (94163/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [93, 34, 126, 127, 57, 28, 50], ⟨267, true, (2997/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [92, 4, 125, 128, 130, 20], ⟨36, true, (173989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [93, 5, 126, 129, 19, 18], ⟨68, true, (20459/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [94, 6, 127, 130, 134, 16, 30], ⟨268, true, (198869/1000000)⟩⟩]
def state28 : List Endpoint := [⟨268, true, (198869/1000000)⟩, ⟨68, true, (20459/125000)⟩, ⟨36, true, (173989/1000000)⟩, ⟨267, true, (2997/15625)⟩, ⟨236, true, (94163/500000)⟩, ⟨579, true, (100011/500000)⟩, ⟨679, true, (92879/500000)⟩, ⟨569, true, (182267/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨268, true, (198869/1000000)⟩, ⟨68, true, (20459/125000)⟩, ⟨36, true, (173989/1000000)⟩, ⟨267, true, (2997/15625)⟩, ⟨236, true, (94163/500000)⟩, ⟨579, true, (100011/500000)⟩, ⟨679, true, (92879/500000)⟩, ⟨569, true, (182267/1000000)⟩, ⟨456, true, (139503/1000000)⟩, ⟨678, true, (68977/500000)⟩, ⟨356, true, (11949/25000)⟩, ⟨123, true, (391761/1000000)⟩, ⟨158, true, (268121/500000)⟩, ⟨148, true, (512879/1000000)⟩, ⟨349, true, (20691/50000)⟩, ⟨258, true, (452863/1000000)⟩, ⟨234, true, (391761/1000000)⟩, ⟨39, true, (482451/1000000)⟩, ⟨178, true, (144293/1000000)⟩, ⟨278, true, (188721/1000000)⟩, ⟨689, true, (41971/200000)⟩, ⟨168, true, (104371/1000000)⟩, ⟨256, true, (27013/125000)⟩, ⟨369, true, (217877/1000000)⟩, ⟨289, true, (361213/1000000)⟩, ⟨257, true, (19983/125000)⟩, ⟨147, true, (11633/50000)⟩, ⟨479, true, (41647/250000)⟩, ⟨578, true, (52139/500000)⟩, ⟨379, true, (145539/1000000)⟩, ⟨189, true, (224539/1000000)⟩, ⟨139, true, (25679/100000)⟩, ⟨347, true, (101693/1000000)⟩, ⟨138, true, (152027/1000000)⟩, ⟨389, true, (25333/200000)⟩, ⟨25, true, (127581/500000)⟩, ⟨137, true, (242679/1000000)⟩, ⟨237, true, (49267/250000)⟩, ⟨478, true, (67963/500000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (10549874213/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 19, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34, 35, 37, 39, 41, 42, 44, 45, 47, 50, 60, 62, 63, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [59, 32, 89, 37, 35, 98, 97], ⟨57, true, (135473/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [60, 33, 90, 38, 23, 11, 9], ⟨567, true, (101751/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [60, 83, 27, 39, 103, 4, 98], ⟨67, true, (111223/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 1,9, true⟩, [57, 41, 22, 92, 89, 42, 33], ⟨179, true, (10627/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [54, 75, 89, 91, 20, 87, 18], ⟨346, true, (444657/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [55, 76, 90, 92, 97, 38, 39], ⟨368, true, (56159/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 33, 35, 38, 85, 46, 77], ⟨167, true, (55827/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [54, 80, 43, 88, 89, 82, 20], ⟨478, true, (5509/40000)⟩⟩]
def state29 : List Endpoint := [⟨478, true, (5509/40000)⟩, ⟨167, true, (55827/500000)⟩, ⟨368, true, (56159/500000)⟩, ⟨346, true, (444657/1000000)⟩, ⟨179, true, (10627/62500)⟩, ⟨67, true, (111223/1000000)⟩, ⟨567, true, (101751/500000)⟩, ⟨57, true, (135473/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [53, 26, 0, 34, 24, 19, 100], ⟨237, true, (51999/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [53, 79, 36, 1, 111, 109, 108], ⟨27, true, (158601/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [54, 80, 37, 2, 93, 43, 41], ⟨137, true, (122941/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [55, 81, 38, 3, 6, 5, 34], ⟨367, true, (18551/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [54, 82, 17, 40, 110, 53, 29], ⟨37, true, (12001/50000)⟩⟩, ⟨.polynomial 54, [15, 106, 36], ⟨39, true, (242433/500000)⟩⟩, ⟨.polynomial 57, [110, 107, 21], ⟨59, true, (368267/1000000)⟩⟩, ⟨.polynomial 58, [12, 108, 21], ⟨79, true, (389981/1000000)⟩⟩]
def state30 : List Endpoint := [⟨79, true, (389981/1000000)⟩, ⟨59, true, (368267/1000000)⟩, ⟨39, true, (242433/500000)⟩, ⟨37, true, (12001/50000)⟩, ⟨367, true, (18551/100000)⟩, ⟨137, true, (122941/500000)⟩, ⟨27, true, (158601/1000000)⟩, ⟨237, true, (51999/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 59, [17, 109, 36], ⟨89, true, (466527/1000000)⟩⟩, ⟨.polynomial 60, [8, 106, 49], ⟨234, true, (402689/1000000)⟩⟩, ⟨.polynomial 61, [9, 43, 99], ⟨235, true, (23043/50000)⟩⟩, ⟨.polynomial 62, [108, 38, 11], ⟨248, true, (209723/500000)⟩⟩, ⟨.polynomial 87, [107, 23, 13], ⟨127, true, (198231/500000)⟩⟩, ⟨.polynomial 0, [108, 21, 42], ⟨128, true, (4953/12500)⟩⟩, ⟨.polynomial 93, [103, 11, 95], ⟨135, true, (626553/1000000)⟩⟩, ⟨.polynomial 63, [104, 11, 21], ⟨356, true, (120503/250000)⟩⟩]
def state31 : List Endpoint := [⟨356, true, (120503/250000)⟩, ⟨135, true, (626553/1000000)⟩, ⟨128, true, (4953/12500)⟩, ⟨127, true, (198231/500000)⟩, ⟨248, true, (209723/500000)⟩, ⟨235, true, (23043/50000)⟩, ⟨234, true, (402689/1000000)⟩, ⟨89, true, (466527/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 64, [105, 53, 29], ⟨359, true, (438561/1000000)⟩⟩, ⟨.polynomial 65, [51, 17, 43], ⟨148, true, (257339/500000)⟩⟩, ⟨.polynomial 67, [18, 53, 96], ⟨489, true, (397313/1000000)⟩⟩, ⟨.polynomial 68, [25, 55, 36], ⟨568, true, (222867/500000)⟩⟩, ⟨.polynomial 94, [56, 33, 98], ⟨589, true, (3973/10000)⟩⟩, ⟨.polynomial 2, [132, 14, 128, 127, 95], ⟨25, true, (10219/40000)⟩⟩, ⟨.polynomial 3, [128, 123, 16, 126, 91], ⟨36, true, (5449/31250)⟩⟩, ⟨.polynomial 95, [134, 119, 130, 13, 86], ⟨24, true, (214463/1000000)⟩⟩]
def state32 : List Endpoint := [⟨24, true, (214463/1000000)⟩, ⟨36, true, (5449/31250)⟩, ⟨25, true, (10219/40000)⟩, ⟨589, true, (3973/10000)⟩, ⟨568, true, (222867/500000)⟩, ⟨489, true, (397313/1000000)⟩, ⟨148, true, (257339/500000)⟩, ⟨359, true, (438561/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨24, true, (214463/1000000)⟩, ⟨36, true, (5449/31250)⟩, ⟨25, true, (10219/40000)⟩, ⟨589, true, (3973/10000)⟩, ⟨568, true, (222867/500000)⟩, ⟨489, true, (397313/1000000)⟩, ⟨148, true, (257339/500000)⟩, ⟨359, true, (438561/1000000)⟩, ⟨356, true, (120503/250000)⟩, ⟨135, true, (626553/1000000)⟩, ⟨128, true, (4953/12500)⟩, ⟨127, true, (198231/500000)⟩, ⟨248, true, (209723/500000)⟩, ⟨235, true, (23043/50000)⟩, ⟨234, true, (402689/1000000)⟩, ⟨89, true, (466527/1000000)⟩, ⟨79, true, (389981/1000000)⟩, ⟨59, true, (368267/1000000)⟩, ⟨39, true, (242433/500000)⟩, ⟨37, true, (12001/50000)⟩, ⟨137, true, (122941/500000)⟩, ⟨27, true, (158601/1000000)⟩, ⟨237, true, (51999/250000)⟩, ⟨478, true, (5509/40000)⟩, ⟨179, true, (10627/62500)⟩, ⟨57, true, (135473/500000)⟩, ⟨268, true, (198869/1000000)⟩, ⟨236, true, (94163/500000)⟩, ⟨579, true, (100011/500000)⟩, ⟨123, true, (391761/1000000)⟩, ⟨158, true, (268121/500000)⟩, ⟨258, true, (452863/1000000)⟩, ⟨178, true, (144293/1000000)⟩, ⟨289, true, (361213/1000000)⟩, ⟨139, true, (25679/100000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 28, 31, 32, 36, 37, 43, 44, 47, 50, 56, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 89, [13, 34, 29, 7, 43], ⟨239, true, (66467/200000)⟩⟩, ⟨.polynomial 90, [30, 75, 89, 21, 53], ⟨138, true, (7927/50000)⟩⟩, ⟨.polynomial 71, [4, 9, 19, 15, 66], ⟨259, true, (2017/6250)⟩⟩, ⟨.polynomial 10, [32, 71, 85, 12, 51], ⟨139, true, (260281/1000000)⟩⟩, ⟨.polynomial 13, [14, 72, 86, 34, 52], ⟨189, true, (57437/250000)⟩⟩, ⟨.polynomial 96, [24, 71, 21, 79, 61], ⟨379, true, (9257/62500)⟩⟩, ⟨.polynomial 72, [43, 72, 21, 80, 62], ⟨389, true, (65903/500000)⟩⟩, ⟨.polynomial 97, [38, 96, 10, 104, 40, 99, 54], ⟨68, true, (20657/125000)⟩⟩]
def state33 : List Endpoint := [⟨68, true, (20657/125000)⟩, ⟨389, true, (65903/500000)⟩, ⟨379, true, (9257/62500)⟩, ⟨189, true, (57437/250000)⟩, ⟨139, true, (260281/1000000)⟩, ⟨259, true, (2017/6250)⟩, ⟨138, true, (7927/50000)⟩, ⟨239, true, (66467/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 91, [17, 97, 83, 25, 16, 98, 70], ⟨156, true, (33593/200000)⟩⟩, ⟨.polynomial 92, [86, 21, 83, 96, 85, 94, 64], ⟨578, true, (53117/500000)⟩⟩, ⟨.polynomial 22, [10, 87, 95, 104, 31, 90, 64], ⟨47, true, (138349/1000000)⟩⟩, ⟨.polynomial 24, [97, 88, 22, 91, 96, 20, 65], ⟨147, true, (234457/1000000)⟩⟩, ⟨.polynomial 28, [104, 8, 101, 21, 29, 87, 75], ⟨569, true, (182469/1000000)⟩⟩, ⟨.polynomial 76, [100, 33, 85, 42, 98, 22, 58], ⟨257, true, (163307/1000000)⟩⟩, ⟨.polynomial 77, [26, 10, 19, 43, 98, 12, 59], ⟨289, true, (192829/500000)⟩⟩, ⟨.polynomial 78, [83, 42, 97, 23, 12, 90, 63], ⟨369, true, (224261/1000000)⟩⟩]
def state34 : List Endpoint := [⟨369, true, (224261/1000000)⟩, ⟨289, true, (192829/500000)⟩, ⟨257, true, (163307/1000000)⟩, ⟨569, true, (182469/1000000)⟩, ⟨147, true, (234457/1000000)⟩, ⟨47, true, (138349/1000000)⟩, ⟨578, true, (53117/500000)⟩, ⟨156, true, (33593/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 98, [89, 90, 22, 93, 87, 36, 55], ⟨347, true, (51711/500000)⟩⟩, ⟨.polynomial 99, [20, 6, 32, 89, 34, 40, 75], ⟨479, true, (42881/250000)⟩⟩, ⟨.polynomial 79, [116, 5, 17, 110, 113, 26, 80], ⟨256, true, (223013/1000000)⟩⟩, ⟨.polynomial 81, [97, 102, 31, 94, 107, 55, 74], ⟨168, true, (53163/500000)⟩⟩, ⟨.polynomial 100, [88, 46, 102, 24, 17, 0, 68], ⟨689, true, (218297/1000000)⟩⟩, ⟨.polynomial 34, [115, 87, 38, 95, 39, 11, 63], ⟨78, true, (52799/250000)⟩⟩, ⟨.polynomial 35, [36, 54, 108, 96, 51, 45, 67], ⟨278, true, (49227/250000)⟩⟩, ⟨.polynomial 82, [109, 89, 58, 0, 105, 46, 72], ⟨178, true, (18261/125000)⟩⟩]
def state35 : List Endpoint := [⟨178, true, (18261/125000)⟩, ⟨278, true, (49227/250000)⟩, ⟨78, true, (52799/250000)⟩, ⟨689, true, (218297/1000000)⟩, ⟨168, true, (53163/500000)⟩, ⟨256, true, (223013/1000000)⟩, ⟨479, true, (42881/250000)⟩, ⟨347, true, (51711/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 39, [25, 113, 8], ⟨39, true, (491629/1000000)⟩⟩, ⟨.polynomial 41, [117, 114, 12], ⟨59, true, (368469/1000000)⟩⟩, ⟨.polynomial 83, [51, 4, 16], ⟨58, true, (73547/125000)⟩⟩, ⟨.polynomial 43, [19, 116, 6], ⟨89, true, (476553/1000000)⟩⟩, ⟨.polynomial 44, [50, 113, 11], ⟨234, true, (202209/500000)⟩⟩, ⟨.polynomial 45, [51, 15, 106], ⟨235, true, (464303/1000000)⟩⟩, ⟨.polynomial 47, [16, 7, 20], ⟨258, true, (466449/1000000)⟩⟩, ⟨.polynomial 85, [14, 25, 13], ⟨349, true, (211529/500000)⟩⟩]
def state36 : List Endpoint := [⟨349, true, (211529/500000)⟩, ⟨258, true, (466449/1000000)⟩, ⟨235, true, (464303/1000000)⟩, ⟨234, true, (202209/500000)⟩, ⟨89, true, (476553/1000000)⟩, ⟨58, true, (73547/125000)⟩, ⟨59, true, (368469/1000000)⟩, ⟨39, true, (491629/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [109, 26, 60], ⟨359, true, (220567/500000)⟩⟩, ⟨.polynomial 50, [21, 56, 9], ⟨148, true, (51827/100000)⟩⟩, ⟨.polynomial 52, [103, 24, 10], ⟨158, true, (539993/1000000)⟩⟩, ⟨.polynomial 53, [25, 63, 101], ⟨589, true, (49907/125000)⟩⟩, ⟨.polynomial 86, [7], ⟨123, true, (202209/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [102, 118, 126, 134, 131, 7, 4], ⟨356, true, (121447/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [103, 119, 127, 135, 11, 7, 2], ⟨568, true, (227137/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [102, 114, 130, 40, 132, 119, 112], ⟨456, true, (27909/200000)⟩⟩]
def state37 : List Endpoint := [⟨456, true, (27909/200000)⟩, ⟨568, true, (227137/500000)⟩, ⟨356, true, (121447/250000)⟩, ⟨123, true, (202209/500000)⟩, ⟨589, true, (49907/125000)⟩, ⟨158, true, (539993/1000000)⟩, ⟨148, true, (51827/100000)⟩, ⟨359, true, (220567/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [103, 115, 131, 41, 14, 7, 108], ⟨569, true, (9183/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [104, 116, 132, 42, 57, 35, 65], ⟨679, true, (757/4000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [102, 65, 20, 31, 16, 112, 6], ⟨579, true, (202609/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [102, 34, 134, 135, 141, 13, 6], ⟨236, true, (38451/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [103, 35, 135, 136, 65, 30, 55], ⟨267, true, (38773/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [102, 4, 134, 137, 139, 20], ⟨36, true, (17543/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [103, 5, 135, 138, 19, 18], ⟨68, true, (83579/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [104, 6, 136, 139, 143, 16, 32], ⟨268, true, (204839/1000000)⟩⟩]
def state38 : List Endpoint := [⟨268, true, (204839/1000000)⟩, ⟨68, true, (83579/500000)⟩, ⟨36, true, (17543/100000)⟩, ⟨267, true, (38773/200000)⟩, ⟨236, true, (38451/200000)⟩, ⟨579, true, (202609/1000000)⟩, ⟨679, true, (757/4000)⟩, ⟨569, true, (9183/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨268, true, (204839/1000000)⟩, ⟨68, true, (83579/500000)⟩, ⟨36, true, (17543/100000)⟩, ⟨267, true, (38773/200000)⟩, ⟨236, true, (38451/200000)⟩, ⟨579, true, (202609/1000000)⟩, ⟨679, true, (757/4000)⟩, ⟨569, true, (9183/50000)⟩, ⟨456, true, (27909/200000)⟩, ⟨568, true, (227137/500000)⟩, ⟨356, true, (121447/250000)⟩, ⟨123, true, (202209/500000)⟩, ⟨158, true, (539993/1000000)⟩, ⟨148, true, (51827/100000)⟩, ⟨349, true, (211529/500000)⟩, ⟨258, true, (466449/1000000)⟩, ⟨234, true, (202209/500000)⟩, ⟨39, true, (491629/1000000)⟩, ⟨178, true, (18261/125000)⟩, ⟨278, true, (49227/250000)⟩, ⟨689, true, (218297/1000000)⟩, ⟨168, true, (53163/500000)⟩, ⟨256, true, (223013/1000000)⟩, ⟨479, true, (42881/250000)⟩, ⟨347, true, (51711/500000)⟩, ⟨369, true, (224261/1000000)⟩, ⟨289, true, (192829/500000)⟩, ⟨257, true, (163307/1000000)⟩, ⟨147, true, (234457/1000000)⟩, ⟨578, true, (53117/500000)⟩, ⟨389, true, (65903/500000)⟩, ⟨379, true, (9257/62500)⟩, ⟨189, true, (57437/250000)⟩, ⟨139, true, (260281/1000000)⟩, ⟨138, true, (7927/50000)⟩, ⟨24, true, (214463/1000000)⟩, ⟨25, true, (10219/40000)⟩, ⟨137, true, (122941/500000)⟩, ⟨237, true, (51999/250000)⟩, ⟨478, true, (5509/40000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 19, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 38, 41, 42, 43, 44, 46, 48, 50, 68, 70, 71, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [60, 24, 90, 38, 36, 99, 98], ⟨57, true, (135583/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [61, 25, 91, 39, 23, 11, 9], ⟨567, true, (206097/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [61, 84, 29, 40, 104, 4, 99], ⟨67, true, (111947/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 1,9, true⟩, [58, 42, 22, 93, 90, 43, 35], ⟨179, true, (171293/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [55, 76, 90, 92, 20, 88, 18], ⟨346, true, (453963/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [56, 77, 91, 93, 98, 39, 35], ⟨368, true, (114747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 29, 37, 30, 86, 47, 78], ⟨167, true, (111983/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 81, 44, 89, 90, 83, 20], ⟨478, true, (138299/1000000)⟩⟩]
def state39 : List Endpoint := [⟨478, true, (138299/1000000)⟩, ⟨167, true, (111983/1000000)⟩, ⟨368, true, (114747/1000000)⟩, ⟨346, true, (453963/1000000)⟩, ⟨179, true, (171293/1000000)⟩, ⟨67, true, (111947/1000000)⟩, ⟨567, true, (206097/1000000)⟩, ⟨57, true, (135583/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [54, 26, 0, 36, 24, 19, 101], ⟨237, true, (106937/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [54, 80, 32, 1, 44, 110, 109], ⟨27, true, (79641/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [55, 81, 33, 2, 94, 44, 43], ⟨137, true, (250843/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [56, 82, 34, 3, 6, 5, 36], ⟨367, true, (189947/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [55, 83, 17, 41, 111, 54, 29], ⟨37, true, (242833/1000000)⟩⟩, ⟨.polynomial 54, [15, 107, 38], ⟨39, true, (492691/1000000)⟩⟩, ⟨.polynomial 57, [111, 108, 21], ⟨59, true, (18483/50000)⟩⟩, ⟨.polynomial 58, [12, 109, 21], ⟨79, true, (394197/1000000)⟩⟩]
def state40 : List Endpoint := [⟨79, true, (394197/1000000)⟩, ⟨59, true, (18483/50000)⟩, ⟨39, true, (492691/1000000)⟩, ⟨37, true, (242833/1000000)⟩, ⟨367, true, (189947/1000000)⟩, ⟨137, true, (250843/1000000)⟩, ⟨27, true, (79641/500000)⟩, ⟨237, true, (106937/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 59, [17, 110, 36], ⟨89, true, (95691/200000)⟩⟩, ⟨.polynomial 60, [8, 107, 41], ⟨234, true, (51287/125000)⟩⟩, ⟨.polynomial 61, [9, 45, 100], ⟨235, true, (470181/1000000)⟩⟩, ⟨.polynomial 62, [109, 38, 11], ⟨248, true, (428207/1000000)⟩⟩, ⟨.polynomial 87, [108, 23, 13], ⟨127, true, (6232/15625)⟩⟩, ⟨.polynomial 0, [109, 21, 42], ⟨128, true, (80833/200000)⟩⟩, ⟨.polynomial 93, [104, 11, 96], ⟨135, true, (315757/500000)⟩⟩, ⟨.polynomial 63, [105, 11, 21], ⟨356, true, (122261/250000)⟩⟩]
def state41 : List Endpoint := [⟨356, true, (122261/250000)⟩, ⟨135, true, (315757/500000)⟩, ⟨128, true, (80833/200000)⟩, ⟨127, true, (6232/15625)⟩, ⟨248, true, (428207/1000000)⟩, ⟨235, true, (470181/1000000)⟩, ⟨234, true, (51287/125000)⟩, ⟨89, true, (95691/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨356, true, (122261/250000)⟩, ⟨135, true, (315757/500000)⟩, ⟨128, true, (80833/200000)⟩, ⟨127, true, (6232/15625)⟩, ⟨248, true, (428207/1000000)⟩, ⟨235, true, (470181/1000000)⟩, ⟨234, true, (51287/125000)⟩, ⟨89, true, (95691/200000)⟩, ⟨79, true, (394197/1000000)⟩, ⟨59, true, (18483/50000)⟩, ⟨39, true, (492691/1000000)⟩, ⟨37, true, (242833/1000000)⟩, ⟨137, true, (250843/1000000)⟩, ⟨27, true, (79641/500000)⟩, ⟨237, true, (106937/500000)⟩, ⟨478, true, (138299/1000000)⟩, ⟨179, true, (171293/1000000)⟩, ⟨57, true, (135583/500000)⟩, ⟨268, true, (204839/1000000)⟩, ⟨236, true, (38451/200000)⟩, ⟨579, true, (202609/1000000)⟩, ⟨568, true, (227137/500000)⟩, ⟨123, true, (202209/500000)⟩, ⟨158, true, (539993/1000000)⟩, ⟨258, true, (466449/1000000)⟩, ⟨178, true, (18261/125000)⟩, ⟨479, true, (42881/250000)⟩, ⟨289, true, (192829/500000)⟩, ⟨147, true, (234457/1000000)⟩, ⟨578, true, (53117/500000)⟩, ⟨379, true, (9257/62500)⟩, ⟨139, true, (260281/1000000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 20, 23, 24, 28, 29, 33, 35, 36, 39, 42, 47, 50, 52, 53, 55, 57, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 64, [74, 30, 20], ⟨359, true, (443721/1000000)⟩⟩, ⟨.polynomial 65, [29, 16, 26], ⟨148, true, (129711/250000)⟩⟩, ⟨.polynomial 67, [17, 28, 65], ⟨489, true, (402823/1000000)⟩⟩, ⟨.polynomial 94, [32, 23, 66], ⟨589, true, (401843/1000000)⟩⟩, ⟨.polynomial 2, [99, 13, 96, 95, 63], ⟨25, true, (255633/1000000)⟩⟩, ⟨.polynomial 3, [96, 91, 15, 94, 59], ⟨36, true, (43899/250000)⟩⟩, ⟨.polynomial 95, [101, 87, 98, 12, 54], ⟨24, true, (4349/20000)⟩⟩, ⟨.polynomial 89, [12, 38, 29, 6, 47], ⟨239, true, (69141/200000)⟩⟩]
def state42 : List Endpoint := [⟨239, true, (69141/200000)⟩, ⟨24, true, (4349/20000)⟩, ⟨36, true, (43899/250000)⟩, ⟨25, true, (255633/1000000)⟩, ⟨589, true, (401843/1000000)⟩, ⟨489, true, (402823/1000000)⟩, ⟨148, true, (129711/250000)⟩, ⟨359, true, (443721/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 90, [30, 79, 93, 20, 57], ⟨138, true, (162921/1000000)⟩⟩, ⟨.polynomial 71, [4, 8, 18, 14, 70], ⟨259, true, (10281/31250)⟩⟩, ⟨.polynomial 10, [32, 75, 89, 11, 55], ⟨139, true, (263437/1000000)⟩⟩, ⟨.polynomial 13, [13, 76, 90, 34, 56], ⟨189, true, (46389/200000)⟩⟩, ⟨.polynomial 96, [23, 75, 20, 83, 65], ⟨379, true, (37441/250000)⟩⟩, ⟨.polynomial 72, [47, 76, 20, 84, 66], ⟨389, true, (13461/100000)⟩⟩, ⟨.polynomial 97, [38, 100, 10, 108, 41, 103, 58], ⟨68, true, (21383/125000)⟩⟩, ⟨.polynomial 91, [16, 101, 87, 24, 15, 102, 74], ⟨156, true, (10593/62500)⟩⟩]
def state43 : List Endpoint := [⟨156, true, (10593/62500)⟩, ⟨68, true, (21383/125000)⟩, ⟨389, true, (13461/100000)⟩, ⟨379, true, (37441/250000)⟩, ⟨189, true, (46389/200000)⟩, ⟨139, true, (263437/1000000)⟩, ⟨259, true, (10281/31250)⟩, ⟨138, true, (162921/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 92, [90, 20, 87, 100, 89, 98, 68], ⟨578, true, (53781/500000)⟩⟩, ⟨.polynomial 22, [10, 91, 99, 108, 30, 94, 68], ⟨47, true, (138861/1000000)⟩⟩, ⟨.polynomial 24, [101, 92, 21, 95, 100, 19, 69], ⟨147, true, (58883/250000)⟩⟩, ⟨.polynomial 28, [108, 8, 105, 20, 28, 91, 79], ⟨569, true, (45963/250000)⟩⟩, ⟨.polynomial 76, [104, 32, 89, 42, 102, 21, 62], ⟨257, true, (166287/1000000)⟩⟩, ⟨.polynomial 77, [25, 10, 18, 43, 102, 12, 63], ⟨289, true, (8009/20000)⟩⟩, ⟨.polynomial 78, [87, 41, 101, 22, 12, 94, 67], ⟨369, true, (227847/1000000)⟩⟩, ⟨.polynomial 98, [93, 94, 21, 97, 91, 35, 59], ⟨347, true, (4179/40000)⟩⟩]
def state44 : List Endpoint := [⟨347, true, (4179/40000)⟩, ⟨369, true, (227847/1000000)⟩, ⟨289, true, (8009/20000)⟩, ⟨257, true, (166287/1000000)⟩, ⟨569, true, (45963/250000)⟩, ⟨147, true, (58883/250000)⟩, ⟨47, true, (138861/1000000)⟩, ⟨578, true, (53781/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 99, [20, 6, 31, 93, 33, 39, 79], ⟨479, true, (6969/40000)⟩⟩, ⟨.polynomial 79, [120, 5, 17, 114, 117, 25, 84], ⟨256, true, (227091/1000000)⟩⟩, ⟨.polynomial 81, [101, 106, 30, 98, 111, 59, 78], ⟨168, true, (53827/500000)⟩⟩, ⟨.polynomial 100, [92, 45, 106, 48, 17, 0, 72], ⟨689, true, (223277/1000000)⟩⟩, ⟨.polynomial 34, [119, 91, 37, 99, 38, 11, 67], ⟨78, true, (42713/200000)⟩⟩, ⟨.polynomial 35, [35, 54, 112, 100, 51, 44, 71], ⟨278, true, (201319/1000000)⟩⟩, ⟨.polynomial 82, [113, 93, 62, 0, 109, 45, 76], ⟨178, true, (3673/25000)⟩⟩, ⟨.polynomial 39, [25, 117, 8], ⟨39, true, (496443/1000000)⟩⟩]
def state45 : List Endpoint := [⟨39, true, (496443/1000000)⟩, ⟨178, true, (3673/25000)⟩, ⟨278, true, (201319/1000000)⟩, ⟨78, true, (42713/200000)⟩, ⟨689, true, (223277/1000000)⟩, ⟨168, true, (53827/500000)⟩, ⟨256, true, (227091/1000000)⟩, ⟨479, true, (6969/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 41, [121, 118, 12], ⟨59, true, (92463/250000)⟩⟩, ⟨.polynomial 83, [50, 4, 16], ⟨58, true, (592293/1000000)⟩⟩, ⟨.polynomial 43, [19, 120, 6], ⟨89, true, (487341/1000000)⟩⟩, ⟨.polynomial 44, [49, 117, 11], ⟨234, true, (411349/1000000)⟩⟩, ⟨.polynomial 45, [50, 15, 110], ⟨235, true, (473161/1000000)⟩⟩, ⟨.polynomial 101, [11, 117, 21], ⟨125, true, (489579/1000000)⟩⟩, ⟨.polynomial 47, [17, 8, 21], ⟨258, true, (14849/31250)⟩⟩, ⟨.polynomial 85, [15, 26, 14], ⟨349, true, (26779/62500)⟩⟩]
def state46 : List Endpoint := [⟨349, true, (26779/62500)⟩, ⟨258, true, (14849/31250)⟩, ⟨125, true, (489579/1000000)⟩, ⟨235, true, (473161/1000000)⟩, ⟨234, true, (411349/1000000)⟩, ⟨89, true, (487341/1000000)⟩, ⟨58, true, (592293/1000000)⟩, ⟨59, true, (92463/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨349, true, (26779/62500)⟩, ⟨258, true, (14849/31250)⟩, ⟨125, true, (489579/1000000)⟩, ⟨235, true, (473161/1000000)⟩, ⟨234, true, (411349/1000000)⟩, ⟨89, true, (487341/1000000)⟩, ⟨58, true, (592293/1000000)⟩, ⟨59, true, (92463/250000)⟩, ⟨39, true, (496443/1000000)⟩, ⟨178, true, (3673/25000)⟩, ⟨278, true, (201319/1000000)⟩, ⟨78, true, (42713/200000)⟩, ⟨168, true, (53827/500000)⟩, ⟨256, true, (227091/1000000)⟩, ⟨479, true, (6969/40000)⟩, ⟨347, true, (4179/40000)⟩, ⟨369, true, (227847/1000000)⟩, ⟨289, true, (8009/20000)⟩, ⟨257, true, (166287/1000000)⟩, ⟨147, true, (58883/250000)⟩, ⟨47, true, (138861/1000000)⟩, ⟨578, true, (53781/500000)⟩, ⟨156, true, (10593/62500)⟩, ⟨389, true, (13461/100000)⟩, ⟨379, true, (37441/250000)⟩, ⟨189, true, (46389/200000)⟩, ⟨139, true, (263437/1000000)⟩, ⟨138, true, (162921/1000000)⟩, ⟨24, true, (4349/20000)⟩, ⟨36, true, (43899/250000)⟩, ⟨25, true, (255633/1000000)⟩, ⟨135, true, (315757/500000)⟩, ⟨127, true, (6232/15625)⟩, ⟨79, true, (394197/1000000)⟩, ⟨137, true, (250843/1000000)⟩, ⟨27, true, (79641/500000)⟩, ⟨237, true, (106937/500000)⟩, ⟨478, true, (138299/1000000)⟩, ⟨179, true, (171293/1000000)⟩, ⟨579, true, (202609/1000000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 33, 34, 35, 41, 43, 48, 52, 53, 54, 55, 56, 60, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134, 135] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 49, [82, 24, 39], ⟨359, true, (445373/1000000)⟩⟩, ⟨.polynomial 50, [20, 38, 10], ⟨148, true, (520751/1000000)⟩⟩, ⟨.polynomial 52, [76, 23, 11], ⟨158, true, (542153/1000000)⟩⟩, ⟨.polynomial 53, [24, 42, 74], ⟨589, true, (403171/1000000)⟩⟩, ⟨.polynomial 86, [8], ⟨123, true, (411349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [75, 91, 99, 106, 11, 6, 1], ⟨568, true, (22961/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [74, 86, 101, 35, 103, 91, 84], ⟨456, true, (139563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [75, 87, 102, 36, 14, 6, 80], ⟨569, true, (92239/500000)⟩⟩]
def state47 : List Endpoint := [⟨569, true, (92239/500000)⟩, ⟨456, true, (139563/1000000)⟩, ⟨568, true, (22961/50000)⟩, ⟨123, true, (411349/1000000)⟩, ⟨589, true, (403171/1000000)⟩, ⟨158, true, (542153/1000000)⟩, ⟨148, true, (520751/1000000)⟩, ⟨359, true, (445373/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 88, 103, 37, 41, 32, 46], ⟨679, true, (191209/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [74, 46, 20, 29, 16, 84, 5], ⟨579, true, (102021/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [74, 32, 105, 106, 112, 13, 5], ⟨236, true, (3891/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [75, 33, 106, 107, 46, 29, 43], ⟨267, true, (195129/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [74, 4, 106, 108, 110, 20], ⟨36, true, (35237/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [75, 5, 107, 109, 113, 14, 30], ⟨268, true, (208529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [74, 29, 104, 50, 44, 112, 111], ⟨57, true, (54259/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [74, 97, 33, 51, 116, 2, 111], ⟨67, true, (112469/1000000)⟩⟩]
def state48 : List Endpoint := [⟨67, true, (112469/1000000)⟩, ⟨57, true, (54259/200000)⟩, ⟨268, true, (208529/1000000)⟩, ⟨36, true, (35237/200000)⟩, ⟨267, true, (195129/1000000)⟩, ⟨236, true, (3891/20000)⟩, ⟨579, true, (102021/500000)⟩, ⟨679, true, (191209/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [74, 96, 104, 5, 18, 47], ⟨156, true, (169933/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [72, 54, 27, 107, 30, 10, 11], ⟨567, true, (41549/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 1,9, true⟩, [73, 55, 28, 108, 105, 58, 43], ⟨179, true, (2684/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [70, 91, 105, 107, 23, 103, 19], ⟨346, true, (114783/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [71, 92, 106, 108, 113, 47, 43], ⟨368, true, (23249/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 35, 45, 36, 101, 62, 93], ⟨167, true, (22439/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [70, 96, 56, 104, 105, 98, 20], ⟨478, true, (138563/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [69, 32, 0, 42, 27, 18, 116], ⟨237, true, (217041/1000000)⟩⟩]
def state49 : List Endpoint := [⟨237, true, (217041/1000000)⟩, ⟨478, true, (138563/1000000)⟩, ⟨167, true, (22439/200000)⟩, ⟨368, true, (23249/200000)⟩, ⟨346, true, (114783/250000)⟩, ⟨179, true, (2684/15625)⟩, ⟨567, true, (41549/200000)⟩, ⟨156, true, (169933/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [69, 95, 38, 1, 52, 124, 123], ⟨27, true, (39951/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [70, 96, 39, 2, 109, 52, 51], ⟨137, true, (127169/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [71, 97, 40, 3, 6, 5, 42], ⟨367, true, (48127/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [70, 98, 17, 48, 125, 69, 35], ⟨37, true, (244529/1000000)⟩⟩, ⟨.polynomial 54, [15, 122, 44], ⟨39, true, (62129/125000)⟩⟩, ⟨.polynomial 57, [125, 123, 21], ⟨59, true, (185239/500000)⟩⟩, ⟨.polynomial 58, [14, 124, 21], ⟨79, true, (198339/500000)⟩⟩, ⟨.polynomial 60, [7, 121, 46], ⟨234, true, (103629/250000)⟩⟩]
def state50 : List Endpoint := [⟨234, true, (103629/250000)⟩, ⟨79, true, (198339/500000)⟩, ⟨59, true, (185239/500000)⟩, ⟨39, true, (62129/125000)⟩, ⟨37, true, (244529/1000000)⟩, ⟨367, true, (48127/250000)⟩, ⟨137, true, (127169/500000)⟩, ⟨27, true, (39951/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨234, true, (103629/250000)⟩, ⟨79, true, (198339/500000)⟩, ⟨59, true, (185239/500000)⟩, ⟨39, true, (62129/125000)⟩, ⟨37, true, (244529/1000000)⟩, ⟨367, true, (48127/250000)⟩, ⟨137, true, (127169/500000)⟩, ⟨27, true, (39951/250000)⟩, ⟨237, true, (217041/1000000)⟩, ⟨478, true, (138563/1000000)⟩, ⟨167, true, (22439/200000)⟩, ⟨179, true, (2684/15625)⟩, ⟨567, true, (41549/200000)⟩, ⟨156, true, (169933/1000000)⟩, ⟨57, true, (54259/200000)⟩, ⟨268, true, (208529/1000000)⟩, ⟨267, true, (195129/1000000)⟩, ⟨236, true, (3891/20000)⟩, ⟨579, true, (102021/500000)⟩, ⟨568, true, (22961/50000)⟩, ⟨123, true, (411349/1000000)⟩, ⟨158, true, (542153/1000000)⟩, ⟨258, true, (14849/31250)⟩, ⟨89, true, (487341/1000000)⟩, ⟨178, true, (3673/25000)⟩, ⟨278, true, (201319/1000000)⟩, ⟨168, true, (53827/500000)⟩, ⟨256, true, (227091/1000000)⟩, ⟨479, true, (6969/40000)⟩, ⟨289, true, (8009/20000)⟩, ⟨257, true, (166287/1000000)⟩, ⟨147, true, (58883/250000)⟩, ⟨578, true, (53781/500000)⟩, ⟨379, true, (37441/250000)⟩, ⟨139, true, (263437/1000000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 20, 21, 22, 26, 27, 29, 33, 37, 41, 42, 44, 45, 46, 49, 50, 51, 53, 56, 58, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 61, [8, 30, 77], ⟨235, true, (59541/125000)⟩⟩, ⟨.polynomial 62, [86, 26, 10], ⟨248, true, (216441/500000)⟩⟩, ⟨.polynomial 102, [29, 85, 15], ⟨125, true, (61253/125000)⟩⟩, ⟨.polynomial 87, [86, 19, 13], ⟨127, true, (100081/250000)⟩⟩, ⟨.polynomial 0, [87, 19, 30], ⟨128, true, (409183/1000000)⟩⟩, ⟨.polynomial 93, [82, 11, 74], ⟨135, true, (635009/1000000)⟩⟩, ⟨.polynomial 63, [83, 11, 18], ⟨356, true, (493253/1000000)⟩⟩, ⟨.polynomial 64, [84, 40, 25], ⟨359, true, (223403/500000)⟩⟩]
def state51 : List Endpoint := [⟨359, true, (223403/500000)⟩, ⟨356, true, (493253/1000000)⟩, ⟨135, true, (635009/1000000)⟩, ⟨128, true, (409183/1000000)⟩, ⟨127, true, (100081/250000)⟩, ⟨125, true, (61253/125000)⟩, ⟨248, true, (216441/500000)⟩, ⟨235, true, (59541/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 65, [39, 17, 32], ⟨148, true, (104203/200000)⟩⟩, ⟨.polynomial 67, [18, 37, 75], ⟨489, true, (101447/250000)⟩⟩, ⟨.polynomial 94, [42, 28, 76], ⟨589, true, (101151/250000)⟩⟩, ⟨.polynomial 2, [108, 13, 105, 104, 73], ⟨25, true, (127863/500000)⟩⟩, ⟨.polynomial 3, [105, 101, 15, 103, 69], ⟨36, true, (88139/500000)⟩⟩, ⟨.polynomial 95, [110, 97, 107, 13, 64], ⟨24, true, (219107/1000000)⟩⟩, ⟨.polynomial 89, [13, 48, 34, 6, 57], ⟨239, true, (70847/200000)⟩⟩, ⟨.polynomial 90, [35, 89, 103, 21, 67], ⟨138, true, (165513/1000000)⟩⟩]
def state52 : List Endpoint := [⟨138, true, (165513/1000000)⟩, ⟨239, true, (70847/200000)⟩, ⟨24, true, (219107/1000000)⟩, ⟨36, true, (88139/500000)⟩, ⟨25, true, (127863/500000)⟩, ⟨589, true, (101151/250000)⟩, ⟨489, true, (101447/250000)⟩, ⟨148, true, (104203/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 71, [4, 8, 18, 15, 80], ⟨259, true, (5203/15625)⟩⟩, ⟨.polynomial 9, [14, 92, 100, 11, 70], ⟨156, true, (17053/100000)⟩⟩, ⟨.polynomial 10, [38, 86, 100, 12, 66], ⟨139, true, (33179/125000)⟩⟩, ⟨.polynomial 13, [14, 87, 101, 40, 67], ⟨189, true, (233263/1000000)⟩⟩, ⟨.polynomial 96, [24, 86, 21, 94, 76], ⟨379, true, (75373/500000)⟩⟩, ⟨.polynomial 72, [58, 87, 44, 95, 77], ⟨389, true, (136699/1000000)⟩⟩, ⟨.polynomial 97, [44, 111, 11, 118, 51, 113, 69], ⟨68, true, (21831/125000)⟩⟩, ⟨.polynomial 92, [100, 21, 97, 110, 99, 108, 78], ⟨578, true, (10827/100000)⟩⟩]
def state53 : List Endpoint := [⟨578, true, (10827/100000)⟩, ⟨68, true, (21831/125000)⟩, ⟨389, true, (136699/1000000)⟩, ⟨379, true, (75373/500000)⟩, ⟨189, true, (233263/1000000)⟩, ⟨139, true, (33179/125000)⟩, ⟨156, true, (17053/100000)⟩, ⟨259, true, (5203/15625)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 22, [10, 101, 109, 117, 31, 104, 78], ⟨47, true, (139171/1000000)⟩⟩, ⟨.polynomial 24, [111, 102, 21, 105, 110, 19, 79], ⟨147, true, (118127/500000)⟩⟩, ⟨.polynomial 28, [117, 7, 115, 20, 28, 101, 89], ⟨569, true, (184769/1000000)⟩⟩, ⟨.polynomial 76, [114, 33, 99, 47, 112, 21, 72], ⟨257, true, (42043/250000)⟩⟩, ⟨.polynomial 77, [26, 9, 18, 48, 112, 12, 73], ⟨289, true, (408813/1000000)⟩⟩, ⟨.polynomial 78, [97, 46, 111, 22, 12, 104, 77], ⟨369, true, (46003/200000)⟩⟩, ⟨.polynomial 98, [103, 104, 21, 107, 101, 36, 69], ⟨347, true, (13141/125000)⟩⟩, ⟨.polynomial 99, [20, 6, 54, 103, 33, 40, 89], ⟨479, true, (44001/250000)⟩⟩]
def state54 : List Endpoint := [⟨479, true, (44001/250000)⟩, ⟨347, true, (13141/125000)⟩, ⟨369, true, (46003/200000)⟩, ⟨289, true, (408813/1000000)⟩, ⟨257, true, (42043/250000)⟩, ⟨569, true, (184769/1000000)⟩, ⟨147, true, (118127/500000)⟩, ⟨47, true, (139171/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 79, [129, 5, 17, 123, 126, 25, 94], ⟨256, true, (229601/1000000)⟩⟩, ⟨.polynomial 81, [111, 116, 31, 108, 121, 69, 88], ⟨168, true, (108363/1000000)⟩⟩, ⟨.polynomial 100, [102, 49, 116, 53, 17, 0, 82], ⟨689, true, (226221/1000000)⟩⟩, ⟨.polynomial 34, [128, 101, 37, 109, 38, 11, 77], ⟨78, true, (107439/500000)⟩⟩, ⟨.polynomial 35, [36, 60, 122, 110, 56, 45, 81], ⟨278, true, (50917/250000)⟩⟩, ⟨.polynomial 82, [123, 103, 72, 0, 119, 46, 86], ⟨178, true, (147349/1000000)⟩⟩, ⟨.polynomial 39, [25, 127, 8], ⟨39, true, (499293/1000000)⟩⟩, ⟨.polynomial 41, [130, 128, 12], ⟨59, true, (370769/1000000)⟩⟩]
def state55 : List Endpoint := [⟨59, true, (370769/1000000)⟩, ⟨39, true, (499293/1000000)⟩, ⟨178, true, (147349/1000000)⟩, ⟨278, true, (50917/250000)⟩, ⟨78, true, (107439/500000)⟩, ⟨689, true, (226221/1000000)⟩, ⟨168, true, (108363/1000000)⟩, ⟨256, true, (229601/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨59, true, (370769/1000000)⟩, ⟨39, true, (499293/1000000)⟩, ⟨178, true, (147349/1000000)⟩, ⟨278, true, (50917/250000)⟩, ⟨78, true, (107439/500000)⟩, ⟨689, true, (226221/1000000)⟩, ⟨168, true, (108363/1000000)⟩, ⟨256, true, (229601/1000000)⟩, ⟨479, true, (44001/250000)⟩, ⟨347, true, (13141/125000)⟩, ⟨369, true, (46003/200000)⟩, ⟨289, true, (408813/1000000)⟩, ⟨257, true, (42043/250000)⟩, ⟨147, true, (118127/500000)⟩, ⟨47, true, (139171/1000000)⟩, ⟨578, true, (10827/100000)⟩, ⟨68, true, (21831/125000)⟩, ⟨389, true, (136699/1000000)⟩, ⟨379, true, (75373/500000)⟩, ⟨189, true, (233263/1000000)⟩, ⟨139, true, (33179/125000)⟩, ⟨156, true, (17053/100000)⟩, ⟨138, true, (165513/1000000)⟩, ⟨24, true, (219107/1000000)⟩, ⟨36, true, (88139/500000)⟩, ⟨25, true, (127863/500000)⟩, ⟨135, true, (635009/1000000)⟩, ⟨127, true, (100081/250000)⟩, ⟨79, true, (198339/500000)⟩, ⟨137, true, (127169/500000)⟩, ⟨27, true, (39951/250000)⟩, ⟨237, true, (217041/1000000)⟩, ⟨478, true, (138563/1000000)⟩, ⟨179, true, (2684/15625)⟩, ⟨57, true, (54259/200000)⟩, ⟨579, true, (102021/500000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 34, 36, 41, 46, 47, 48, 49, 51, 54, 58, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 83, [34, 4, 15], ⟨58, true, (594443/1000000)⟩⟩, ⟨.polynomial 43, [17, 90, 6], ⟨89, true, (493869/1000000)⟩⟩, ⟨.polynomial 44, [33, 87, 11], ⟨234, true, (415169/1000000)⟩⟩, ⟨.polynomial 45, [34, 15, 80], ⟨235, true, (478213/1000000)⟩⟩, ⟨.polynomial 101, [11, 87, 25], ⟨125, true, (493131/1000000)⟩⟩, ⟨.polynomial 47, [17, 8, 20], ⟨258, true, (48011/100000)⟩⟩, ⟨.polynomial 85, [15, 24, 14], ⟨349, true, (215939/500000)⟩⟩, ⟨.polynomial 49, [84, 25, 42], ⟨359, true, (111947/250000)⟩⟩]
def state56 : List Endpoint := [⟨359, true, (111947/250000)⟩, ⟨349, true, (215939/500000)⟩, ⟨258, true, (48011/100000)⟩, ⟨125, true, (493131/1000000)⟩, ⟨235, true, (478213/1000000)⟩, ⟨234, true, (415169/1000000)⟩, ⟨89, true, (493869/1000000)⟩, ⟨58, true, (594443/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 50, [21, 40, 10], ⟨148, true, (261083/500000)⟩⟩, ⟨.polynomial 52, [79, 24, 11], ⟨158, true, (54329/100000)⟩⟩, ⟨.polynomial 53, [25, 45, 77], ⟨589, true, (6333/15625)⟩⟩, ⟨.polynomial 86, [8], ⟨123, true, (415169/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [78, 93, 101, 108, 11, 6, 1], ⟨568, true, (92393/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [77, 89, 103, 37, 105, 93, 87], ⟨456, true, (139573/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [78, 90, 104, 38, 14, 6, 83], ⟨569, true, (92481/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [79, 91, 105, 39, 43, 33, 48], ⟨679, true, (38459/200000)⟩⟩]
def state57 : List Endpoint := [⟨679, true, (38459/200000)⟩, ⟨569, true, (92481/500000)⟩, ⟨456, true, (139573/1000000)⟩, ⟨568, true, (92393/200000)⟩, ⟨123, true, (415169/1000000)⟩, ⟨589, true, (6333/15625)⟩, ⟨158, true, (54329/100000)⟩, ⟨148, true, (261083/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [77, 48, 20, 30, 16, 87, 5], ⟨579, true, (204853/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [77, 38, 107, 108, 114, 13, 5], ⟨236, true, (612/3125)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [78, 39, 108, 109, 48, 30, 45], ⟨267, true, (195987/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [77, 4, 108, 110, 112, 20], ⟨36, true, (176633/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [78, 5, 109, 111, 115, 14, 31], ⟨268, true, (105309/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [77, 30, 106, 52, 46, 114, 113], ⟨57, true, (2171/8000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [77, 99, 34, 53, 118, 2, 113], ⟨67, true, (28199/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [77, 99, 106, 5, 18, 49], ⟨156, true, (171001/1000000)⟩⟩]
def state58 : List Endpoint := [⟨156, true, (171001/1000000)⟩, ⟨67, true, (28199/250000)⟩, ⟨57, true, (2171/8000)⟩, ⟨268, true, (105309/500000)⟩, ⟨36, true, (176633/1000000)⟩, ⟨267, true, (195987/1000000)⟩, ⟨236, true, (612/3125)⟩, ⟨579, true, (204853/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [75, 56, 27, 109, 31, 10, 11], ⟨567, true, (52193/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 1,9, true⟩, [76, 57, 28, 110, 107, 61, 44], ⟨179, true, (34409/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [73, 94, 107, 109, 23, 105, 19], ⟨346, true, (462071/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [74, 95, 108, 110, 115, 49, 44], ⟨368, true, (5861/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [73, 36, 46, 37, 104, 65, 96], ⟨167, true, (112321/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [73, 99, 58, 106, 107, 101, 20], ⟨478, true, (69357/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [72, 32, 0, 43, 27, 18, 118], ⟨237, true, (6837/31250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [72, 98, 39, 1, 54, 126, 125], ⟨27, true, (32019/200000)⟩⟩]
def state59 : List Endpoint := [⟨27, true, (32019/200000)⟩, ⟨237, true, (6837/31250)⟩, ⟨478, true, (69357/500000)⟩, ⟨167, true, (112321/1000000)⟩, ⟨368, true, (5861/50000)⟩, ⟨346, true, (462071/1000000)⟩, ⟨179, true, (34409/200000)⟩, ⟨567, true, (52193/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [73, 99, 40, 2, 111, 54, 52], ⟨137, true, (256433/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [74, 100, 41, 3, 6, 5, 43], ⟨367, true, (194071/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [73, 101, 17, 49, 127, 72, 35], ⟨37, true, (245491/1000000)⟩⟩, ⟨.polynomial 54, [15, 124, 45], ⟨39, true, (7807/15625)⟩⟩, ⟨.polynomial 57, [127, 125, 21], ⟨59, true, (185481/500000)⟩⟩, ⟨.polynomial 58, [14, 126, 21], ⟨79, true, (398091/1000000)⟩⟩, ⟨.polynomial 60, [7, 123, 47], ⟨234, true, (26057/62500)⟩⟩, ⟨.polynomial 61, [8, 51, 116], ⟨235, true, (119989/250000)⟩⟩]
def state60 : List Endpoint := [⟨235, true, (119989/250000)⟩, ⟨234, true, (26057/62500)⟩, ⟨79, true, (398091/1000000)⟩, ⟨59, true, (185481/500000)⟩, ⟨39, true, (7807/15625)⟩, ⟨37, true, (245491/1000000)⟩, ⟨367, true, (194071/1000000)⟩, ⟨137, true, (256433/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨235, true, (119989/250000)⟩, ⟨234, true, (26057/62500)⟩, ⟨79, true, (398091/1000000)⟩, ⟨59, true, (185481/500000)⟩, ⟨39, true, (7807/15625)⟩, ⟨37, true, (245491/1000000)⟩, ⟨367, true, (194071/1000000)⟩, ⟨137, true, (256433/1000000)⟩, ⟨27, true, (32019/200000)⟩, ⟨237, true, (6837/31250)⟩, ⟨478, true, (69357/500000)⟩, ⟨167, true, (112321/1000000)⟩, ⟨179, true, (34409/200000)⟩, ⟨567, true, (52193/250000)⟩, ⟨156, true, (171001/1000000)⟩, ⟨57, true, (2171/8000)⟩, ⟨268, true, (105309/500000)⟩, ⟨267, true, (195987/1000000)⟩, ⟨236, true, (612/3125)⟩, ⟨579, true, (204853/1000000)⟩, ⟨568, true, (92393/200000)⟩, ⟨123, true, (415169/1000000)⟩, ⟨158, true, (54329/100000)⟩, ⟨258, true, (48011/100000)⟩, ⟨89, true, (493869/1000000)⟩, ⟨178, true, (147349/1000000)⟩, ⟨278, true, (50917/250000)⟩, ⟨168, true, (108363/1000000)⟩, ⟨256, true, (229601/1000000)⟩, ⟨479, true, (44001/250000)⟩, ⟨289, true, (408813/1000000)⟩, ⟨147, true, (118127/500000)⟩, ⟨578, true, (10827/100000)⟩, ⟨379, true, (75373/500000)⟩, ⟨139, true, (33179/125000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 21, 22, 23, 27, 28, 30, 34, 38, 42, 43, 46, 47, 48, 51, 53, 55, 58, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 62, [84, 26, 10], ⟨248, true, (217691/500000)⟩⟩, ⟨.polynomial 102, [29, 83, 15], ⟨125, true, (246801/500000)⟩⟩, ⟨.polynomial 87, [84, 19, 13], ⟨127, true, (100327/250000)⟩⟩, ⟨.polynomial 0, [85, 19, 30], ⟨128, true, (411981/1000000)⟩⟩, ⟨.polynomial 93, [80, 11, 73], ⟨135, true, (39819/62500)⟩⟩, ⟨.polynomial 63, [81, 11, 18], ⟨356, true, (495843/1000000)⟩⟩, ⟨.polynomial 64, [82, 39, 25], ⟨359, true, (448599/1000000)⟩⟩, ⟨.polynomial 65, [38, 17, 32], ⟨148, true, (522317/1000000)⟩⟩]
def state61 : List Endpoint := [⟨148, true, (522317/1000000)⟩, ⟨359, true, (448599/1000000)⟩, ⟨356, true, (495843/1000000)⟩, ⟨135, true, (39819/62500)⟩, ⟨128, true, (411981/1000000)⟩, ⟨127, true, (100327/250000)⟩, ⟨125, true, (246801/500000)⟩, ⟨248, true, (217691/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 67, [18, 37, 74], ⟨489, true, (203859/500000)⟩⟩, ⟨.polynomial 94, [41, 28, 75], ⟨589, true, (406123/1000000)⟩⟩, ⟨.polynomial 2, [106, 13, 103, 102, 72], ⟨25, true, (255781/1000000)⟩⟩, ⟨.polynomial 3, [103, 99, 15, 101, 68], ⟨36, true, (11043/62500)⟩⟩, ⟨.polynomial 95, [108, 95, 105, 13, 63], ⟨24, true, (13753/62500)⟩⟩, ⟨.polynomial 89, [13, 47, 34, 6, 56], ⟨239, true, (179617/500000)⟩⟩, ⟨.polynomial 90, [35, 88, 101, 21, 66], ⟨138, true, (20873/125000)⟩⟩, ⟨.polynomial 103, [94, 0, 92, 10, 60], ⟨358, true, (2911/31250)⟩⟩]
def state62 : List Endpoint := [⟨358, true, (2911/31250)⟩, ⟨138, true, (20873/125000)⟩, ⟨239, true, (179617/500000)⟩, ⟨24, true, (13753/62500)⟩, ⟨36, true, (11043/62500)⟩, ⟨25, true, (255781/1000000)⟩, ⟨589, true, (406123/1000000)⟩, ⟨489, true, (203859/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 71, [5, 9, 19, 16, 80], ⟨259, true, (335351/1000000)⟩⟩, ⟨.polynomial 9, [15, 92, 99, 12, 70], ⟨156, true, (17139/100000)⟩⟩, ⟨.polynomial 10, [39, 86, 99, 13, 66], ⟨139, true, (26659/100000)⟩⟩, ⟨.polynomial 13, [15, 87, 100, 41, 67], ⟨189, true, (9359/40000)⟩⟩, ⟨.polynomial 96, [25, 86, 22, 94, 76], ⟨379, true, (30261/200000)⟩⟩, ⟨.polynomial 72, [58, 87, 45, 95, 77], ⟨389, true, (69117/500000)⟩⟩, ⟨.polynomial 97, [45, 110, 12, 117, 52, 112, 69], ⟨68, true, (176671/1000000)⟩⟩, ⟨.polynomial 92, [99, 22, 97, 109, 7, 107, 78], ⟨578, true, (1698/15625)⟩⟩]
def state63 : List Endpoint := [⟨578, true, (1698/15625)⟩, ⟨68, true, (176671/1000000)⟩, ⟨389, true, (69117/500000)⟩, ⟨379, true, (30261/200000)⟩, ⟨189, true, (9359/40000)⟩, ⟨139, true, (26659/100000)⟩, ⟨156, true, (17139/100000)⟩, ⟨259, true, (335351/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 22, [11, 100, 108, 116, 32, 103, 78], ⟨47, true, (139347/1000000)⟩⟩, ⟨.polynomial 24, [110, 101, 22, 104, 109, 20, 79], ⟨147, true, (7397/31250)⟩⟩, ⟨.polynomial 28, [116, 7, 114, 21, 29, 101, 89], ⟨569, true, (5791/31250)⟩⟩, ⟨.polynomial 76, [113, 34, 99, 48, 111, 22, 72], ⟨257, true, (84633/500000)⟩⟩, ⟨.polynomial 77, [27, 9, 19, 49, 111, 13, 73], ⟨289, true, (413621/1000000)⟩⟩, ⟨.polynomial 78, [97, 47, 110, 23, 12, 104, 77], ⟨369, true, (57831/250000)⟩⟩, ⟨.polynomial 98, [103, 104, 22, 106, 101, 37, 69], ⟨347, true, (1319/12500)⟩⟩, ⟨.polynomial 99, [21, 6, 55, 103, 34, 41, 89], ⟨479, true, (177169/1000000)⟩⟩]
def state64 : List Endpoint := [⟨479, true, (177169/1000000)⟩, ⟨347, true, (1319/12500)⟩, ⟨369, true, (57831/250000)⟩, ⟨289, true, (413621/1000000)⟩, ⟨257, true, (84633/500000)⟩, ⟨569, true, (5791/31250)⟩, ⟨147, true, (7397/31250)⟩, ⟨47, true, (139347/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 79, [128, 5, 18, 122, 125, 26, 94], ⟨256, true, (46223/200000)⟩⟩, ⟨.polynomial 81, [110, 115, 32, 108, 120, 69, 88], ⟨168, true, (108741/1000000)⟩⟩, ⟨.polynomial 100, [102, 50, 115, 54, 17, 0, 82], ⟨689, true, (1823/8000)⟩⟩, ⟨.polynomial 34, [127, 101, 38, 109, 39, 11, 77], ⟨78, true, (107827/500000)⟩⟩, ⟨.polynomial 35, [37, 61, 121, 110, 57, 46, 81], ⟨278, true, (25621/125000)⟩⟩, ⟨.polynomial 82, [122, 103, 72, 0, 118, 47, 86], ⟨178, true, (36897/250000)⟩⟩, ⟨.polynomial 39, [26, 126, 8], ⟨39, true, (125253/250000)⟩⟩, ⟨.polynomial 41, [129, 127, 12], ⟨59, true, (23207/62500)⟩⟩]
def state65 : List Endpoint := [⟨59, true, (23207/62500)⟩, ⟨39, true, (125253/250000)⟩, ⟨178, true, (36897/250000)⟩, ⟨278, true, (25621/125000)⟩, ⟨78, true, (107827/500000)⟩, ⟨689, true, (1823/8000)⟩, ⟨168, true, (108741/1000000)⟩, ⟨256, true, (46223/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨59, true, (23207/62500)⟩, ⟨39, true, (125253/250000)⟩, ⟨178, true, (36897/250000)⟩, ⟨278, true, (25621/125000)⟩, ⟨78, true, (107827/500000)⟩, ⟨689, true, (1823/8000)⟩, ⟨168, true, (108741/1000000)⟩, ⟨256, true, (46223/200000)⟩, ⟨479, true, (177169/1000000)⟩, ⟨347, true, (1319/12500)⟩, ⟨369, true, (57831/250000)⟩, ⟨289, true, (413621/1000000)⟩, ⟨257, true, (84633/500000)⟩, ⟨569, true, (5791/31250)⟩, ⟨147, true, (7397/31250)⟩, ⟨47, true, (139347/1000000)⟩, ⟨578, true, (1698/15625)⟩, ⟨68, true, (176671/1000000)⟩, ⟨389, true, (69117/500000)⟩, ⟨379, true, (30261/200000)⟩, ⟨189, true, (9359/40000)⟩, ⟨139, true, (26659/100000)⟩, ⟨156, true, (17139/100000)⟩, ⟨358, true, (2911/31250)⟩, ⟨138, true, (20873/125000)⟩, ⟨24, true, (13753/62500)⟩, ⟨36, true, (11043/62500)⟩, ⟨25, true, (255781/1000000)⟩, ⟨135, true, (39819/62500)⟩, ⟨127, true, (100327/250000)⟩, ⟨79, true, (398091/1000000)⟩, ⟨137, true, (256433/1000000)⟩, ⟨27, true, (32019/200000)⟩, ⟨237, true, (6837/31250)⟩, ⟨478, true, (69357/500000)⟩, ⟨179, true, (34409/200000)⟩, ⟨57, true, (2171/8000)⟩, ⟨579, true, (204853/1000000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 35, 37, 42, 47, 48, 49, 50, 52, 55, 59, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 83, [36, 4, 16], ⟨58, true, (595701/1000000)⟩⟩, ⟨.polynomial 43, [18, 92, 6], ⟨89, true, (248773/500000)⟩⟩, ⟨.polynomial 44, [35, 89, 11], ⟨234, true, (52163/125000)⟩⟩, ⟨.polynomial 45, [36, 15, 82], ⟨235, true, (9621/20000)⟩⟩, ⟨.polynomial 101, [11, 89, 26], ⟨125, true, (99101/200000)⟩⟩, ⟨.polynomial 47, [17, 8, 21], ⟨258, true, (241453/500000)⟩⟩, ⟨.polynomial 85, [15, 25, 14], ⟨349, true, (216997/500000)⟩⟩, ⟨.polynomial 50, [21, 41, 9], ⟨148, true, (261503/500000)⟩⟩]
def state66 : List Endpoint := [⟨148, true, (261503/500000)⟩, ⟨349, true, (216997/500000)⟩, ⟨258, true, (241453/500000)⟩, ⟨125, true, (99101/200000)⟩, ⟨235, true, (9621/20000)⟩, ⟨234, true, (52163/125000)⟩, ⟨89, true, (248773/500000)⟩, ⟨58, true, (595701/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 52, [80, 24, 10], ⟨158, true, (543931/1000000)⟩⟩, ⟨.polynomial 53, [25, 46, 78], ⟨589, true, (16261/40000)⟩⟩, ⟨.polynomial 86, [7], ⟨123, true, (52163/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [79, 94, 102, 109, 10, 5, 1], ⟨568, true, (463527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [78, 90, 104, 38, 106, 94, 88], ⟨456, true, (139579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [79, 91, 105, 39, 43, 32, 48], ⟨679, true, (192911/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [77, 48, 18, 29, 14, 87, 4], ⟨579, true, (102659/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [77, 37, 107, 108, 114, 11, 4], ⟨236, true, (196563/1000000)⟩⟩]
def state67 : List Endpoint := [⟨236, true, (196563/1000000)⟩, ⟨579, true, (102659/500000)⟩, ⟨679, true, (192911/1000000)⟩, ⟨456, true, (139579/1000000)⟩, ⟨568, true, (463527/1000000)⟩, ⟨123, true, (52163/125000)⟩, ⟨589, true, (16261/40000)⟩, ⟨158, true, (543931/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [78, 38, 108, 109, 48, 28, 45], ⟨267, true, (12281/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [77, 30, 108, 110, 112, 18], ⟨36, true, (88451/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [78, 31, 109, 111, 115, 12, 29], ⟨268, true, (211811/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [77, 28, 106, 52, 46, 114, 113], ⟨57, true, (135711/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [77, 99, 32, 53, 118, 2, 113], ⟨67, true, (112989/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [77, 99, 106, 5, 16, 49], ⟨156, true, (85839/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [75, 56, 25, 109, 29, 9, 10], ⟨567, true, (209377/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 1,9, true⟩, [76, 57, 26, 110, 107, 61, 43], ⟨179, true, (5381/31250)⟩⟩]
def state68 : List Endpoint := [⟨179, true, (5381/31250)⟩, ⟨567, true, (209377/1000000)⟩, ⟨156, true, (85839/500000)⟩, ⟨67, true, (112989/1000000)⟩, ⟨57, true, (135711/500000)⟩, ⟨268, true, (211811/1000000)⟩, ⟨36, true, (88451/500000)⟩, ⟨267, true, (12281/62500)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [73, 94, 107, 109, 21, 105, 17], ⟨346, true, (463757/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [74, 95, 108, 110, 115, 49, 43], ⟨368, true, (117847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [73, 34, 45, 35, 104, 65, 96], ⟨167, true, (112393/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [73, 99, 58, 106, 107, 101, 19], ⟨478, true, (34701/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [72, 30, 0, 42, 25, 17, 118], ⟨237, true, (219763/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [72, 98, 37, 1, 54, 126, 125], ⟨27, true, (160261/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [73, 99, 38, 2, 111, 54, 51], ⟨137, true, (64407/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [74, 100, 39, 3, 6, 5, 41], ⟨367, true, (7801/40000)⟩⟩]
def state69 : List Endpoint := [⟨367, true, (7801/40000)⟩, ⟨137, true, (64407/250000)⟩, ⟨27, true, (160261/1000000)⟩, ⟨237, true, (219763/1000000)⟩, ⟨478, true, (34701/250000)⟩, ⟨167, true, (112393/1000000)⟩, ⟨368, true, (117847/1000000)⟩, ⟨346, true, (463757/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨367, true, (7801/40000)⟩, ⟨137, true, (64407/250000)⟩, ⟨27, true, (160261/1000000)⟩, ⟨237, true, (219763/1000000)⟩, ⟨478, true, (34701/250000)⟩, ⟨167, true, (112393/1000000)⟩, ⟨179, true, (5381/31250)⟩, ⟨567, true, (209377/1000000)⟩, ⟨156, true, (85839/500000)⟩, ⟨67, true, (112989/1000000)⟩, ⟨57, true, (135711/500000)⟩, ⟨268, true, (211811/1000000)⟩, ⟨36, true, (88451/500000)⟩, ⟨267, true, (12281/62500)⟩, ⟨236, true, (196563/1000000)⟩, ⟨579, true, (102659/500000)⟩, ⟨679, true, (192911/1000000)⟩, ⟨568, true, (463527/1000000)⟩, ⟨123, true, (52163/125000)⟩, ⟨158, true, (543931/1000000)⟩, ⟨258, true, (241453/500000)⟩, ⟨89, true, (248773/500000)⟩, ⟨59, true, (23207/62500)⟩, ⟨39, true, (125253/250000)⟩, ⟨178, true, (36897/250000)⟩, ⟨278, true, (25621/125000)⟩, ⟨168, true, (108741/1000000)⟩, ⟨256, true, (46223/200000)⟩, ⟨479, true, (177169/1000000)⟩, ⟨347, true, (1319/12500)⟩, ⟨369, true, (57831/250000)⟩, ⟨289, true, (413621/1000000)⟩, ⟨257, true, (84633/500000)⟩, ⟨147, true, (7397/31250)⟩, ⟨578, true, (1698/15625)⟩, ⟨379, true, (30261/200000)⟩, ⟨139, true, (26659/100000)⟩, ⟨358, true, (2911/31250)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨38, true, (23529/250000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 26, 30, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 46, 48, 51, 53, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [41, 69, 15, 34, 95, 40, 23], ⟨37, true, (246059/1000000)⟩⟩, ⟨.polynomial 54, [13, 92, 31], ⟨39, true, (250613/500000)⟩⟩, ⟨.polynomial 58, [11, 93, 18], ⟨79, true, (3989/10000)⟩⟩, ⟨.polynomial 60, [6, 90, 32], ⟨234, true, (418283/1000000)⟩⟩, ⟨.polynomial 61, [7, 36, 83], ⟨235, true, (482029/1000000)⟩⟩, ⟨.polynomial 62, [92, 30, 9], ⟨248, true, (109193/250000)⟩⟩, ⟨.polynomial 102, [33, 91, 14], ⟨125, true, (495793/1000000)⟩⟩, ⟨.polynomial 87, [92, 20, 12], ⟨127, true, (401889/1000000)⟩⟩]
def state70 : List Endpoint := [⟨127, true, (401889/1000000)⟩, ⟨125, true, (495793/1000000)⟩, ⟨248, true, (109193/250000)⟩, ⟨235, true, (482029/1000000)⟩, ⟨234, true, (418283/1000000)⟩, ⟨79, true, (3989/10000)⟩, ⟨39, true, (250613/500000)⟩, ⟨37, true, (246059/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 0, [93, 19, 34], ⟨128, true, (25847/62500)⟩⟩, ⟨.polynomial 93, [88, 10, 81], ⟨135, true, (638299/1000000)⟩⟩, ⟨.polynomial 63, [89, 10, 17], ⟨356, true, (248701/500000)⟩⟩, ⟨.polynomial 64, [90, 46, 26], ⟨359, true, (449623/1000000)⟩⟩, ⟨.polynomial 65, [45, 16, 36], ⟨148, true, (65387/125000)⟩⟩, ⟨.polynomial 67, [17, 41, 82], ⟨489, true, (408973/1000000)⟩⟩, ⟨.polynomial 94, [48, 29, 83], ⟨589, true, (40699/100000)⟩⟩, ⟨.polynomial 2, [114, 37, 111, 110, 80], ⟨25, true, (255821/1000000)⟩⟩]
def state71 : List Endpoint := [⟨25, true, (255821/1000000)⟩, ⟨589, true, (40699/100000)⟩, ⟨489, true, (408973/1000000)⟩, ⟨148, true, (65387/125000)⟩, ⟨359, true, (449623/1000000)⟩, ⟨356, true, (248701/500000)⟩, ⟨135, true, (638299/1000000)⟩, ⟨128, true, (25847/62500)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 3, [111, 107, 14, 109, 76], ⟨36, true, (22117/125000)⟩⟩, ⟨.polynomial 95, [116, 103, 113, 13, 71], ⟨24, true, (220587/1000000)⟩⟩, ⟨.polynomial 6, [117, 55, 113, 108, 75], ⟨38, true, (11767/125000)⟩⟩, ⟨.polynomial 89, [14, 55, 37, 7, 65], ⟨239, true, (36209/100000)⟩⟩, ⟨.polynomial 90, [38, 97, 110, 21, 75], ⟨138, true, (167811/1000000)⟩⟩, ⟨.polynomial 103, [103, 0, 101, 11, 69], ⟨358, true, (46701/500000)⟩⟩, ⟨.polynomial 71, [6, 10, 44, 17, 89], ⟨259, true, (168373/500000)⟩⟩, ⟨.polynomial 9, [16, 101, 108, 13, 79], ⟨156, true, (171903/1000000)⟩⟩]
def state72 : List Endpoint := [⟨156, true, (171903/1000000)⟩, ⟨259, true, (168373/500000)⟩, ⟨358, true, (46701/500000)⟩, ⟨138, true, (167811/1000000)⟩, ⟨239, true, (36209/100000)⟩, ⟨38, true, (11767/125000)⟩, ⟨24, true, (220587/1000000)⟩, ⟨36, true, (22117/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 10, [42, 95, 108, 14, 75], ⟨139, true, (133623/500000)⟩⟩, ⟨.polynomial 13, [16, 96, 109, 44, 76], ⟨189, true, (15/64)⟩⟩, ⟨.polynomial 96, [25, 95, 23, 103, 85], ⟨379, true, (37907/250000)⟩⟩, ⟨.polynomial 72, [8, 96, 48, 104, 86], ⟨389, true, (139103/1000000)⟩⟩, ⟨.polynomial 97, [48, 119, 13, 126, 59, 121, 78], ⟨68, true, (88913/500000)⟩⟩, ⟨.polynomial 92, [108, 23, 106, 118, 7, 116, 87], ⟨578, true, (108921/1000000)⟩⟩, ⟨.polynomial 22, [12, 109, 117, 125, 32, 112, 87], ⟨47, true, (139447/1000000)⟩⟩, ⟨.polynomial 24, [119, 110, 23, 113, 118, 21, 88], ⟨147, true, (59241/250000)⟩⟩]
def state73 : List Endpoint := [⟨147, true, (59241/250000)⟩, ⟨47, true, (139447/1000000)⟩, ⟨578, true, (108921/1000000)⟩, ⟨68, true, (88913/500000)⟩, ⟨389, true, (139103/1000000)⟩, ⟨379, true, (37907/250000)⟩, ⟨189, true, (15/64)⟩, ⟨139, true, (133623/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 28, [125, 7, 123, 22, 54, 110, 98], ⟨569, true, (5801/31250)⟩⟩, ⟨.polynomial 76, [122, 34, 108, 51, 120, 23, 81], ⟨257, true, (84943/500000)⟩⟩, ⟨.polynomial 77, [28, 9, 20, 52, 120, 13, 82], ⟨289, true, (416409/1000000)⟩⟩, ⟨.polynomial 78, [106, 49, 119, 24, 12, 113, 86], ⟨369, true, (232103/1000000)⟩⟩, ⟨.polynomial 98, [112, 113, 23, 115, 110, 37, 78], ⟨347, true, (105747/1000000)⟩⟩, ⟨.polynomial 99, [22, 6, 58, 112, 59, 41, 98], ⟨479, true, (177843/1000000)⟩⟩, ⟨.polynomial 79, [137, 5, 18, 131, 134, 27, 103], ⟨256, true, (29001/125000)⟩⟩, ⟨.polynomial 81, [119, 124, 33, 117, 129, 78, 97], ⟨168, true, (13619/125000)⟩⟩]
def state74 : List Endpoint := [⟨168, true, (13619/125000)⟩, ⟨256, true, (29001/125000)⟩, ⟨479, true, (177843/1000000)⟩, ⟨347, true, (105747/1000000)⟩, ⟨369, true, (232103/1000000)⟩, ⟨289, true, (416409/1000000)⟩, ⟨257, true, (84943/500000)⟩, ⟨569, true, (5801/31250)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨168, true, (13619/125000)⟩, ⟨256, true, (29001/125000)⟩, ⟨479, true, (177843/1000000)⟩, ⟨347, true, (105747/1000000)⟩, ⟨369, true, (232103/1000000)⟩, ⟨289, true, (416409/1000000)⟩, ⟨257, true, (84943/500000)⟩, ⟨569, true, (5801/31250)⟩, ⟨147, true, (59241/250000)⟩, ⟨47, true, (139447/1000000)⟩, ⟨578, true, (108921/1000000)⟩, ⟨68, true, (88913/500000)⟩, ⟨389, true, (139103/1000000)⟩, ⟨379, true, (37907/250000)⟩, ⟨189, true, (15/64)⟩, ⟨139, true, (133623/500000)⟩, ⟨156, true, (171903/1000000)⟩, ⟨259, true, (168373/500000)⟩, ⟨358, true, (46701/500000)⟩, ⟨138, true, (167811/1000000)⟩, ⟨38, true, (11767/125000)⟩, ⟨24, true, (220587/1000000)⟩, ⟨36, true, (22117/125000)⟩, ⟨356, true, (248701/500000)⟩, ⟨135, true, (638299/1000000)⟩, ⟨127, true, (401889/1000000)⟩, ⟨234, true, (418283/1000000)⟩, ⟨79, true, (3989/10000)⟩, ⟨39, true, (250613/500000)⟩, ⟨137, true, (64407/250000)⟩, ⟨27, true, (160261/1000000)⟩, ⟨237, true, (219763/1000000)⟩, ⟨478, true, (34701/250000)⟩, ⟨179, true, (5381/31250)⟩, ⟨57, true, (135711/500000)⟩, ⟨268, true, (211811/1000000)⟩, ⟨579, true, (102659/500000)⟩, ⟨568, true, (463527/1000000)⟩, ⟨123, true, (52163/125000)⟩, ⟨59, true, (23207/62500)⟩, ⟨178, true, (36897/250000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨248, false, (76692808021/125000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨29, false, (433258089287/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 29, 30, 32, 36, 37, 38, 41, 42, 43, 44, 46, 50, 51, 55, 57, 58, 62, 64, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 100, [73, 35, 86, 37, 17, 0, 53], ⟨689, true, (228823/1000000)⟩⟩, ⟨.polynomial 34, [98, 72, 40, 80, 29, 11, 48], ⟨78, true, (216137/1000000)⟩⟩, ⟨.polynomial 35, [28, 42, 92, 81, 40, 34, 52], ⟨278, true, (25713/125000)⟩⟩, ⟨.polynomial 82, [93, 74, 44, 0, 89, 35, 57], ⟨178, true, (5909/40000)⟩⟩, ⟨.polynomial 39, [26, 97, 8], ⟨39, true, (502039/1000000)⟩⟩, ⟨.polynomial 41, [100, 98, 12], ⟨59, true, (23227/62500)⟩⟩, ⟨.polynomial 83, [40, 4, 16], ⟨58, true, (1864/3125)⟩⟩, ⟨.polynomial 43, [18, 100, 6], ⟨89, true, (499649/1000000)⟩⟩]
def state75 : List Endpoint := [⟨89, true, (499649/1000000)⟩, ⟨58, true, (1864/3125)⟩, ⟨59, true, (23227/62500)⟩, ⟨39, true, (502039/1000000)⟩, ⟨178, true, (5909/40000)⟩, ⟨278, true, (25713/125000)⟩, ⟨78, true, (216137/1000000)⟩, ⟨689, true, (228823/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 44, [39, 97, 11], ⟨234, true, (41851/100000)⟩⟩, ⟨.polynomial 45, [40, 15, 90], ⟨235, true, (482649/1000000)⟩⟩, ⟨.polynomial 101, [11, 97, 26], ⟨125, true, (496911/1000000)⟩⟩, ⟨.polynomial 47, [17, 8, 21], ⟨258, true, (484511/1000000)⟩⟩, ⟨.polynomial 85, [15, 25, 14], ⟨349, true, (217609/500000)⟩⟩, ⟨.polynomial 50, [21, 45, 9], ⟨148, true, (523493/1000000)⟩⟩, ⟨.polynomial 53, [24, 50, 85], ⟨589, true, (407239/1000000)⟩⟩, ⟨.polynomial 86, [6], ⟨123, true, (41851/100000)⟩⟩]
def state76 : List Endpoint := [⟨123, true, (41851/100000)⟩, ⟨589, true, (407239/1000000)⟩, ⟨148, true, (523493/1000000)⟩, ⟨349, true, (217609/500000)⟩, ⟨258, true, (484511/1000000)⟩, ⟨125, true, (496911/1000000)⟩, ⟨235, true, (482649/1000000)⟩, ⟨234, true, (41851/100000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [86, 101, 109, 116, 9, 4, 1], ⟨568, true, (232223/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [85, 97, 111, 39, 113, 101, 95], ⟨456, true, (139583/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [86, 98, 112, 40, 45, 31, 51], ⟨679, true, (12079/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [84, 51, 17, 28, 13, 94, 4], ⟨579, true, (25699/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [84, 36, 114, 115, 121, 10, 4], ⟨236, true, (196971/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [85, 37, 115, 116, 51, 27, 46], ⟨267, true, (49197/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [84, 29, 115, 117, 119, 17], ⟨36, true, (22133/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [85, 30, 116, 118, 122, 11, 28], ⟨268, true, (212501/1000000)⟩⟩]
def state77 : List Endpoint := [⟨268, true, (212501/1000000)⟩, ⟨36, true, (22133/125000)⟩, ⟨267, true, (49197/250000)⟩, ⟨236, true, (196971/1000000)⟩, ⟨579, true, (25699/125000)⟩, ⟨679, true, (12079/62500)⟩, ⟨456, true, (139583/1000000)⟩, ⟨568, true, (232223/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [84, 27, 113, 55, 25, 47, 6], ⟨567, true, (839/4000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [84, 106, 31, 56, 125, 2, 120], ⟨67, true, (113101/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [84, 106, 113, 5, 15, 50], ⟨156, true, (21509/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 1,9, true⟩, [82, 59, 24, 116, 113, 68, 41], ⟨179, true, (172277/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [79, 100, 113, 115, 19, 111, 15], ⟨346, true, (116179/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [80, 101, 114, 116, 121, 48, 41], ⟨368, true, (591/5000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [79, 32, 43, 33, 110, 72, 102], ⟨167, true, (56217/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [79, 105, 60, 112, 113, 107, 17], ⟨478, true, (27771/200000)⟩⟩]
def state78 : List Endpoint := [⟨478, true, (27771/200000)⟩, ⟨167, true, (56217/500000)⟩, ⟨368, true, (591/5000)⟩, ⟨346, true, (116179/250000)⟩, ⟨179, true, (172277/1000000)⟩, ⟨156, true, (21509/125000)⟩, ⟨67, true, (113101/1000000)⟩, ⟨567, true, (839/4000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨478, true, (27771/200000)⟩, ⟨167, true, (56217/500000)⟩, ⟨368, true, (591/5000)⟩, ⟨346, true, (116179/250000)⟩, ⟨179, true, (172277/1000000)⟩, ⟨156, true, (21509/125000)⟩, ⟨67, true, (113101/1000000)⟩, ⟨567, true, (839/4000)⟩, ⟨268, true, (212501/1000000)⟩, ⟨36, true, (22133/125000)⟩, ⟨267, true, (49197/250000)⟩, ⟨236, true, (196971/1000000)⟩, ⟨579, true, (25699/125000)⟩, ⟨679, true, (12079/62500)⟩, ⟨568, true, (232223/500000)⟩, ⟨123, true, (41851/100000)⟩, ⟨258, true, (484511/1000000)⟩, ⟨234, true, (41851/100000)⟩, ⟨89, true, (499649/1000000)⟩, ⟨59, true, (23227/62500)⟩, ⟨39, true, (502039/1000000)⟩, ⟨178, true, (5909/40000)⟩, ⟨278, true, (25713/125000)⟩, ⟨256, true, (29001/125000)⟩, ⟨479, true, (177843/1000000)⟩, ⟨347, true, (105747/1000000)⟩, ⟨369, true, (232103/1000000)⟩, ⟨289, true, (416409/1000000)⟩, ⟨257, true, (84943/500000)⟩, ⟨147, true, (59241/250000)⟩, ⟨578, true, (108921/1000000)⟩, ⟨379, true, (37907/250000)⟩, ⟨139, true, (133623/500000)⟩, ⟨358, true, (46701/500000)⟩, ⟨138, true, (167811/1000000)⟩, ⟨38, true, (11767/125000)⟩, ⟨24, true, (220587/1000000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨237, false, (374041692891/1000000000000)⟩, ⟨123, false, (30677254593/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 23, 24, 26, 27, 28, 29, 33, 34, 35, 36, 37, 38, 40, 42, 45, 47, 50, 51, 52, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [42, 21, 0, 29, 17, 15, 86], ⟨237, true, (110159/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [42, 66, 25, 1, 37, 94, 93], ⟨27, true, (40089/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [43, 67, 26, 2, 79, 36, 34], ⟨137, true, (258301/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [44, 68, 27, 3, 6, 5, 29], ⟨367, true, (195573/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [43, 69, 16, 34, 95, 39, 24], ⟨37, true, (123209/500000)⟩⟩, ⟨.polynomial 54, [14, 92, 31], ⟨39, true, (502167/1000000)⟩⟩, ⟨.polynomial 58, [12, 93, 19], ⟨79, true, (79873/200000)⟩⟩, ⟨.polynomial 60, [6, 90, 32], ⟨234, true, (83813/200000)⟩⟩]
def state79 : List Endpoint := [⟨234, true, (83813/200000)⟩, ⟨79, true, (79873/200000)⟩, ⟨39, true, (502167/1000000)⟩, ⟨37, true, (123209/500000)⟩, ⟨367, true, (195573/1000000)⟩, ⟨137, true, (258301/1000000)⟩, ⟨27, true, (40089/250000)⟩, ⟨237, true, (110159/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 61, [7, 36, 83], ⟨235, true, (120801/250000)⟩⟩, ⟨.polynomial 62, [92, 31, 9], ⟨248, true, (437559/1000000)⟩⟩, ⟨.polynomial 102, [33, 91, 15], ⟨125, true, (12427/25000)⟩⟩, ⟨.polynomial 87, [92, 21, 12], ⟨127, true, (201111/500000)⟩⟩, ⟨.polynomial 93, [87, 9, 80], ⟨135, true, (159743/250000)⟩⟩, ⟨.polynomial 63, [88, 9, 20], ⟨356, true, (498323/1000000)⟩⟩, ⟨.polynomial 64, [89, 45, 26], ⟨359, true, (22511/50000)⟩⟩, ⟨.polynomial 65, [44, 15, 36], ⟨148, true, (65443/125000)⟩⟩]
def state80 : List Endpoint := [⟨148, true, (65443/125000)⟩, ⟨359, true, (22511/50000)⟩, ⟨356, true, (498323/1000000)⟩, ⟨135, true, (159743/250000)⟩, ⟨127, true, (201111/500000)⟩, ⟨125, true, (12427/25000)⟩, ⟨248, true, (437559/1000000)⟩, ⟨235, true, (120801/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 94, [46, 28, 81], ⟨589, true, (407513/1000000)⟩⟩, ⟨.polynomial 2, [112, 36, 109, 108, 79], ⟨25, true, (127929/500000)⟩⟩, ⟨.polynomial 3, [109, 105, 12, 107, 75], ⟨36, true, (44271/250000)⟩⟩, ⟨.polynomial 95, [114, 101, 111, 11, 70], ⟨24, true, (110447/500000)⟩⟩, ⟨.polynomial 6, [115, 53, 111, 106, 74], ⟨38, true, (94169/1000000)⟩⟩, ⟨.polynomial 89, [12, 53, 36, 6, 65], ⟨239, true, (363719/1000000)⟩⟩, ⟨.polynomial 90, [37, 95, 108, 19, 74], ⟨138, true, (168279/1000000)⟩⟩, ⟨.polynomial 103, [101, 0, 99, 10, 69], ⟨358, true, (93543/1000000)⟩⟩]
def state81 : List Endpoint := [⟨358, true, (93543/1000000)⟩, ⟨138, true, (168279/1000000)⟩, ⟨239, true, (363719/1000000)⟩, ⟨38, true, (94169/1000000)⟩, ⟨24, true, (110447/500000)⟩, ⟨36, true, (44271/250000)⟩, ⟨25, true, (127929/500000)⟩, ⟨589, true, (407513/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 71, [6, 9, 43, 15, 88], ⟨259, true, (337617/1000000)⟩⟩, ⟨.polynomial 9, [14, 99, 106, 12, 78], ⟨156, true, (861/5000)⟩⟩, ⟨.polynomial 10, [41, 93, 106, 13, 75], ⟨139, true, (53523/200000)⟩⟩, ⟨.polynomial 96, [22, 92, 20, 100, 83], ⟨379, true, (75911/500000)⟩⟩, ⟨.polynomial 72, [7, 93, 46, 101, 84], ⟨389, true, (27921/200000)⟩⟩, ⟨.polynomial 97, [45, 116, 12, 123, 56, 118, 77], ⟨68, true, (178497/1000000)⟩⟩, ⟨.polynomial 92, [105, 20, 103, 115, 6, 113, 85], ⟨578, true, (54531/500000)⟩⟩, ⟨.polynomial 22, [11, 106, 114, 122, 29, 109, 85], ⟨47, true, (8719/62500)⟩⟩]
def state82 : List Endpoint := [⟨47, true, (8719/62500)⟩, ⟨578, true, (54531/500000)⟩, ⟨68, true, (178497/1000000)⟩, ⟨389, true, (27921/200000)⟩, ⟨379, true, (75911/500000)⟩, ⟨139, true, (53523/200000)⟩, ⟨156, true, (861/5000)⟩, ⟨259, true, (337617/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨47, true, (8719/62500)⟩, ⟨578, true, (54531/500000)⟩, ⟨68, true, (178497/1000000)⟩, ⟨389, true, (27921/200000)⟩, ⟨379, true, (75911/500000)⟩, ⟨139, true, (53523/200000)⟩, ⟨156, true, (861/5000)⟩, ⟨259, true, (337617/1000000)⟩, ⟨138, true, (168279/1000000)⟩, ⟨239, true, (363719/1000000)⟩, ⟨38, true, (94169/1000000)⟩, ⟨24, true, (110447/500000)⟩, ⟨36, true, (44271/250000)⟩, ⟨589, true, (407513/1000000)⟩, ⟨148, true, (65443/125000)⟩, ⟨356, true, (498323/1000000)⟩, ⟨135, true, (159743/250000)⟩, ⟨127, true, (201111/500000)⟩, ⟨248, true, (437559/1000000)⟩, ⟨234, true, (83813/200000)⟩, ⟨79, true, (79873/200000)⟩, ⟨39, true, (502167/1000000)⟩, ⟨137, true, (258301/1000000)⟩, ⟨237, true, (110159/500000)⟩, ⟨478, true, (27771/200000)⟩, ⟨179, true, (172277/1000000)⟩, ⟨268, true, (212501/1000000)⟩, ⟨236, true, (196971/1000000)⟩, ⟨579, true, (25699/125000)⟩, ⟨568, true, (232223/500000)⟩, ⟨123, true, (41851/100000)⟩, ⟨89, true, (499649/1000000)⟩, ⟨59, true, (23227/62500)⟩, ⟨178, true, (5909/40000)⟩, ⟨149, true, (118343/1000000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨359, false, (340857/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨249, false, (819460533253/1000000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨15, false, (319846380097/500000000000)⟩, ⟨48, false, (366343/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (623499/1000000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (195945822079/1000000000000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 24, 25, 26, 29, 31, 32, 36, 40, 43, 44, 46, 47, 50, 51, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 24, [79, 70, 17, 73, 78, 16, 49], ⟨147, true, (237111/1000000)⟩⟩, ⟨.polynomial 28, [85, 6, 83, 17, 33, 70, 59], ⟨569, true, (18583/100000)⟩⟩, ⟨.polynomial 76, [82, 24, 68, 32, 80, 18, 45], ⟨257, true, (34047/200000)⟩⟩, ⟨.polynomial 78, [65, 30, 78, 18, 10, 72, 49], ⟨369, true, (116283/500000)⟩⟩, ⟨.polynomial 98, [71, 72, 18, 74, 69, 26, 41], ⟨347, true, (26469/250000)⟩⟩, ⟨.polynomial 99, [18, 5, 36, 71, 37, 29, 58], ⟨479, true, (44563/250000)⟩⟩, ⟨.polynomial 79, [96, 4, 15, 90, 93, 21, 63], ⟨256, true, (23253/100000)⟩⟩, ⟨.polynomial 81, [78, 83, 25, 76, 88, 42, 57], ⟨168, true, (109071/1000000)⟩⟩]
def state83 : List Endpoint := [⟨168, true, (109071/1000000)⟩, ⟨256, true, (23253/100000)⟩, ⟨479, true, (44563/250000)⟩, ⟨347, true, (26469/250000)⟩, ⟨369, true, (116283/500000)⟩, ⟨257, true, (34047/200000)⟩, ⟨569, true, (18583/100000)⟩, ⟨147, true, (237111/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 100, [70, 34, 83, 37, 15, 0, 54], ⟨689, true, (45877/200000)⟩⟩, ⟨.polynomial 34, [95, 69, 41, 77, 30, 10, 49], ⟨78, true, (43287/200000)⟩⟩, ⟨.polynomial 35, [29, 43, 89, 78, 40, 34, 53], ⟨278, true, (206123/1000000)⟩⟩, ⟨.polynomial 82, [90, 71, 45, 0, 86, 35, 58], ⟨178, true, (147803/1000000)⟩⟩, ⟨.polynomial 39, [24, 94, 8], ⟨39, true, (10053/20000)⟩⟩, ⟨.polynomial 41, [97, 95, 11], ⟨59, true, (37183/100000)⟩⟩, ⟨.polynomial 43, [16, 96, 5], ⟨89, true, (250441/500000)⟩⟩, ⟨.polynomial 44, [38, 93, 10], ⟨234, true, (209597/500000)⟩⟩]
def state84 : List Endpoint := [⟨234, true, (209597/500000)⟩, ⟨89, true, (250441/500000)⟩, ⟨59, true, (37183/100000)⟩, ⟨39, true, (10053/20000)⟩, ⟨178, true, (147803/1000000)⟩, ⟨278, true, (206123/1000000)⟩, ⟨78, true, (43287/200000)⟩, ⟨689, true, (45877/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 45, [39, 13, 86], ⟨235, true, (483553/1000000)⟩⟩, ⟨.polynomial 50, [16, 41, 5], ⟨148, true, (523769/1000000)⟩⟩, ⟨.polynomial 53, [19, 46, 78], ⟨589, true, (203827/500000)⟩⟩, ⟨.polynomial 86, [3], ⟨123, true, (209597/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [78, 89, 103, 32, 105, 93, 87], ⟨456, true, (27917/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [79, 90, 104, 33, 41, 25, 46], ⟨679, true, (3023/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,9, false⟩, [77, 46, 12, 22, 8, 86, 3], ⟨579, true, (25719/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [77, 29, 106, 107, 113, 6, 3], ⟨236, true, (98601/500000)⟩⟩]
def state85 : List Endpoint := [⟨236, true, (98601/500000)⟩, ⟨579, true, (25719/125000)⟩, ⟨679, true, (3023/15625)⟩, ⟨456, true, (27917/200000)⟩, ⟨123, true, (209597/500000)⟩, ⟨589, true, (203827/500000)⟩, ⟨148, true, (523769/1000000)⟩, ⟨235, true, (483553/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨236, true, (98601/500000)⟩, ⟨579, true, (25719/125000)⟩, ⟨679, true, (3023/15625)⟩, ⟨456, true, (27917/200000)⟩, ⟨123, true, (209597/500000)⟩, ⟨148, true, (523769/1000000)⟩, ⟨234, true, (209597/500000)⟩, ⟨89, true, (250441/500000)⟩, ⟨59, true, (37183/100000)⟩, ⟨39, true, (10053/20000)⟩, ⟨178, true, (147803/1000000)⟩, ⟨256, true, (23253/100000)⟩, ⟨479, true, (44563/250000)⟩, ⟨347, true, (26469/250000)⟩, ⟨369, true, (116283/500000)⟩, ⟨257, true, (34047/200000)⟩, ⟨569, true, (18583/100000)⟩, ⟨147, true, (237111/1000000)⟩, ⟨578, true, (54531/500000)⟩, ⟨389, true, (27921/200000)⟩, ⟨379, true, (75911/500000)⟩, ⟨139, true, (53523/200000)⟩, ⟨138, true, (168279/1000000)⟩, ⟨38, true, (94169/1000000)⟩, ⟨24, true, (110447/500000)⟩, ⟨356, true, (498323/1000000)⟩, ⟨137, true, (258301/1000000)⟩, ⟨237, true, (110159/500000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨589, false, (61656701817/100000000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨489, false, (12418128531/20000000000)⟩, ⟨148, false, (366343/500000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨129, false, (22310756233/50000000000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨234, false, (30677254593/50000000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (287671422861/1000000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (623499/1000000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (51807387071/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 32, 34, 35, 39, 46, 47, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 108, 110, 111, 112, 113, 114] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [43, 16, 69, 70, 71, 9], ⟨36, true, (4429/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [42, 14, 67, 28, 12, 26, 4], ⟨567, true, (21/100)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [42, 60, 17, 29, 76, 1, 72], ⟨67, true, (22633/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [39, 53, 65, 67, 71, 25, 22], ⟨368, true, (118403/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 56, 30, 62, 63, 57, 9], ⟨478, true, (27777/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [37, 15, 0, 22, 11, 9, 73], ⟨237, true, (110317/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [37, 55, 18, 1, 30, 79, 78], ⟨27, true, (160411/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [38, 56, 19, 2, 67, 29, 28], ⟨137, true, (258681/1000000)⟩⟩]
def state86 : List Endpoint := [⟨137, true, (258681/1000000)⟩, ⟨27, true, (160411/1000000)⟩, ⟨237, true, (110317/500000)⟩, ⟨478, true, (27777/200000)⟩, ⟨368, true, (118403/1000000)⟩, ⟨67, true, (22633/200000)⟩, ⟨567, true, (21/100)⟩, ⟨36, true, (4429/25000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [37, 57, 9, 26, 79, 31, 17], ⟨37, true, (246641/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [38, 58, 10, 27, 34, 5, 23], ⟨367, true, (97951/500000)⟩⟩, ⟨.polynomial 58, [7, 79, 12], ⟨79, true, (399637/1000000)⟩⟩, ⟨.polynomial 60, [5, 77, 24], ⟨234, true, (41951/100000)⟩⟩, ⟨.polynomial 61, [6, 27, 70], ⟨235, true, (483869/1000000)⟩⟩, ⟨.polynomial 93, [71, 5, 65], ⟨135, true, (79919/125000)⟩⟩, ⟨.polynomial 63, [72, 4, 12], ⟨356, true, (249451/500000)⟩⟩, ⟨.polynomial 64, [73, 35, 16], ⟨359, true, (225287/500000)⟩⟩]
def state87 : List Endpoint := [⟨359, true, (225287/500000)⟩, ⟨356, true, (249451/500000)⟩, ⟨135, true, (79919/125000)⟩, ⟨235, true, (483869/1000000)⟩, ⟨234, true, (41951/100000)⟩, ⟨79, true, (399637/1000000)⟩, ⟨367, true, (97951/500000)⟩, ⟨37, true, (246641/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨359, true, (225287/500000)⟩, ⟨356, true, (249451/500000)⟩, ⟨135, true, (79919/125000)⟩, ⟨235, true, (483869/1000000)⟩, ⟨234, true, (41951/100000)⟩, ⟨79, true, (399637/1000000)⟩, ⟨37, true, (246641/1000000)⟩, ⟨137, true, (258681/1000000)⟩, ⟨27, true, (160411/1000000)⟩, ⟨237, true, (110317/500000)⟩, ⟨478, true, (27777/200000)⟩, ⟨236, true, (98601/500000)⟩, ⟨579, true, (25719/125000)⟩, ⟨123, true, (209597/500000)⟩, ⟨89, true, (250441/500000)⟩, ⟨59, true, (37183/100000)⟩, ⟨178, true, (147803/1000000)⟩, ⟨147, true, (237111/1000000)⟩, ⟨578, true, (54531/500000)⟩, ⟨139, true, (53523/200000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨158, false, (161316816159/200000000000)⟩, ⟨135, false, (873079/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨134, false, (43179/50000)⟩, ⟨259, false, (340857/500000)⟩, ⟨125, false, (20289787619/25000000000)⟩, ⟨239, false, (710467/1000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨78, false, (395579/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨58, false, (434553/500000)⟩, ⟨14, false, (366343/500000)⟩, ⟨39, false, (81769840307/100000000000)⟩, ⟨13, false, (319846380097/500000000000)⟩, ⟨35, false, (873079/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (6821/50000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨345, true, (126921/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (53788939629/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (4710212381/25000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 16, 17, 20, 23, 24, 26, 33, 34, 37, 44, 46, 49, 50, 51, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 65, [17, 10, 16], ⟨148, true, (523799/1000000)⟩⟩, ⟨.polynomial 94, [19, 13, 37], ⟨589, true, (203907/500000)⟩⟩, ⟨.polynomial 2, [59, 17, 57, 56, 35], ⟨25, true, (6397/25000)⟩⟩, ⟨.polynomial 95, [60, 52, 58, 7, 30], ⟨24, true, (221069/1000000)⟩⟩, ⟨.polynomial 89, [7, 23, 17, 4, 26], ⟨239, true, (7293/20000)⟩⟩, ⟨.polynomial 71, [2, 5, 20, 8, 40], ⟨259, true, (541/1600)⟩⟩, ⟨.polynomial 10, [19, 44, 53, 8, 32], ⟨139, true, (16739/62500)⟩⟩, ⟨.polynomial 96, [13, 43, 12, 49, 36], ⟨379, true, (75969/500000)⟩⟩]
def state88 : List Endpoint := [⟨379, true, (75969/500000)⟩, ⟨139, true, (16739/62500)⟩, ⟨259, true, (541/1600)⟩, ⟨239, true, (7293/20000)⟩, ⟨24, true, (221069/1000000)⟩, ⟨25, true, (6397/25000)⟩, ⟨589, true, (203907/500000)⟩, ⟨148, true, (523799/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 104, [11, 60, 8, 64, 3, 61, 33], ⟨36, true, (177223/1000000)⟩⟩, ⟨.polynomial 22, [5, 53, 59, 63, 17, 54, 37], ⟨47, true, (139537/1000000)⟩⟩, ⟨.polynomial 28, [63, 3, 62, 12, 25, 53, 44], ⟨569, true, (23243/125000)⟩⟩, ⟨.polynomial 76, [62, 18, 51, 24, 61, 13, 35], ⟨257, true, (2663/15625)⟩⟩, ⟨.polynomial 78, [50, 23, 59, 13, 6, 55, 38], ⟨369, true, (232849/1000000)⟩⟩, ⟨.polynomial 98, [54, 55, 12, 57, 52, 20, 34], ⟨347, true, (2119/20000)⟩⟩, ⟨.polynomial 99, [12, 4, 28, 54, 29, 24, 45], ⟨479, true, (44623/250000)⟩⟩, ⟨.polynomial 39, [6, 67, 2], ⟨39, true, (15721/31250)⟩⟩]
def state89 : List Endpoint := [⟨39, true, (15721/31250)⟩, ⟨479, true, (44623/250000)⟩, ⟨347, true, (2119/20000)⟩, ⟨369, true, (232849/1000000)⟩, ⟨257, true, (2663/15625)⟩, ⟨569, true, (23243/125000)⟩, ⟨47, true, (139537/1000000)⟩, ⟨36, true, (177223/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨39, true, (15721/31250)⟩, ⟨479, true, (44623/250000)⟩, ⟨347, true, (2119/20000)⟩, ⟨257, true, (2663/15625)⟩, ⟨569, true, (23243/125000)⟩, ⟨379, true, (75969/500000)⟩, ⟨237, true, (110317/500000)⟩, ⟨146, true, (189017/1000000)⟩, ⟨349, false, (37456027361/50000000000)⟩, ⟨235, false, (710467/1000000)⟩, ⟨59, false, (148120431921/250000000000)⟩, ⟨14, false, (366343/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (5007970827/8000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 4, 5, 8, 25, 36, 39, 44, 46, 48, 52, 53, 54, 58, 59, 60, 62, 64, 66, 68, 69, 70, 72] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [10, 4, 21, 22, 23, 0], ⟨36, true, (88613/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [10, 18, 4, 7, 25, 0, 23], ⟨67, true, (28301/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [10, 3, 7, 4, 18, 9, 15], ⟨167, true, (56237/500000)⟩⟩]
def state90 : List Endpoint := [⟨167, true, (56237/500000)⟩, ⟨67, true, (28301/250000)⟩, ⟨36, true, (88613/500000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor1 : Polynomial := [(1,[8]), (-1,[6]), ((-112839/366343),[])]
def factor2 : Polynomial := [(1,[5]),(-1,[3])]
def factor3 : Polynomial := [(1,[2]),(-1,[4])]
def factor4 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[1]), ((422357/1000000),[])]
def factor15 : Polynomial := [(-1,[3]), ((43179/50000),[])]
def factor16 : Polynomial := [(-1,[0]), ((394581/1000000),[])]
def factor17 : Polynomial := [(-1,[4]), ((873079/1000000),[])]
def factor18 : Polynomial := [(-1,[5]), ((43179/50000),[])]
def factor19 : Polynomial := [(1,[1]), ((-40653/250000),[])]
def factor20 : Polynomial := [(1,[7]), ((-1212/3125),[])]
def factor21 : Polynomial := [(1,[0]), ((-65447/500000),[])]
def factor22 : Polynomial := [(1,[6]), ((-15353/100000),[])]
def factor23 : Polynomial := [(-1,[9]), ((526473/1000000),[])]
def factor24 : Polynomial := [(-1,[13]), (1,[])]
def factor25 : Polynomial := [(-1,[12]), ((7031/15625),[])]
def factor26 : Polynomial := [(1,[12]), ((-38273/200000),[])]
def factor27 : Polynomial := [(-1,[2]), ((873079/1000000),[])]
def factor28 : Polynomial := [(1,[11]), ((-65447/500000),[])]
def factor29 : Polynomial := [(1,[3]), ((-623499/1000000),[])]
def factor30 : Polynomial := [(-1,[8]), ((780227/1000000),[])]
def factor31 : Polynomial := [(1,[9]), ((-171799/500000),[])]
def factor32 : Polynomial := [(1,[4]), ((-623499/1000000),[])]
def factor33 : Polynomial := [(-1,[7]), ((303287/500000),[])]
def factor34 : Polynomial := [(1,[8]), ((-603387/1000000),[])]
def factor35 : Polynomial := [(-1,[11]), ((351987/1000000),[])]
def factor36 : Polynomial := [(-1,[10]), (1,[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36], [(33,[14, 15]), (12,[16, 17]), (44,[14, 18]), (8,[19, 20]), (29,[21, 22]), (33,[19, 23]), (52,[19, 24]), (28,[21, 25]), (14,[16, 26]), (92,[27, 23]), (66,[27, 28]), (32,[29, 30]), (14,[17, 18]), (12,[17, 20]), (26,[17, 31]), (14,[32, 24]), (31,[18, 22]), (14,[18, 26]), (11,[33, 26]), (30,[34, 28]), (70,[30, 35]), (100,[31, 36]), (24,[34, 24]), (35,[23, 25]), (35,[36, 24]), (35,[28, 25]), (13,[0, 27]), (11,[1, 24]), (12,[2]), (11,[3]), (12,[4]), (41,[5]), (33,[6]), (44,[7]), (52,[8]), (26,[9]), (13,[10]), (66,[11]), (14,[12]), (35,[13])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state90, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := (p.lower_separation p.lowerP).2
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hd := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
    have hp : 0 ≤ (X 1).1-(X 0).1 := by linarith only [hd]
    have hu := hb (⟨14, false, (366343/500000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (0,4,1)) ≤ (((366343/500000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨167, true, (56237/500000)⟩) (by decide +kernel)
    change (((56237/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,1)) at hl
    rw [← signed_areaVars_index (6,7,1) true hs (by decide) (by decide +kernel)] at hl
    have hr := hb (⟨67, true, (28301/250000)⟩) (by decide +kernel)
    change (((28301/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,0)) at hr
    rw [← signed_areaVars_index (6,7,0) false hs (by decide) (by decide +kernel)] at hr
    have hbnd : h-a ≤ (((366343/500000):ℚ):ℝ) := by
      norm_num [sgArea,Bracket.eval,sarea,vertices,sixConfig,nConfig] at hu ⊢
      linarith only [hu]
    have he := ha_line_difference a h (X 0) (X 1)
    have hm := mul_le_mul_of_nonneg_right hbnd hp
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hr he hm ⊢
    nlinarith only [hl,hr,he,hm]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (422357/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (43179/50000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (394581/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (873079/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (43179/50000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (40653/250000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (1212/3125) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (65447/500000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (15353/100000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (526473/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (7031/15625) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (38273/200000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (873079/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (65447/500000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (623499/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (780227/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (171799/500000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (623499/1000000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (303287/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (603387/1000000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (351987/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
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
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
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
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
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
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  exact weighted_false p hbox hs hstate90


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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmpmmmppm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage2.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmmppmm
