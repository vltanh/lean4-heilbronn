module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRmmppm

/-! The scalar contradiction of the BC/SH route Rmmppmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmmpm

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (6,9,2) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-766311227/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((5590251751/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((844820595219/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-1477508683/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-226595816547/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-8316759439/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((5591960033/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-2581787973/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((5233036777/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-10816020303/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((1197466203/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-50554930401/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb20 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩]) ht12 (by rfl)
  let tb21 := (Bracket.fact (7,8,1) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht20 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨169, false, (10469386617/20000000000)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨69, false, (271496910417/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (69416594339/200000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (46729988069/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (1,6,9) true (10469386617/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((10469386617/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (101427016373/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((101427016373/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (28831097751/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((28831097751/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (278724070921/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((278724070921/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (426847/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((426847/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (34768098531/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((34768098531/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (364421/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((364421/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (317921244821/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((317921244821/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (364421/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((364421/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (278133760041/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((278133760041/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (54527156287/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((54527156287/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (271496910417/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((271496910417/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5894818313/13750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5894818313/13750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (186209/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((186209/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (218108217089/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((218108217089/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (208822976139/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((208822976139/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (158913/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((158913/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (900038281479/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((900038281479/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (79482753023/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((79482753023/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (359091738857/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((359091738857/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (33307065099/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-33307065099/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (7194285551/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-7194285551/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (221275929079/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-221275929079/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (73153/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-73153/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (69416594339/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-69416594339/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (484131663047/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-484131663047/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (228663182117/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-228663182117/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (140908261143/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-140908261143/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (3330748211/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-3330748211/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (46729988069/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-46729988069/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (35381209267/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-35381209267/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (41177023861/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-41177023861/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,4,5,8,9⟩
def clause : Clause := [[(-1,[45, 89]), (-1,[48, 59]), (1,[49, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,6,8⟩
def clause : Clause := [[(1,[39, 689]), (-1,[69, 389]), (-1,[89, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (1,[56, 234]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 6 0 4 8 9
def clause : Clause := [[(1,[48, 269]), (-1,[489, 26]), (-1,[89, 246]), (-1,[49, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (1,[46, 239]), (-1,[26, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (8,4,5,9,0) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(1,[234, 126]), (-1,[123, 246]), (-1,[236, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(1,[36, 689]), (-1,[68, 369]), (-1,[69, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 6 0 3 4 9
def clause : Clause := [[(1,[34, 269]), (-1,[349, 26]), (-1,[49, 236]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (1,[689, 13]), (-1,[89, 136]), (-1,[69, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.supportPent (8,4,5,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(-1,[136, 389]), (1,[138, 369]), (-1,[139, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,3,6,9⟩
def clause : Clause := [[(-1,[37, 679]), (1,[67, 379]), (-1,[79, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (1,[17, 578]), (-1,[78, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 8 3 6 7 9
def clause : Clause := [[(-1,[367, 89]), (-1,[679, 38]), (-1,[379, 68]), (1,[369, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 6 0 4 7 8
def clause : Clause := [[(-1,[47, 368]), (-1,[478, 36]), (1,[78, 346]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 7 9 0 3 1 6
def clause : Clause := [[(-1,[13, 679]), (-1,[136, 79]), (1,[16, 379]), (-1,[36, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 7 9 0 4 5 6
def clause : Clause := [[(-1,[45, 679]), (-1,[456, 79]), (1,[56, 479]), (-1,[46, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    signed_clause hs C51.terms (by
      have h := p.upper_area.1
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 9 0 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,7,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 52, 48], ⟨346, false, (92567/250000)⟩⟩, ⟨.polynomial 1, [67, 56, 66, 57, 13], ⟨36, true, (2593/25000)⟩⟩, ⟨.polynomial 2, [66, 55, 65, 62, 19], ⟨58, true, (40917/125000)⟩⟩, ⟨.polynomial 3, [77, 37, 68, 54, 11], ⟨38, true, (5021/50000)⟩⟩, ⟨.polynomial 4, [0, 45, 69, 46, 26], ⟨389, true, (61029/500000)⟩⟩, ⟨.polynomial 5, [73, 43, 3, 45, 26], ⟨356, true, (164871/1000000)⟩⟩, ⟨.polynomial 6, [4, 43, 71, 44, 27], ⟨369, true, (36753/250000)⟩⟩, ⟨.polynomial 7, [50, 42, 49, 45, 6], ⟨138, true, (67257/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (67257/500000)⟩, ⟨369, true, (36753/250000)⟩, ⟨356, true, (164871/1000000)⟩, ⟨389, true, (61029/500000)⟩, ⟨38, true, (5021/50000)⟩, ⟨58, true, (40917/125000)⟩, ⟨36, true, (2593/25000)⟩, ⟨346, false, (92567/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 41, 70, 51, 14], ⟨14, true, (235813/1000000)⟩⟩, ⟨.polynomial 9, [58, 37, 55, 39, 13], ⟨127, true, (8667/62500)⟩⟩, ⟨.polynomial 10, [53, 38, 50, 40, 14], ⟨137, true, (81369/500000)⟩⟩, ⟨.polynomial 11, [54, 36, 49, 40, 16], ⟨146, true, (216549/1000000)⟩⟩, ⟨.polynomial 12, [75, 38, 65, 44, 28], ⟨489, true, (2593/25000)⟩⟩, ⟨.polynomial 13, [78, 44, 73, 54, 30], ⟨359, true, (38541/250000)⟩⟩, ⟨.polynomial 14, [79, 37, 68, 7, 27], ⟨379, true, (72021/500000)⟩⟩, ⟨.polynomial 15, [70, 10, 68, 8, 35], ⟨689, true, (166313/1000000)⟩⟩]
def state1 : List Endpoint := [⟨689, true, (166313/1000000)⟩, ⟨379, true, (72021/500000)⟩, ⟨359, true, (38541/250000)⟩, ⟨489, true, (2593/25000)⟩, ⟨146, true, (216549/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨127, true, (8667/62500)⟩, ⟨14, true, (235813/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [76, 3, 69, 47, 33], ⟨589, true, (13989/125000)⟩⟩, ⟨.polynomial 17, [71, 1, 70, 40, 30], ⟨789, true, (36837/250000)⟩⟩, ⟨.polynomial 18, [67, 74, 6, 87, 66, 76, 36], ⟨126, true, (14349/100000)⟩⟩, ⟨.polynomial 19, [62, 75, 7, 15, 57, 82, 34], ⟨346, true, (14911/125000)⟩⟩, ⟨.polynomial 20, [58, 73, 45, 16, 57, 76, 35], ⟨369, true, (159103/1000000)⟩⟩, ⟨.polynomial 21, [65, 78, 54, 86, 64, 81, 27], ⟨49, true, (19369/50000)⟩⟩, ⟨.polynomial 22, [60, 75, 57, 79, 14, 77, 42], ⟨168, true, (135319/1000000)⟩⟩, ⟨.polynomial 23, [91, 71, 17, 96, 21, 73, 34], ⟨56, true, (180549/1000000)⟩⟩]
def state2 : List Endpoint := [⟨56, true, (180549/1000000)⟩, ⟨168, true, (135319/1000000)⟩, ⟨49, true, (19369/50000)⟩, ⟨369, true, (159103/1000000)⟩, ⟨346, true, (14911/125000)⟩, ⟨126, true, (14349/100000)⟩, ⟨789, true, (36837/250000)⟩, ⟨589, true, (13989/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [1, 97, 80, 73, 82, 72, 31], ⟨16, true, (33529/200000)⟩⟩, ⟨.polynomial 25, [63, 72, 60, 74, 17, 73, 36], ⟨168, true, (150073/1000000)⟩⟩, ⟨.polynomial 26, [70, 96, 90, 78, 94, 74, 48], ⟨256, true, (3889/31250)⟩⟩, ⟨.polynomial 27, [14, 97, 80, 75, 5, 72, 45], ⟨269, true, (173387/1000000)⟩⟩, ⟨.polynomial 28, [101, 66, 76, 95, 98, 71, 37], ⟨46, true, (64813/500000)⟩⟩, ⟨.polynomial 29, [0, 21, 85, 72, 92, 67, 50], ⟨468, true, (66477/500000)⟩⟩, ⟨.polynomial 30, [6, 22, 86, 70, 27, 68, 51], ⟨568, true, (41003/250000)⟩⟩, ⟨.polynomial 31, [104, 10, 79, 96, 101, 72, 39], ⟨46, true, (38471/250000)⟩⟩]
def state3 : List Endpoint := [⟨46, true, (38471/250000)⟩, ⟨568, true, (41003/250000)⟩, ⟨468, true, (66477/500000)⟩, ⟨46, true, (64813/500000)⟩, ⟨269, true, (173387/1000000)⟩, ⟨256, true, (3889/31250)⟩, ⟨168, true, (150073/1000000)⟩, ⟨16, true, (33529/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [65, 17, 60, 73, 62, 18, 37], ⟨457, true, (2201/20000)⟩⟩, ⟨.polynomial 33, [56, 24, 87, 21, 88, 63, 36], ⟨67, true, (16219/125000)⟩⟩, ⟨.polynomial 34, [97, 61, 21, 95, 87, 1, 51], ⟨578, true, (67023/500000)⟩⟩, ⟨.polynomial 35, [98, 59, 22, 94, 88, 65, 52], ⟨178, true, (2997/25000)⟩⟩, ⟨.polynomial 36, [80, 60, 69, 21, 79, 63, 42], ⟨479, true, (13903/125000)⟩⟩, ⟨.polynomial 37, [35, 5, 17], ⟨34, true, (94223/250000)⟩⟩, ⟨.polynomial 38, [36, 13, 76], ⟨13, true, (72873/200000)⟩⟩, ⟨.polynomial 39, [37, 5, 75], ⟨37, true, (40809/125000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (40809/125000)⟩, ⟨13, true, (72873/200000)⟩, ⟨34, true, (94223/250000)⟩, ⟨479, true, (13903/125000)⟩, ⟨178, true, (2997/25000)⟩, ⟨578, true, (67023/500000)⟩, ⟨67, true, (16219/125000)⟩, ⟨457, true, (2201/20000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [8, 96, 10], ⟨48, true, (189919/500000)⟩⟩, ⟨.polynomial 41, [7, 95, 64], ⟨69, true, (39469/125000)⟩⟩, ⟨.polynomial 42, [94, 90, 22], ⟨234, true, (38161/125000)⟩⟩, ⟨.polynomial 43, [95, 24, 81], ⟨123, true, (32949/100000)⟩⟩, ⟨.polynomial 44, [96, 16, 23], ⟨239, true, (42549/100000)⟩⟩, ⟨.polynomial 45, [18, 90, 14], ⟨258, true, (19073/50000)⟩⟩, ⟨.polynomial 46, [35, 31, 70], ⟨139, true, (19989/50000)⟩⟩, ⟨.polynomial 47, [14, 77, 75], ⟨145, true, (5921/20000)⟩⟩]
def state5 : List Endpoint := [⟨145, true, (5921/20000)⟩, ⟨139, true, (19989/50000)⟩, ⟨258, true, (19073/50000)⟩, ⟨239, true, (42549/100000)⟩, ⟨123, true, (32949/100000)⟩, ⟨234, true, (38161/125000)⟩, ⟨69, true, (39469/125000)⟩, ⟨48, true, (189919/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨145, true, (5921/20000)⟩, ⟨139, true, (19989/50000)⟩, ⟨258, true, (19073/50000)⟩, ⟨239, true, (42549/100000)⟩, ⟨123, true, (32949/100000)⟩, ⟨234, true, (38161/125000)⟩, ⟨69, true, (39469/125000)⟩, ⟨48, true, (189919/500000)⟩, ⟨37, true, (40809/125000)⟩, ⟨13, true, (72873/200000)⟩, ⟨34, true, (94223/250000)⟩, ⟨479, true, (13903/125000)⟩, ⟨178, true, (2997/25000)⟩, ⟨578, true, (67023/500000)⟩, ⟨67, true, (16219/125000)⟩, ⟨46, true, (38471/250000)⟩, ⟨256, true, (3889/31250)⟩, ⟨168, true, (150073/1000000)⟩, ⟨16, true, (33529/200000)⟩, ⟨49, true, (19369/50000)⟩, ⟨789, true, (36837/250000)⟩, ⟨589, true, (13989/125000)⟩, ⟨379, true, (72021/500000)⟩, ⟨489, true, (2593/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨127, true, (8667/62500)⟩, ⟨356, true, (164871/1000000)⟩, ⟨389, true, (61029/500000)⟩, ⟨38, true, (5021/50000)⟩, ⟨36, true, (2593/25000)⟩, ⟨189, false, (69/100)⟩, ⟨169, false, (10469386617/20000000000)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨69, false, (271496910417/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (69416594339/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 21, 22, 23, 26, 30, 31, 33, 35, 37, 38, 42, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 78, 79, 80, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 116, 118, 119, 120, 121, 122] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [56, 11, 53], ⟨149, true, (37153/125000)⟩⟩, ⟨.polynomial 49, [56, 14, 13], ⟨158, true, (173463/500000)⟩⟩, ⟨.polynomial 50, [14, 55, 22], ⟨189, true, (90057/250000)⟩⟩, ⟨.polynomial 51, [3], ⟨134, false, (14079/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [54, 64, 22, 33, 14, 69], ⟨346, true, (127311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [55, 65, 23, 34, 85, 6], ⟨369, true, (83357/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [56, 66, 24, 35, 85, 72, 6], ⟨456, true, (190551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [57, 67, 25, 36, 26, 70, 6], ⟨469, true, (264133/1000000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (264133/1000000)⟩, ⟨456, true, (190551/1000000)⟩, ⟨369, true, (83357/500000)⟩, ⟨346, true, (127311/1000000)⟩, ⟨134, false, (14079/20000)⟩, ⟨189, true, (90057/250000)⟩, ⟨158, true, (173463/500000)⟩, ⟨149, true, (37153/125000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [58, 68, 26, 37, 80, 35, 5], ⟨689, true, (122279/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [58, 3, 15, 38, 16, 73, 32], ⟨468, true, (76401/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [59, 32, 83, 18, 38, 51], ⟨78, false, (38017/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [53, 63, 84, 25, 91, 5], ⟨379, true, (18427/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [54, 64, 85, 26, 31, 4], ⟨479, true, (55793/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [54, 4, 19, 87, 54], ⟨69, false, (534877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [55, 5, 20, 88, 100, 85, 17], ⟨236, true, (64221/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 10, 84, 0, 99, 96, 94], ⟨56, true, (5213/20000)⟩⟩]
def state7 : List Endpoint := [⟨56, true, (5213/20000)⟩, ⟨236, true, (64221/500000)⟩, ⟨69, false, (534877/1000000)⟩, ⟨479, true, (55793/500000)⟩, ⟨379, true, (18427/125000)⟩, ⟨78, false, (38017/62500)⟩, ⟨468, true, (76401/500000)⟩, ⟨689, true, (122279/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [56, 11, 85, 1, 20, 86], ⟨126, true, (166871/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [57, 12, 86, 2, 57], ⟨346, false, (167413/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [58, 13, 87, 3, 86, 80, 18], ⟨156, true, (347329/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [59, 14, 88, 4, 44, 43, 75], ⟨167, true, (115111/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [59, 46, 36, 5, 103, 29, 98], ⟨16, true, (172113/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [59, 81, 4, 6, 26, 86], ⟨346, true, (4189/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [60, 82, 5, 7, 24, 83, 20], ⟨568, true, (46621/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [58, 76, 11, 47, 89, 23, 80], ⟨457, true, (28713/200000)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (28713/200000)⟩, ⟨568, true, (46621/250000)⟩, ⟨346, true, (4189/31250)⟩, ⟨16, true, (172113/1000000)⟩, ⟨167, true, (115111/1000000)⟩, ⟨156, true, (347329/1000000)⟩, ⟨346, false, (167413/500000)⟩, ⟨126, true, (166871/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [58, 79, 80, 0, 90, 60], ⟨357, false, (13611/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [59, 80, 81, 1, 83, 57], ⟨578, false, (525161/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [59, 79, 13, 82, 36, 35, 106], ⟨37, true, (106267/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [60, 80, 14, 83, 42, 6, 33], ⟨67, true, (186481/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [61, 81, 15, 84, 6, 88, 22], ⟨367, true, (1417/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [62, 82, 16, 85, 19, 46, 20], ⟨678, true, (167319/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [61, 82, 83, 10, 30, 23, 87], ⟨457, true, (29281/200000)⟩⟩, ⟨.polynomial 52, [38, 72], ⟨489, true, (2461/20000)⟩⟩]
def state9 : List Endpoint := [⟨489, true, (2461/20000)⟩, ⟨457, true, (29281/200000)⟩, ⟨678, true, (167319/1000000)⟩, ⟨367, true, (1417/12500)⟩, ⟨67, true, (186481/1000000)⟩, ⟨37, true, (106267/250000)⟩, ⟨578, false, (525161/1000000)⟩, ⟨357, false, (13611/25000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨489, true, (2461/20000)⟩, ⟨457, true, (29281/200000)⟩, ⟨678, true, (167319/1000000)⟩, ⟨367, true, (1417/12500)⟩, ⟨67, true, (186481/1000000)⟩, ⟨37, true, (106267/250000)⟩, ⟨578, false, (525161/1000000)⟩, ⟨357, false, (13611/25000)⟩, ⟨568, true, (46621/250000)⟩, ⟨346, true, (4189/31250)⟩, ⟨167, true, (115111/1000000)⟩, ⟨156, true, (347329/1000000)⟩, ⟨346, false, (167413/500000)⟩, ⟨126, true, (166871/1000000)⟩, ⟨56, true, (5213/20000)⟩, ⟨236, true, (64221/500000)⟩, ⟨69, false, (534877/1000000)⟩, ⟨379, true, (18427/125000)⟩, ⟨78, false, (38017/62500)⟩, ⟨468, true, (76401/500000)⟩, ⟨689, true, (122279/500000)⟩, ⟨134, false, (14079/20000)⟩, ⟨46, true, (38471/250000)⟩, ⟨168, true, (150073/1000000)⟩, ⟨589, true, (13989/125000)⟩, ⟨137, true, (81369/500000)⟩, ⟨127, true, (8667/62500)⟩, ⟨389, true, (61029/500000)⟩, ⟨38, true, (5021/50000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 28, 47, 49, 53, 56, 57, 59, 60, 62, 65, 67, 68, 69, 70, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 105, 106, 107, 108, 109, 111, 112, 114, 116, 117, 118] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [22, 65, 19], ⟨48, true, (199843/500000)⟩⟩, ⟨.polynomial 54, [15, 66, 9], ⟨58, true, (270067/500000)⟩⟩, ⟨.polynomial 55, [6, 66, 48], ⟨69, true, (372481/1000000)⟩⟩, ⟨.polynomial 56, [68, 0, 23], ⟨89, true, (710039/1000000)⟩⟩, ⟨.polynomial 56, [40, 69, 1], ⟨689, false, (203477/500000)⟩⟩, ⟨.polynomial 0, [20, 66, 14], ⟨234, true, (35549/100000)⟩⟩, ⟨.polynomial 57, [21, 19, 60], ⟨123, true, (388313/1000000)⟩⟩, ⟨.polynomial 58, [68, 67, 26], ⟨248, true, (169401/500000)⟩⟩]
def state10 : List Endpoint := [⟨248, true, (169401/500000)⟩, ⟨123, true, (388313/1000000)⟩, ⟨234, true, (35549/100000)⟩, ⟨689, false, (203477/500000)⟩, ⟨89, true, (710039/1000000)⟩, ⟨69, true, (372481/1000000)⟩, ⟨58, true, (270067/500000)⟩, ⟨48, true, (199843/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [33, 25, 55], ⟨139, true, (201577/500000)⟩⟩, ⟨.polynomial 60, [10, 59, 58], ⟨145, true, (66481/200000)⟩⟩, ⟨.polynomial 61, [20, 57, 56], ⟨169, true, (301111/1000000)⟩⟩, ⟨.polynomial 1, [39, 8, 81, 76, 47], ⟨36, true, (29213/250000)⟩⟩, ⟨.polynomial 62, [5, 73, 27, 74, 47], ⟨126, true, (88353/500000)⟩⟩, ⟨.polynomial 3, [87, 40, 83, 76, 46], ⟨38, true, (1627/15625)⟩⟩, ⟨.polynomial 6, [2, 5, 84, 68, 58], ⟨369, true, (17559/100000)⟩⟩, ⟨.polynomial 63, [8, 72, 78, 73, 50], ⟨138, true, (34727/250000)⟩⟩]
def state11 : List Endpoint := [⟨138, true, (34727/250000)⟩, ⟨369, true, (17559/100000)⟩, ⟨38, true, (1627/15625)⟩, ⟨126, true, (88353/500000)⟩, ⟨36, true, (29213/250000)⟩, ⟨169, true, (301111/1000000)⟩, ⟨145, true, (66481/200000)⟩, ⟨139, true, (201577/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [75, 0, 73, 71, 37], ⟨358, true, (49637/500000)⟩⟩, ⟨.polynomial 7, [75, 70, 74, 71, 29], ⟨138, true, (9297/62500)⟩⟩, ⟨.polynomial 65, [12, 8, 80, 77, 39], ⟨245, true, (134241/500000)⟩⟩, ⟨.polynomial 66, [84, 4, 16, 72, 14], ⟨36, true, (125249/1000000)⟩⟩, ⟨.polynomial 67, [85, 9, 17, 43, 15], ⟨16, true, (51543/250000)⟩⟩, ⟨.polynomial 68, [26, 70, 89, 46, 28], ⟨17, true, (100407/1000000)⟩⟩, ⟨.polynomial 69, [8, 22, 18, 79, 63], ⟨389, true, (3101/25000)⟩⟩, ⟨.polynomial 12, [22, 47, 19, 75, 62], ⟨489, true, (126959/1000000)⟩⟩]
def state12 : List Endpoint := [⟨489, true, (126959/1000000)⟩, ⟨389, true, (3101/25000)⟩, ⟨17, true, (100407/1000000)⟩, ⟨16, true, (51543/250000)⟩, ⟨36, true, (125249/1000000)⟩, ⟨245, true, (134241/500000)⟩, ⟨138, true, (9297/62500)⟩, ⟨358, true, (49637/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [94, 70, 88, 9, 40], ⟨379, true, (151197/1000000)⟩⟩, ⟨.polynomial 17, [89, 45, 21, 71, 41], ⟨789, true, (165977/1000000)⟩⟩, ⟨.polynomial 70, [85, 4, 16, 31, 84, 94, 58], ⟨47, true, (14433/62500)⟩⟩, ⟨.polynomial 71, [82, 92, 38, 13, 81, 25, 65], ⟨356, true, (22817/125000)⟩⟩, ⟨.polynomial 20, [82, 24, 17, 14, 19, 93, 66], ⟨369, true, (5659/31250)⟩⟩, ⟨.polynomial 21, [88, 95, 19, 99, 87, 96, 61], ⟨49, true, (86159/200000)⟩⟩, ⟨.polynomial 25, [84, 22, 83, 92, 12, 91, 65], ⟨168, true, (162451/1000000)⟩⟩, ⟨.polynomial 72, [87, 102, 1, 46, 101, 92, 76], ⟨269, true, (49181/250000)⟩⟩]
def state13 : List Endpoint := [⟨269, true, (49181/250000)⟩, ⟨168, true, (162451/1000000)⟩, ⟨49, true, (86159/200000)⟩, ⟨369, true, (5659/31250)⟩, ⟨356, true, (22817/125000)⟩, ⟨47, true, (14433/62500)⟩, ⟨789, true, (165977/1000000)⟩, ⟨379, true, (151197/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 29, [54, 14, 97, 90, 31, 86, 76], ⟨468, true, (159183/1000000)⟩⟩, ⟨.polynomial 30, [47, 15, 98, 88, 31, 87, 77], ⟨568, true, (217917/1000000)⟩⟩, ⟨.polynomial 73, [99, 25, 30, 88, 31, 16, 78], ⟨689, true, (4999/20000)⟩⟩, ⟨.polynomial 74, [34, 6, 11, 15, 5, 88, 71], ⟨346, true, (147109/1000000)⟩⟩, ⟨.polynomial 31, [109, 7, 97, 106, 107, 92, 69], ⟨46, true, (158853/1000000)⟩⟩, ⟨.polynomial 34, [36, 85, 13, 105, 33, 38, 77], ⟨578, true, (183087/1000000)⟩⟩, ⟨.polynomial 75, [90, 16, 36, 88, 37, 87, 80], ⟨178, true, (35051/250000)⟩⟩, ⟨.polynomial 36, [98, 86, 29, 14, 97, 87, 71], ⟨479, true, (123021/1000000)⟩⟩]
def state14 : List Endpoint := [⟨479, true, (123021/1000000)⟩, ⟨178, true, (35051/250000)⟩, ⟨578, true, (183087/1000000)⟩, ⟨46, true, (158853/1000000)⟩, ⟨346, true, (147109/1000000)⟩, ⟨689, true, (4999/20000)⟩, ⟨568, true, (217917/1000000)⟩, ⟨468, true, (159183/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨479, true, (123021/1000000)⟩, ⟨178, true, (35051/250000)⟩, ⟨578, true, (183087/1000000)⟩, ⟨46, true, (158853/1000000)⟩, ⟨346, true, (147109/1000000)⟩, ⟨689, true, (4999/20000)⟩, ⟨568, true, (217917/1000000)⟩, ⟨468, true, (159183/1000000)⟩, ⟨269, true, (49181/250000)⟩, ⟨168, true, (162451/1000000)⟩, ⟨369, true, (5659/31250)⟩, ⟨356, true, (22817/125000)⟩, ⟨47, true, (14433/62500)⟩, ⟨789, true, (165977/1000000)⟩, ⟨379, true, (151197/1000000)⟩, ⟨489, true, (126959/1000000)⟩, ⟨389, true, (3101/25000)⟩, ⟨16, true, (51543/250000)⟩, ⟨36, true, (125249/1000000)⟩, ⟨245, true, (134241/500000)⟩, ⟨358, true, (49637/500000)⟩, ⟨38, true, (1627/15625)⟩, ⟨126, true, (88353/500000)⟩, ⟨145, true, (66481/200000)⟩, ⟨69, true, (372481/1000000)⟩, ⟨678, true, (167319/1000000)⟩, ⟨367, true, (1417/12500)⟩, ⟨67, true, (186481/1000000)⟩, ⟨578, false, (525161/1000000)⟩, ⟨56, true, (5213/20000)⟩, ⟨236, true, (64221/500000)⟩, ⟨78, false, (38017/62500)⟩, ⟨137, true, (81369/500000)⟩, ⟨127, true, (8667/62500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 26, 27, 30, 37, 42, 43, 44, 46, 54, 55, 58, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [18, 3, 4], ⟨34, true, (431211/1000000)⟩⟩, ⟨.polynomial 76, [19, 30, 12], ⟨35, true, (113687/200000)⟩⟩, ⟨.polynomial 38, [20, 19, 57], ⟨13, true, (424421/1000000)⟩⟩, ⟨.polynomial 77, [21, 47, 27], ⟨369, false, (320487/1000000)⟩⟩, ⟨.polynomial 78, [48, 67, 18], ⟨37, false, (28701/50000)⟩⟩, ⟨.polynomial 40, [8, 69, 12], ⟨48, true, (102759/250000)⟩⟩, ⟨.polynomial 79, [18, 69, 6], ⟨49, true, (446949/1000000)⟩⟩, ⟨.polynomial 80, [36, 71, 13], ⟨58, true, (571567/1000000)⟩⟩]
def state15 : List Endpoint := [⟨58, true, (571567/1000000)⟩, ⟨49, true, (446949/1000000)⟩, ⟨48, true, (102759/250000)⟩, ⟨37, false, (28701/50000)⟩, ⟨369, false, (320487/1000000)⟩, ⟨13, true, (424421/1000000)⟩, ⟨35, true, (113687/200000)⟩, ⟨34, true, (431211/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [25, 72, 17], ⟨18, true, (461623/1000000)⟩⟩, ⟨.polynomial 82, [73, 33, 14], ⟨89, true, (715431/1000000)⟩⟩, ⟨.polynomial 43, [40, 32, 65], ⟨123, true, (99537/250000)⟩⟩, ⟨.polynomial 44, [41, 19, 21], ⟨239, true, (253127/500000)⟩⟩, ⟨.polynomial 46, [44, 26, 60], ⟨139, true, (81387/200000)⟩⟩, ⟨.polynomial 48, [64, 13, 61], ⟨149, true, (309021/1000000)⟩⟩, ⟨.polynomial 49, [64, 16, 15], ⟨158, true, (416291/1000000)⟩⟩, ⟨.polynomial 50, [16, 63, 28], ⟨189, true, (399181/1000000)⟩⟩]
def state16 : List Endpoint := [⟨189, true, (399181/1000000)⟩, ⟨158, true, (416291/1000000)⟩, ⟨149, true, (309021/1000000)⟩, ⟨139, true, (81387/200000)⟩, ⟨239, true, (253127/500000)⟩, ⟨123, true, (99537/250000)⟩, ⟨89, true, (715431/1000000)⟩, ⟨18, true, (461623/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 83, [10, 47], ⟨478, true, (33327/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [62, 72, 34, 35, 16, 75], ⟨346, true, (150239/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [63, 73, 35, 36, 86, 5], ⟨369, true, (181659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [64, 74, 36, 37, 12, 75, 5], ⟨469, true, (138719/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [65, 75, 37, 38, 12, 40, 5], ⟨568, true, (46159/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 1,9, false⟩, [66, 76, 38, 39, 63, 57], ⟨169, false, (16121/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 77, 39, 40, 12, 38, 6], ⟨689, true, (264731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [18, 49, 50, 41, 17, 80, 6], ⟨468, true, (85937/500000)⟩⟩]
def state17 : List Endpoint := [⟨468, true, (85937/500000)⟩, ⟨689, true, (264731/1000000)⟩, ⟨169, false, (16121/31250)⟩, ⟨568, true, (46159/200000)⟩, ⟨469, true, (138719/500000)⟩, ⟨369, true, (181659/1000000)⟩, ⟨346, true, (150239/1000000)⟩, ⟨478, true, (33327/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [68, 5, 48, 42, 21, 89], ⟨16, true, (207447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [69, 6, 49, 43, 46, 66], ⟨68, false, (234173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [70, 7, 50, 44, 70], ⟨69, false, (511309/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,8, true⟩, [0, 74, 90, 54, 1, 68], ⟨78, false, (29883/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [1, 75, 91, 55, 96, 9], ⟨379, true, (15927/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [2, 76, 92, 56, 23, 5, 44], ⟨478, true, (93399/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [3, 77, 93, 57, 23, 10], ⟨479, true, (26351/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 1,8, true⟩, [4, 78, 94, 58, 22, 40, 65], ⟨178, false, (325487/1000000)⟩⟩]
def state18 : List Endpoint := [⟨178, false, (325487/1000000)⟩, ⟨479, true, (26351/200000)⟩, ⟨478, true, (93399/500000)⟩, ⟨379, true, (15927/100000)⟩, ⟨78, false, (29883/50000)⟩, ⟨69, false, (511309/1000000)⟩, ⟨68, false, (234173/1000000)⟩, ⟨16, true, (207447/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨178, false, (325487/1000000)⟩, ⟨479, true, (26351/200000)⟩, ⟨478, true, (93399/500000)⟩, ⟨379, true, (15927/100000)⟩, ⟨78, false, (29883/50000)⟩, ⟨69, false, (511309/1000000)⟩, ⟨16, true, (207447/1000000)⟩, ⟨468, true, (85937/500000)⟩, ⟨689, true, (264731/1000000)⟩, ⟨169, false, (16121/31250)⟩, ⟨568, true, (46159/200000)⟩, ⟨369, true, (181659/1000000)⟩, ⟨346, true, (150239/1000000)⟩, ⟨239, true, (253127/500000)⟩, ⟨123, true, (99537/250000)⟩, ⟨89, true, (715431/1000000)⟩, ⟨369, false, (320487/1000000)⟩, ⟨13, true, (424421/1000000)⟩, ⟨35, true, (113687/200000)⟩, ⟨34, true, (431211/1000000)⟩, ⟨178, true, (35051/250000)⟩, ⟨46, true, (158853/1000000)⟩, ⟨168, true, (162451/1000000)⟩, ⟨389, true, (3101/25000)⟩, ⟨36, true, (125249/1000000)⟩, ⟨245, true, (134241/500000)⟩, ⟨145, true, (66481/200000)⟩, ⟨69, true, (372481/1000000)⟩, ⟨678, true, (167319/1000000)⟩, ⟨67, true, (186481/1000000)⟩, ⟨578, false, (525161/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨127, true, (8667/62500)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 20, 21, 22, 28, 29, 30, 31, 33, 35, 41, 48, 50, 51, 55, 56, 57, 59, 60, 64, 65, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [5, 43, 59, 29, 15, 8], ⟨789, true, (178277/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [5, 29, 61, 30, 62, 40], ⟨56, false, (238981/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [40, 10, 29, 62, 69, 60, 15], ⟨236, true, (34263/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [40, 15, 59, 0, 68, 21, 65], ⟨56, true, (268211/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [41, 16, 60, 1, 18, 61], ⟨126, true, (185843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [42, 17, 61, 2, 37, 36, 52], ⟨167, true, (58497/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [42, 57, 1, 3, 31, 61, 32], ⟨456, true, (3192/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [40, 51, 8, 54, 26, 24, 70], ⟨37, true, (118363/250000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (118363/250000)⟩, ⟨456, true, (3192/15625)⟩, ⟨167, true, (58497/500000)⟩, ⟨126, true, (185843/1000000)⟩, ⟨56, true, (268211/1000000)⟩, ⟨236, true, (34263/250000)⟩, ⟨56, false, (238981/500000)⟩, ⟨789, true, (178277/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [41, 52, 9, 55, 29, 14, 35], ⟨67, true, (208967/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [42, 53, 10, 56, 21, 60, 20], ⟨367, true, (29721/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [43, 54, 11, 57, 17, 32, 18], ⟨678, true, (45567/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [20, 54, 55, 5, 37, 4, 59], ⟨457, true, (156221/1000000)⟩⟩, ⟨.polynomial 84, [4, 71, 15], ⟨39, true, (362861/500000)⟩⟩, ⟨.polynomial 84, [53, 5, 72], ⟨379, false, (50353/200000)⟩⟩, ⟨.polynomial 53, [35, 74, 21], ⟨48, true, (423727/1000000)⟩⟩, ⟨.polynomial 54, [11, 75, 25], ⟨58, true, (296003/500000)⟩⟩]
def state20 : List Endpoint := [⟨58, true, (296003/500000)⟩, ⟨48, true, (423727/1000000)⟩, ⟨379, false, (50353/200000)⟩, ⟨39, true, (362861/500000)⟩, ⟨457, true, (156221/1000000)⟩, ⟨678, true, (45567/250000)⟩, ⟨367, true, (29721/250000)⟩, ⟨67, true, (208967/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨58, true, (296003/500000)⟩, ⟨48, true, (423727/1000000)⟩, ⟨379, false, (50353/200000)⟩, ⟨39, true, (362861/500000)⟩, ⟨457, true, (156221/1000000)⟩, ⟨678, true, (45567/250000)⟩, ⟨367, true, (29721/250000)⟩, ⟨67, true, (208967/1000000)⟩, ⟨37, true, (118363/250000)⟩, ⟨456, true, (3192/15625)⟩, ⟨56, false, (238981/500000)⟩, ⟨789, true, (178277/1000000)⟩, ⟨178, false, (325487/1000000)⟩, ⟨478, true, (93399/500000)⟩, ⟨379, true, (15927/100000)⟩, ⟨78, false, (29883/50000)⟩, ⟨369, false, (320487/1000000)⟩, ⟨178, true, (35051/250000)⟩, ⟨389, true, (3101/25000)⟩, ⟨36, true, (125249/1000000)⟩, ⟨578, false, (525161/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨239, false, (364421/500000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 18, 19, 20, 32, 36, 39, 40, 46, 47, 49, 50, 51, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 80, 82, 83] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [7, 43, 29], ⟨69, true, (394967/1000000)⟩⟩, ⟨.polynomial 85, [8, 45, 6], ⟨78, true, (96847/200000)⟩⟩, ⟨.polynomial 85, [17, 46, 7], ⟨67, false, (40299/125000)⟩⟩, ⟨.polynomial 56, [28, 47, 2], ⟨689, false, (96117/250000)⟩⟩, ⟨.polynomial 86, [2, 47, 15], ⟨89, true, (94439/125000)⟩⟩, ⟨.polynomial 59, [26, 19, 35], ⟨139, true, (12969/31250)⟩⟩, ⟨.polynomial 60, [10, 39, 38], ⟨145, true, (342221/1000000)⟩⟩, ⟨.polynomial 3, [55, 25, 10, 49, 31], ⟨38, true, (108429/1000000)⟩⟩]
def state21 : List Endpoint := [⟨38, true, (108429/1000000)⟩, ⟨145, true, (342221/1000000)⟩, ⟨139, true, (12969/31250)⟩, ⟨89, true, (94439/125000)⟩, ⟨689, false, (96117/250000)⟩, ⟨67, false, (40299/125000)⟩, ⟨78, true, (96847/200000)⟩, ⟨69, true, (394967/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 4, [0, 45, 11, 46, 36], ⟨389, true, (128733/1000000)⟩⟩, ⟨.polynomial 6, [28, 3, 12, 45, 36], ⟨369, true, (187889/1000000)⟩⟩, ⟨.polynomial 87, [46, 1, 4, 45, 26], ⟨138, true, (19723/125000)⟩⟩, ⟨.polynomial 66, [55, 1, 10, 46, 7], ⟨36, true, (35247/250000)⟩⟩, ⟨.polynomial 88, [20, 41, 55, 18, 14], ⟨67, true, (54701/250000)⟩⟩, ⟨.polynomial 88, [21, 42, 56, 19, 10], ⟨379, true, (17087/100000)⟩⟩, ⟨.polynomial 89, [59, 31, 12, 46, 34], ⟨17, true, (5529/50000)⟩⟩, ⟨.polynomial 70, [55, 0, 8, 23, 54, 60, 38], ⟨47, true, (51391/200000)⟩⟩]
def state22 : List Endpoint := [⟨47, true, (51391/200000)⟩, ⟨17, true, (5529/50000)⟩, ⟨379, true, (17087/100000)⟩, ⟨67, true, (54701/250000)⟩, ⟨36, true, (35247/250000)⟩, ⟨138, true, (19723/125000)⟩, ⟨369, true, (187889/1000000)⟩, ⟨389, true, (128733/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 90, [22, 11, 45, 8, 2, 60, 31], ⟨369, true, (12109/62500)⟩⟩, ⟨.polynomial 73, [61, 11, 12, 53, 16, 6, 13], ⟨13, true, (27827/62500)⟩⟩, ⟨.polynomial 91, [2, 53, 31, 6, 19, 24, 33], ⟨346, true, (33667/200000)⟩⟩, ⟨.polynomial 31, [66, 2, 60, 22, 65, 56, 43], ⟨46, true, (518/3125)⟩⟩, ⟨.polynomial 75, [54, 5, 20, 53, 21, 52, 32], ⟨45, true, (40227/125000)⟩⟩, ⟨.polynomial 92, [3, 50, 57, 64, 9, 51, 23], ⟨16, true, (125449/500000)⟩⟩, ⟨.polynomial 93, [1, 51, 31, 65, 2, 53, 32], ⟨479, true, (6731/50000)⟩⟩, ⟨.polynomial 37, [11, 3, 4], ⟨34, true, (475083/1000000)⟩⟩]
def state23 : List Endpoint := [⟨34, true, (475083/1000000)⟩, ⟨479, true, (6731/50000)⟩, ⟨16, true, (125449/500000)⟩, ⟨45, true, (40227/125000)⟩, ⟨46, true, (518/3125)⟩, ⟨346, true, (33667/200000)⟩, ⟨13, true, (27827/62500)⟩, ⟨369, true, (12109/62500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨34, true, (475083/1000000)⟩, ⟨479, true, (6731/50000)⟩, ⟨16, true, (125449/500000)⟩, ⟨346, true, (33667/200000)⟩, ⟨47, true, (51391/200000)⟩, ⟨379, true, (17087/100000)⟩, ⟨67, true, (54701/250000)⟩, ⟨36, true, (35247/250000)⟩, ⟨367, true, (29721/250000)⟩, ⟨137, true, (81369/500000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨79, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 5, 8, 10, 11, 12, 30, 45, 46, 50, 51, 53, 54, 57, 60, 61, 67] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 38, [7, 2, 16], ⟨13, true, (242443/500000)⟩⟩, ⟨.polynomial 39, [8, 7, 9], ⟨37, true, (119669/250000)⟩⟩, ⟨.polynomial 78, [0, 20, 7], ⟨39, true, (371273/500000)⟩⟩, ⟨.polynomial 79, [7, 21, 4], ⟨49, true, (19383/40000)⟩⟩, ⟨.polynomial 41, [10, 22, 17], ⟨69, true, (101201/250000)⟩⟩, ⟨.polynomial 46, [14, 10, 19], ⟨139, true, (26663/62500)⟩⟩, ⟨.polynomial 48, [21, 7, 20], ⟨149, true, (16031/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [19, 23, 9, 14, 4, 1], ⟨369, true, (101597/500000)⟩⟩]
def state24 : List Endpoint := [⟨369, true, (101597/500000)⟩, ⟨149, true, (16031/50000)⟩, ⟨139, true, (26663/62500)⟩, ⟨69, true, (101201/250000)⟩, ⟨49, true, (19383/40000)⟩, ⟨39, true, (371273/500000)⟩, ⟨37, true, (119669/250000)⟩, ⟨13, true, (242443/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [20, 24, 10, 15, 4, 25, 1], ⟨469, true, (287463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [20, 1, 4, 16, 20], ⟨36, false, (210219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [21, 2, 5, 17, 21], ⟨69, false, (94807/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,3, true⟩, [0, 24, 29, 17, 1, 22], ⟨37, false, (538411/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [1, 25, 30, 18, 8, 3], ⟨479, true, (18933/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [23, 27, 0, 28, 13, 12, 10], ⟨37, true, (262683/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [24, 28, 1, 29, 17, 30, 6], ⟨367, true, (25183/200000)⟩⟩, ⟨.polynomial 94, [3, 22, 0], ⟨67, false, (67877/250000)⟩⟩]
def state25 : List Endpoint := [⟨67, false, (67877/250000)⟩, ⟨367, true, (25183/200000)⟩, ⟨37, true, (262683/500000)⟩, ⟨479, true, (18933/125000)⟩, ⟨37, false, (538411/1000000)⟩, ⟨69, false, (94807/200000)⟩, ⟨36, false, (210219/1000000)⟩, ⟨469, true, (287463/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 84, [27, 2, 34], ⟨379, false, (199851/1000000)⟩⟩, ⟨.polynomial 88, [3, 30, 35, 2, 0], ⟨67, true, (303071/1000000)⟩⟩]
def state26 : List Endpoint := [⟨67, true, (303071/1000000)⟩, ⟨379, false, (199851/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 0) (u := 2) (low := (303071/1000000)) (high := (67877/250000))
    hstate26 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmmpm
