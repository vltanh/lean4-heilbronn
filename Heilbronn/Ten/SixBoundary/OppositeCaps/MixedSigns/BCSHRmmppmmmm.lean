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

/-! The scalar contradiction of the BC/SH route Rmmppmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmmmm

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (6,9,2) true, Bracket.fact (5,6,2) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb20 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨6, .hull 6, .central true, .hull 2, false, false⟩, ⟨6, .hull 5, .central true, .hull 2, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht12 (by rfl)
  let tb22 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,9,2) true) :: tb20
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht20 (by rfl)
  exact ht22

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨125, true, (69416594339/200000000000)⟩, ⟨249, true, (3575745684747/11000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨29, true, (11947306371/125000000000)⟩, ⟨28, true, (46729988069/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,8,9) true (218787/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((218787/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (6233554662419/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((6233554662419/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (823092321429/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((823092321429/1000000000000))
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
    cap_seed hs (2,4,1) true (10734620733/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((10734620733/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,5,1) true (79482753023/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((79482753023/125000000000))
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
    cap_seed hs (0,4,1) true (186209/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((186209/250000))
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
    cap_seed hs (0,3,5) true (426847/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((426847/500000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (69416594339/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-69416594339/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (3575745684747/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-3575745684747/11000000000000))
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
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (3330748211/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-3330748211/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (11947306371/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-11947306371/125000000000))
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
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [[(1,[19]), (-1,[17]), (-1,[179]), (-1,[79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,4,7,9⟩
def clause : Clause := [[(-1,[45, 579]), (-1,[57, 459]), (1,[59, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,4,7,9⟩
def clause : Clause := [[(-1,[14, 179]), (1,[17, 149]), (-1,[19, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(1,[17, 789]), (-1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,7⟩
def clause : Clause := [[(-1,[249, 579]), (1,[259, 479]), (-1,[279, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,3,4,1,6⟩
def clause : Clause := [[(-1,[349, 169]), (1,[139, 469]), (-1,[369, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(-1,[134, 79]), (-1,[149, 37]), (1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (-1,[469, 28]), (1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (1,[56, 234]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 0 1 6 9
def clause : Clause := [[(-1,[16, 249]), (-1,[169, 24]), (1,[69, 124]), (-1,[19, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [[(-1,[14, 359]), (-1,[149, 35]), (-1,[19, 345]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 5 0 1 7 9
def clause : Clause := [[(-1,[17, 459]), (-1,[179, 45]), (-1,[79, 145]), (1,[19, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 5 1 0 4 7 9
def clause : Clause := [[(-1,[47, 159]), (1,[479, 15]), (-1,[79, 145]), (-1,[49, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 8 0 1 7 9
def clause : Clause := [[(-1,[17, 589]), (-1,[179, 58]), (-1,[79, 158]), (1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 7 2 4 5 8
def clause : Clause := [[(1,[245, 178]), (-1,[458, 127]), (-1,[258, 147]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 8 0 4 1 9
def clause : Clause := [[(1,[14, 689]), (-1,[149, 68]), (-1,[19, 468]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (-1,[124, 79]), (1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨2,0,3,1,9⟩
def clause : Clause := [[(-1,[23, 129]), (-1,[12, 239]), (1,[29, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (1,[123, 346]), (-1,[236, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,2,4,7,9⟩
def clause : Clause := [[(-1,[245, 579]), (-1,[257, 459]), (1,[259, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,2,1,9⟩
def clause : Clause := [[(-1,[27, 179]), (1,[17, 279]), (-1,[79, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨9,3,4,5,7⟩
def clause : Clause := [[(-1,[349, 579]), (1,[359, 479]), (-1,[379, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 6 2 3 4 8
def clause : Clause := [[(-1,[234, 68]), (-1,[348, 26]), (1,[248, 36]), (-1,[238, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (-1,[456, 28]), (1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [[(1,[36, 248]), (-1,[368, 24]), (-1,[68, 234]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(1,[134, 269]), (-1,[149, 236]), (-1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 8 0 2 3 7
def clause : Clause := [[(-1,[23, 678]), (-1,[237, 68]), (1,[37, 268]), (-1,[27, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.supportPent (8,4,5,9,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨9,2,3,5,7⟩
def clause : Clause := [[(-1,[239, 579]), (1,[259, 379]), (-1,[279, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 2 6 0 3 4 7
def clause : Clause := [[(1,[34, 267]), (-1,[347, 26]), (-1,[47, 236]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 1 6 2 3 4 5
def clause : Clause := [[(-1,[234, 156]), (-1,[345, 126]), (-1,[245, 136]), (1,[235, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 7 9 0 2 3 1
def clause : Clause := [[(-1,[23, 179]), (-1,[123, 79]), (1,[13, 279]), (-1,[12, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 7 9 0 4 5 1
def clause : Clause := [[(-1,[45, 179]), (-1,[145, 79]), (1,[15, 479]), (-1,[14, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(1,[15, 789]), (-1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(1,[17]), (1,[78]), (-1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨2,0,1,6,9⟩
def clause : Clause := [[(-1,[12, 269]), (-1,[26, 129]), (1,[29, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨3,2,1,6,9⟩
def clause : Clause := [[(1,[123, 369]), (-1,[236, 139]), (-1,[239, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (-1,[57, 359]), (1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨1,4,5,6,7⟩
def clause : Clause := [[(1,[145, 167]), (-1,[146, 157]), (-1,[147, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(-1,[27, 379]), (1,[37, 279]), (-1,[79, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨9,0,5,7,8⟩
def clause : Clause := [[(1,[59, 789]), (-1,[79, 589]), (-1,[89, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 0 6 2 3 5 8
def clause : Clause := [[(-1,[235, 68]), (-1,[358, 26]), (1,[258, 36]), (-1,[238, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 0 9 5 1 7 8
def clause : Clause := [[(-1,[157, 89]), (-1,[178, 59]), (1,[578, 19]), (-1,[158, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 2 6 0 5 7 8
def clause : Clause := [[(-1,[57, 268]), (-1,[578, 26]), (-1,[78, 256]), (1,[58, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 2 6 4 5 1 8
def clause : Clause := [[(-1,[145, 268]), (-1,[158, 246]), (1,[148, 256]), (-1,[458, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 3 6 0 4 7 8
def clause : Clause := [[(-1,[47, 368]), (-1,[478, 36]), (1,[78, 346]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 3 6 0 5 1 8
def clause : Clause := [[(-1,[15, 368]), (-1,[158, 36]), (1,[18, 356]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 1 7 2 3 4 5
def clause : Clause := [[(-1,[234, 157]), (-1,[345, 127]), (1,[245, 137]), (-1,[235, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 1 8 0 5 7 9
def clause : Clause := [[(1,[57, 189]), (-1,[579, 18]), (-1,[79, 158]), (-1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(-1,[124]), (1,[126]), (-1,[246]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C148

namespace C149
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (1,[17, 578]), (-1,[78, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(1,[57, 789]), (-1,[78, 579]), (-1,[79, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨9,2,5,7,8⟩
def clause : Clause := [[(1,[259, 789]), (-1,[279, 589]), (-1,[289, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 0 7 4 5 1 8
def clause : Clause := [[(-1,[145, 78]), (1,[158, 47]), (-1,[148, 57]), (-1,[458, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 2 4 0 5 1 8
def clause : Clause := [[(-1,[15, 248]), (-1,[158, 24]), (-1,[18, 245]), (1,[58, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 2 5 0 7 8 9
def clause : Clause := [[(-1,[78, 259]), (-1,[789, 25]), (1,[89, 257]), (-1,[79, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 2 6 4 5 8 9
def clause : Clause := [[(-1,[458, 269]), (-1,[589, 246]), (1,[489, 256]), (-1,[459, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.affine (2,3,4,5)
def clause : Clause := [[(-1,[234]), (-1,[245]), (1,[235]), (1,[345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.affine (2,3,4,9)
def clause : Clause := [[(-1,[234]), (-1,[249]), (1,[239]), (1,[349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨0,2,5,6,7⟩
def clause : Clause := [[(1,[25, 67]), (-1,[26, 57]), (-1,[27, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(1,[57, 89]), (-1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(1,[24, 256]), (-1,[25, 246]), (-1,[26, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨2,0,5,1,6⟩
def clause : Clause := [[(1,[25, 126]), (-1,[12, 256]), (-1,[26, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨2,3,5,6,7⟩
def clause : Clause := [[(1,[235, 267]), (-1,[236, 257]), (-1,[237, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.plucker ⟨3,5,6,7,8⟩
def clause : Clause := [[(1,[356, 378]), (-1,[357, 368]), (-1,[358, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(-1,[26, 456]), (1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(-1,[236, 456]), (-1,[246, 356]), (1,[256, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (-1,[256, 136]), (1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(1,[356, 168]), (-1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(-1,[27, 789]), (1,[78, 279]), (-1,[79, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.plucker ⟨8,0,4,5,7⟩
def clause : Clause := [[(-1,[48, 578]), (1,[58, 478]), (-1,[78, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.plucker ⟨8,0,4,1,6⟩
def clause : Clause := [[(-1,[48, 168]), (1,[18, 468]), (-1,[68, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.six 0 1 2 3 5 6
def clause : Clause := [[(1,[235, 16]), (-1,[356, 12]), (-1,[256, 13]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.six 0 6 4 5 1 8
def clause : Clause := [[(-1,[145, 68]), (-1,[158, 46]), (1,[148, 56]), (-1,[458, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.six 0 9 3 5 1 7
def clause : Clause := [[(-1,[135, 79]), (-1,[157, 39]), (-1,[137, 59]), (1,[357, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.six 0 9 4 5 1 7
def clause : Clause := [[(-1,[145, 79]), (-1,[157, 49]), (-1,[147, 59]), (1,[457, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.six 2 4 0 5 7 8
def clause : Clause := [[(-1,[57, 248]), (-1,[578, 24]), (-1,[78, 245]), (1,[58, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [[(1,[67, 248]), (-1,[678, 24]), (-1,[78, 246]), (-1,[68, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.six 2 5 0 1 8 9
def clause : Clause := [[(-1,[18, 259]), (-1,[189, 25]), (1,[89, 125]), (-1,[19, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.six 2 5 3 4 7 8
def clause : Clause := [[(1,[347, 258]), (-1,[478, 235]), (-1,[378, 245]), (-1,[348, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C203

namespace C204
def rel : Relation := Relation.six 2 5 3 4 8 9
def clause : Clause := [[(-1,[348, 259]), (-1,[489, 235]), (-1,[389, 245]), (1,[349, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C204

namespace C205
def rel : Relation := Relation.six 2 6 0 5 1 8
def clause : Clause := [[(-1,[15, 268]), (-1,[158, 26]), (-1,[18, 256]), (1,[58, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C205

namespace C206
def rel : Relation := Relation.six 2 6 3 4 5 7
def clause : Clause := [[(-1,[345, 267]), (-1,[457, 236]), (-1,[357, 246]), (1,[347, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C206

namespace C207
def rel : Relation := Relation.six 2 6 4 5 7 8
def clause : Clause := [[(-1,[457, 268]), (-1,[578, 246]), (1,[478, 256]), (-1,[458, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C207

namespace C208
def rel : Relation := Relation.six 2 6 4 1 8 9
def clause : Clause := [[(1,[148, 269]), (-1,[189, 246]), (-1,[489, 126]), (-1,[149, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C208

namespace C209
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C209

namespace C210
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(1,[134, 278]), (-1,[148, 237]), (-1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C210

namespace C211
def rel : Relation := Relation.six 2 7 4 5 1 8
def clause : Clause := [[(-1,[145, 278]), (1,[158, 247]), (-1,[148, 257]), (-1,[458, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C211

namespace C212
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C212

namespace C213
def rel : Relation := Relation.six 2 9 3 4 1 8
def clause : Clause := [[(1,[134, 289]), (-1,[148, 239]), (-1,[138, 249]), (-1,[348, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C213

namespace C214
def rel : Relation := Relation.six 2 9 3 1 6 8
def clause : Clause := [[(-1,[136, 289]), (1,[168, 239]), (-1,[368, 129]), (-1,[138, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C214

namespace C215
def rel : Relation := Relation.six 2 9 4 1 6 8
def clause : Clause := [[(1,[146, 289]), (-1,[168, 249]), (-1,[468, 129]), (-1,[148, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C215

namespace C216
def rel : Relation := Relation.six 3 4 0 5 1 8
def clause : Clause := [[(-1,[15, 348]), (-1,[158, 34]), (-1,[18, 345]), (1,[58, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C216

namespace C217
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C217

namespace C218
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(-1,[47, 138]), (-1,[478, 13]), (1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C218

namespace C219
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C219

namespace C220
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C220

namespace C221
def rel : Relation := Relation.six 3 6 0 4 5 1
def clause : Clause := [[(-1,[45, 136]), (-1,[145, 36]), (-1,[15, 346]), (1,[14, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C221

namespace C222
def rel : Relation := Relation.six 3 6 0 4 1 8
def clause : Clause := [[(-1,[14, 368]), (-1,[148, 36]), (1,[18, 346]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C222

namespace C223
def rel : Relation := Relation.six 3 6 2 4 5 1
def clause : Clause := [[(-1,[245, 136]), (-1,[145, 236]), (-1,[125, 346]), (1,[124, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C223

namespace C224
def rel : Relation := Relation.six 3 6 2 5 1 8
def clause : Clause := [[(-1,[125, 368]), (-1,[158, 236]), (1,[128, 356]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C224

namespace C225
def rel : Relation := Relation.six 4 5 0 1 6 8
def clause : Clause := [[(-1,[16, 458]), (-1,[168, 45]), (-1,[68, 145]), (1,[18, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C225

namespace C226
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C226

namespace C227
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(-1,[356, 148]), (1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C227

namespace C228
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (1,[689, 134]), (-1,[389, 146]), (-1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C228

namespace C229
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C229

namespace C230
def rel : Relation := Relation.six 4 6 0 1 8 9
def clause : Clause := [[(-1,[18, 469]), (-1,[189, 46]), (1,[89, 146]), (-1,[19, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C230

namespace C231
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C231

namespace C232
def rel : Relation := Relation.six 4 6 2 5 1 8
def clause : Clause := [[(-1,[125, 468]), (-1,[158, 246]), (-1,[128, 456]), (1,[258, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C232

namespace C233
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C233

namespace C234
def rel : Relation := Relation.six 4 8 2 3 5 6
def clause : Clause := [[(1,[235, 468]), (-1,[356, 248]), (-1,[256, 348]), (-1,[236, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C234

namespace C235
def rel : Relation := Relation.six 4 9 5 1 6 8
def clause : Clause := [[(-1,[156, 489]), (-1,[168, 459]), (-1,[568, 149]), (1,[158, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C235

namespace C236
def rel : Relation := Relation.six 5 1 0 7 8 9
def clause : Clause := [[(-1,[78, 159]), (1,[789, 15]), (-1,[89, 157]), (-1,[79, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C236

namespace C237
def rel : Relation := Relation.six 5 1 4 6 8 9
def clause : Clause := [[(-1,[468, 159]), (-1,[689, 145]), (-1,[489, 156]), (1,[469, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C237

namespace C238
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C238

namespace C239
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C239

namespace C240
def rel : Relation := Relation.six 5 7 0 3 4 6
def clause : Clause := [[(1,[34, 567]), (-1,[346, 57]), (-1,[46, 357]), (-1,[36, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C240

namespace C241
def rel : Relation := Relation.six 5 7 4 1 6 8
def clause : Clause := [[(1,[146, 578]), (-1,[168, 457]), (-1,[468, 157]), (-1,[148, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C241

namespace C242
def rel : Relation := Relation.six 5 8 0 3 4 7
def clause : Clause := [[(-1,[34, 578]), (1,[347, 58]), (-1,[47, 358]), (-1,[37, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C242

namespace C243
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C243

namespace C244
def rel : Relation := Relation.six 5 8 2 4 1 6
def clause : Clause := [[(-1,[124, 568]), (1,[146, 258]), (-1,[126, 458]), (-1,[246, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C244

namespace C245
def rel : Relation := Relation.six 1 6 2 4 5 8
def clause : Clause := [[(-1,[245, 168]), (-1,[458, 126]), (1,[258, 146]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C245

namespace C246
def rel : Relation := Relation.six 1 7 0 2 5 8
def clause : Clause := [[(-1,[25, 178]), (-1,[258, 17]), (1,[58, 127]), (-1,[28, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C246

namespace C247
def rel : Relation := Relation.six 1 7 2 3 4 6
def clause : Clause := [[(1,[234, 167]), (-1,[346, 127]), (-1,[246, 137]), (-1,[236, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C247

namespace C248
def rel : Relation := Relation.six 1 7 3 4 5 6
def clause : Clause := [[(-1,[345, 167]), (1,[456, 137]), (-1,[356, 147]), (-1,[346, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C248

namespace C249
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C249

namespace C250
def rel : Relation := Relation.six 1 7 4 5 6 8
def clause : Clause := [[(1,[456, 178]), (-1,[568, 147]), (-1,[468, 157]), (-1,[458, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C250

namespace C251
def rel : Relation := Relation.six 6 8 0 4 5 1
def clause : Clause := [[(-1,[45, 168]), (-1,[145, 68]), (-1,[15, 468]), (1,[14, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C251

namespace C252
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C252

namespace C253
def rel : Relation := Relation.six 7 8 0 2 4 1
def clause : Clause := [[(-1,[24, 178]), (1,[124, 78]), (-1,[14, 278]), (-1,[12, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C253

namespace C254
def rel : Relation := Relation.six 7 8 0 2 4 6
def clause : Clause := [[(-1,[24, 678]), (-1,[246, 78]), (1,[46, 278]), (-1,[26, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C254

namespace C255
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C255

namespace C256
def rel : Relation := Relation.six 7 8 0 3 1 6
def clause : Clause := [[(1,[13, 678]), (-1,[136, 78]), (-1,[16, 378]), (-1,[36, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C256

namespace C257
def rel : Relation := Relation.six 7 8 0 4 1 6
def clause : Clause := [[(-1,[14, 678]), (1,[146, 78]), (-1,[16, 478]), (-1,[46, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C257

namespace C258
def rel : Relation := Relation.six 7 8 3 4 1 6
def clause : Clause := [[(1,[134, 678]), (-1,[146, 378]), (-1,[136, 478]), (-1,[346, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C258

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause, C205.clause, C206.clause, C207.clause, C208.clause, C209.clause, C210.clause, C211.clause, C212.clause, C213.clause, C214.clause, C215.clause, C216.clause, C217.clause, C218.clause, C219.clause, C220.clause, C221.clause, C222.clause, C223.clause, C224.clause, C225.clause, C226.clause, C227.clause, C228.clause, C229.clause, C230.clause, C231.clause, C232.clause, C233.clause, C234.clause, C235.clause, C236.clause, C237.clause, C238.clause, C239.clause, C240.clause, C241.clause, C242.clause, C243.clause, C244.clause, C245.clause, C246.clause, C247.clause, C248.clause, C249.clause, C250.clause, C251.clause, C252.clause, C253.clause, C254.clause, C255.clause, C256.clause, C257.clause, C258.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel false (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel false (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel false (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel true (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel false (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel false (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel true (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel true (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel true (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel true (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel false (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel false (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel true (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel false (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel false (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel false (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel false (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel false (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel false (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel true (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel false (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel true (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel false (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel false (by decide) (by decide +kernel)),
    (by rw [← C204.index_eq]; exact equation_clause hs C204.rel true (by decide) (by decide +kernel)),
    (by rw [← C205.index_eq]; exact equation_clause hs C205.rel true (by decide) (by decide +kernel)),
    (by rw [← C206.index_eq]; exact equation_clause hs C206.rel false (by decide) (by decide +kernel)),
    (by rw [← C207.index_eq]; exact equation_clause hs C207.rel true (by decide) (by decide +kernel)),
    (by rw [← C208.index_eq]; exact equation_clause hs C208.rel true (by decide) (by decide +kernel)),
    (by rw [← C209.index_eq]; exact equation_clause hs C209.rel false (by decide) (by decide +kernel)),
    (by rw [← C210.index_eq]; exact equation_clause hs C210.rel false (by decide) (by decide +kernel)),
    (by rw [← C211.index_eq]; exact equation_clause hs C211.rel true (by decide) (by decide +kernel)),
    (by rw [← C212.index_eq]; exact equation_clause hs C212.rel false (by decide) (by decide +kernel)),
    (by rw [← C213.index_eq]; exact equation_clause hs C213.rel false (by decide) (by decide +kernel)),
    (by rw [← C214.index_eq]; exact equation_clause hs C214.rel true (by decide) (by decide +kernel)),
    (by rw [← C215.index_eq]; exact equation_clause hs C215.rel false (by decide) (by decide +kernel)),
    (by rw [← C216.index_eq]; exact equation_clause hs C216.rel true (by decide) (by decide +kernel)),
    (by rw [← C217.index_eq]; exact equation_clause hs C217.rel true (by decide) (by decide +kernel)),
    (by rw [← C218.index_eq]; exact equation_clause hs C218.rel true (by decide) (by decide +kernel)),
    (by rw [← C219.index_eq]; exact equation_clause hs C219.rel false (by decide) (by decide +kernel)),
    (by rw [← C220.index_eq]; exact equation_clause hs C220.rel true (by decide) (by decide +kernel)),
    (by rw [← C221.index_eq]; exact equation_clause hs C221.rel true (by decide) (by decide +kernel)),
    (by rw [← C222.index_eq]; exact equation_clause hs C222.rel true (by decide) (by decide +kernel)),
    (by rw [← C223.index_eq]; exact equation_clause hs C223.rel true (by decide) (by decide +kernel)),
    (by rw [← C224.index_eq]; exact equation_clause hs C224.rel true (by decide) (by decide +kernel)),
    (by rw [← C225.index_eq]; exact equation_clause hs C225.rel true (by decide) (by decide +kernel)),
    (by rw [← C226.index_eq]; exact equation_clause hs C226.rel false (by decide) (by decide +kernel)),
    (by rw [← C227.index_eq]; exact equation_clause hs C227.rel false (by decide) (by decide +kernel)),
    (by rw [← C228.index_eq]; exact equation_clause hs C228.rel false (by decide) (by decide +kernel)),
    (by rw [← C229.index_eq]; exact equation_clause hs C229.rel false (by decide) (by decide +kernel)),
    (by rw [← C230.index_eq]; exact equation_clause hs C230.rel false (by decide) (by decide +kernel)),
    (by rw [← C231.index_eq]; exact equation_clause hs C231.rel false (by decide) (by decide +kernel)),
    (by rw [← C232.index_eq]; exact equation_clause hs C232.rel false (by decide) (by decide +kernel)),
    (by rw [← C233.index_eq]; exact equation_clause hs C233.rel false (by decide) (by decide +kernel)),
    (by rw [← C234.index_eq]; exact equation_clause hs C234.rel false (by decide) (by decide +kernel)),
    (by rw [← C235.index_eq]; exact equation_clause hs C235.rel false (by decide) (by decide +kernel)),
    (by rw [← C236.index_eq]; exact equation_clause hs C236.rel false (by decide) (by decide +kernel)),
    (by rw [← C237.index_eq]; exact equation_clause hs C237.rel true (by decide) (by decide +kernel)),
    (by rw [← C238.index_eq]; exact equation_clause hs C238.rel true (by decide) (by decide +kernel)),
    (by rw [← C239.index_eq]; exact equation_clause hs C239.rel true (by decide) (by decide +kernel)),
    (by rw [← C240.index_eq]; exact equation_clause hs C240.rel true (by decide) (by decide +kernel)),
    (by rw [← C241.index_eq]; exact equation_clause hs C241.rel true (by decide) (by decide +kernel)),
    (by rw [← C242.index_eq]; exact equation_clause hs C242.rel true (by decide) (by decide +kernel)),
    (by rw [← C243.index_eq]; exact equation_clause hs C243.rel true (by decide) (by decide +kernel)),
    (by rw [← C244.index_eq]; exact equation_clause hs C244.rel true (by decide) (by decide +kernel)),
    (by rw [← C245.index_eq]; exact equation_clause hs C245.rel false (by decide) (by decide +kernel)),
    (by rw [← C246.index_eq]; exact equation_clause hs C246.rel true (by decide) (by decide +kernel)),
    (by rw [← C247.index_eq]; exact equation_clause hs C247.rel false (by decide) (by decide +kernel)),
    (by rw [← C248.index_eq]; exact equation_clause hs C248.rel true (by decide) (by decide +kernel)),
    (by rw [← C249.index_eq]; exact equation_clause hs C249.rel false (by decide) (by decide +kernel)),
    (by rw [← C250.index_eq]; exact equation_clause hs C250.rel false (by decide) (by decide +kernel)),
    (by rw [← C251.index_eq]; exact equation_clause hs C251.rel false (by decide) (by decide +kernel)),
    (by rw [← C252.index_eq]; exact equation_clause hs C252.rel true (by decide) (by decide +kernel)),
    (by rw [← C253.index_eq]; exact equation_clause hs C253.rel true (by decide) (by decide +kernel)),
    (by rw [← C254.index_eq]; exact equation_clause hs C254.rel true (by decide) (by decide +kernel)),
    (by rw [← C255.index_eq]; exact equation_clause hs C255.rel true (by decide) (by decide +kernel)),
    (by rw [← C256.index_eq]; exact equation_clause hs C256.rel false (by decide) (by decide +kernel)),
    (by rw [← C257.index_eq]; exact equation_clause hs C257.rel true (by decide) (by decide +kernel)),
    (by rw [← C258.index_eq]; exact equation_clause hs C258.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 64, 28], ⟨17, false, (48543/200000)⟩⟩, ⟨.polynomial 1, [16, 63, 59], ⟨346, false, (92567/250000)⟩⟩, ⟨.polynomial 2, [5, 40, 37], ⟨457, false, (371449/1000000)⟩⟩, ⟨.polynomial 3, [5, 41, 31], ⟨479, false, (169101/500000)⟩⟩, ⟨.polynomial 4, [82, 49, 80, 51, 29], ⟨356, true, (77943/500000)⟩⟩, ⟨.polynomial 5, [55, 49, 54, 50, 3], ⟨138, true, (67257/500000)⟩⟩, ⟨.polynomial 6, [65, 46, 63, 47, 17], ⟨148, true, (35613/200000)⟩⟩, ⟨.polynomial 7, [80, 39, 77, 46, 4], ⟨59, true, (93843/1000000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (93843/1000000)⟩, ⟨148, true, (35613/200000)⟩, ⟨138, true, (67257/500000)⟩, ⟨356, true, (77943/500000)⟩, ⟨479, false, (169101/500000)⟩, ⟨457, false, (371449/1000000)⟩, ⟨346, false, (92567/250000)⟩, ⟨17, false, (48543/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 41, 55, 47, 11], ⟨359, true, (22663/200000)⟩⟩, ⟨.polynomial 9, [86, 46, 76, 59, 13], ⟨14, true, (291757/1000000)⟩⟩, ⟨.polynomial 10, [0, 38, 77, 48, 12], ⟨17, true, (101259/1000000)⟩⟩, ⟨.polynomial 11, [70, 46, 66, 49, 14], ⟨127, true, (8667/62500)⟩⟩, ⟨.polynomial 12, [62, 47, 59, 50, 15], ⟨137, true, (81369/500000)⟩⟩, ⟨.polynomial 13, [63, 43, 58, 50, 17], ⟨146, true, (216549/1000000)⟩⟩, ⟨.polynomial 14, [79, 42, 78, 43, 13], ⟨789, true, (142537/1000000)⟩⟩, ⟨.polynomial 15, [71, 47, 67, 54, 11], ⟨259, true, (114961/1000000)⟩⟩]
def state1 : List Endpoint := [⟨259, true, (114961/1000000)⟩, ⟨789, true, (142537/1000000)⟩, ⟨146, true, (216549/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨127, true, (8667/62500)⟩, ⟨17, true, (101259/1000000)⟩, ⟨14, true, (291757/1000000)⟩, ⟨359, true, (22663/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [64, 46, 59, 53, 20], ⟨469, true, (32673/250000)⟩⟩, ⟨.polynomial 17, [67, 81, 54, 92, 65, 6, 21], ⟨47, true, (103123/500000)⟩⟩, ⟨.polynomial 18, [77, 84, 4, 98, 76, 86, 39], ⟨126, true, (14349/100000)⟩⟩, ⟨.polynomial 19, [77, 82, 2, 99, 75, 85, 40], ⟨269, true, (53797/500000)⟩⟩, ⟨.polynomial 20, [70, 86, 6, 94, 65, 92, 38], ⟨346, true, (11713/100000)⟩⟩, ⟨.polynomial 21, [99, 79, 16, 105, 97, 81, 36], ⟨56, true, (86741/500000)⟩⟩, ⟨.polynomial 22, [99, 80, 67, 106, 98, 81, 37], ⟨16, true, (155121/1000000)⟩⟩, ⟨.polynomial 23, [0, 79, 53, 107, 90, 81, 33], ⟨69, true, (71221/500000)⟩⟩]
def state2 : List Endpoint := [⟨69, true, (71221/500000)⟩, ⟨16, true, (155121/1000000)⟩, ⟨56, true, (86741/500000)⟩, ⟨346, true, (11713/100000)⟩, ⟨269, true, (53797/500000)⟩, ⟨126, true, (14349/100000)⟩, ⟨47, true, (103123/500000)⟩, ⟨469, true, (32673/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [69, 81, 68, 83, 18, 82, 39], ⟨168, true, (150073/1000000)⟩⟩, ⟨.polynomial 25, [76, 106, 98, 87, 103, 83, 52], ⟨256, true, (3889/31250)⟩⟩, ⟨.polynomial 26, [16, 17, 63, 104, 93, 77, 31], ⟨49, true, (260707/1000000)⟩⟩, ⟨.polynomial 27, [111, 72, 85, 104, 108, 77, 40], ⟨46, true, (64813/500000)⟩⟩, ⟨.polynomial 28, [0, 22, 94, 78, 100, 73, 53], ⟨468, true, (66477/500000)⟩⟩, ⟨.polynomial 29, [7, 23, 95, 76, 98, 74, 54], ⟨568, true, (19431/125000)⟩⟩, ⟨.polynomial 30, [62, 107, 94, 77, 22, 17, 34], ⟨57, true, (32891/250000)⟩⟩, ⟨.polynomial 31, [68, 107, 98, 10, 4, 76, 53], ⟨369, true, (55631/500000)⟩⟩]
def state3 : List Endpoint := [⟨369, true, (55631/500000)⟩, ⟨57, true, (32891/250000)⟩, ⟨568, true, (19431/125000)⟩, ⟨468, true, (66477/500000)⟩, ⟨46, true, (64813/500000)⟩, ⟨49, true, (260707/1000000)⟩, ⟨256, true, (3889/31250)⟩, ⟨168, true, (150073/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [21, 71, 60, 105, 96, 73, 49], ⟨457, true, (71811/500000)⟩⟩, ⟨.polynomial 33, [65, 92, 85, 74, 17, 71, 35], ⟨257, true, (19473/125000)⟩⟩, ⟨.polynomial 34, [112, 71, 105, 82, 111, 73, 39], ⟨49, true, (139899/500000)⟩⟩, ⟨.polynomial 35, [17, 68, 99, 76, 0, 70, 55], ⟨479, true, (111893/1000000)⟩⟩, ⟨.polynomial 36, [25, 67, 64, 105, 100, 70, 53], ⟨578, true, (143011/1000000)⟩⟩, ⟨.polynomial 37, [77, 25, 91, 75, 94, 72, 48], ⟨178, true, (93899/1000000)⟩⟩, ⟨.polynomial 38, [75, 104, 105, 9, 3, 13, 60], ⟨689, true, (35253/250000)⟩⟩, ⟨.polynomial 39, [123, 67, 98, 103, 121, 3, 61], ⟨279, true, (11873/125000)⟩⟩]
def state4 : List Endpoint := [⟨279, true, (11873/125000)⟩, ⟨689, true, (35253/250000)⟩, ⟨178, true, (93899/1000000)⟩, ⟨578, true, (143011/1000000)⟩, ⟨479, true, (111893/1000000)⟩, ⟨49, true, (139899/500000)⟩, ⟨257, true, (19473/125000)⟩, ⟨457, true, (71811/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [118, 68, 87, 104, 117, 72, 60], ⟨379, true, (49173/250000)⟩⟩, ⟨.polynomial 41, [92, 69, 82, 0, 91, 73, 46], ⟨479, true, (128431/1000000)⟩⟩, ⟨.polynomial 42, [118, 14, 21], ⟨34, true, (84939/250000)⟩⟩, ⟨.polynomial 43, [119, 20, 88], ⟨13, true, (341121/1000000)⟩⟩, ⟨.polynomial 44, [120, 20, 12], ⟨39, true, (21669/62500)⟩⟩, ⟨.polynomial 45, [17, 111, 16], ⟨48, true, (17779/50000)⟩⟩, ⟨.polynomial 46, [24, 112, 16], ⟨58, true, (42193/100000)⟩⟩, ⟨.polynomial 47, [36, 111, 75], ⟨19, true, (287259/1000000)⟩⟩]
def state5 : List Endpoint := [⟨19, true, (287259/1000000)⟩, ⟨58, true, (42193/100000)⟩, ⟨48, true, (17779/50000)⟩, ⟨39, true, (21669/62500)⟩, ⟨13, true, (341121/1000000)⟩, ⟨34, true, (84939/250000)⟩, ⟨479, true, (128431/1000000)⟩, ⟨379, true, (49173/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨19, true, (287259/1000000)⟩, ⟨58, true, (42193/100000)⟩, ⟨48, true, (17779/50000)⟩, ⟨39, true, (21669/62500)⟩, ⟨13, true, (341121/1000000)⟩, ⟨34, true, (84939/250000)⟩, ⟨479, true, (128431/1000000)⟩, ⟨379, true, (49173/250000)⟩, ⟨279, true, (11873/125000)⟩, ⟨689, true, (35253/250000)⟩, ⟨178, true, (93899/1000000)⟩, ⟨578, true, (143011/1000000)⟩, ⟨49, true, (139899/500000)⟩, ⟨257, true, (19473/125000)⟩, ⟨457, true, (71811/500000)⟩, ⟨369, true, (55631/500000)⟩, ⟨57, true, (32891/250000)⟩, ⟨568, true, (19431/125000)⟩, ⟨46, true, (64813/500000)⟩, ⟨256, true, (3889/31250)⟩, ⟨168, true, (150073/1000000)⟩, ⟨16, true, (155121/1000000)⟩, ⟨346, true, (11713/100000)⟩, ⟨269, true, (53797/500000)⟩, ⟨126, true, (14349/100000)⟩, ⟨259, true, (114961/1000000)⟩, ⟨789, true, (142537/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨127, true, (8667/62500)⟩, ⟨17, true, (101259/1000000)⟩, ⟨14, true, (291757/1000000)⟩, ⟨359, true, (22663/200000)⟩, ⟨148, true, (35613/200000)⟩, ⟨356, true, (77943/500000)⟩, ⟨457, false, (371449/1000000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (3575745684747/11000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨29, true, (11947306371/125000000000)⟩, ⟨28, true, (46729988069/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 27, 28, 29, 32, 33, 35, 36, 37, 38, 39, 41, 43, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 83, 84, 86, 87, 88, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 104, 106, 107, 108, 109, 110, 112, 114, 121, 122, 124, 126, 127, 128, 129, 130, 131, 132, 133] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [88, 84, 22], ⟨234, true, (30313/100000)⟩⟩, ⟨.polynomial 49, [89, 20, 34], ⟨235, true, (186667/500000)⟩⟩, ⟨.polynomial 50, [90, 26, 77], ⟨123, true, (32949/100000)⟩⟩, ⟨.polynomial 51, [91, 26, 18], ⟨239, true, (19491/62500)⟩⟩, ⟨.polynomial 52, [17, 32, 72], ⟨125, true, (6054/15625)⟩⟩, ⟨.polynomial 53, [24, 87, 22], ⟨258, true, (11653/31250)⟩⟩, ⟨.polynomial 54, [34, 14, 70], ⟨129, true, (5104/15625)⟩⟩, ⟨.polynomial 55, [89, 30, 16], ⟨289, true, (170803/500000)⟩⟩]
def state6 : List Endpoint := [⟨289, true, (170803/500000)⟩, ⟨129, true, (5104/15625)⟩, ⟨258, true, (11653/31250)⟩, ⟨125, true, (6054/15625)⟩, ⟨239, true, (19491/62500)⟩, ⟨123, true, (32949/100000)⟩, ⟨235, true, (186667/500000)⟩, ⟨234, true, (30313/100000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [35, 15, 72], ⟨139, true, (45243/100000)⟩⟩, ⟨.polynomial 57, [23, 79, 77], ⟨145, true, (164811/500000)⟩⟩, ⟨.polynomial 58, [80, 16, 74], ⟨149, true, (314431/1000000)⟩⟩, ⟨.polynomial 59, [79, 22, 21], ⟨158, true, (32991/100000)⟩⟩, ⟨.polynomial 60, [22, 76, 38], ⟨189, true, (82359/250000)⟩⟩, ⟨.polynomial 61, [3], ⟨134, false, (335189/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [75, 89, 35, 107, 16, 93, 46], ⟨468, true, (28769/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [72, 0, 105, 33, 116, 14, 102], ⟨236, true, (123743/1000000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (123743/1000000)⟩, ⟨468, true, (28769/200000)⟩, ⟨134, false, (335189/500000)⟩, ⟨189, true, (82359/250000)⟩, ⟨158, true, (32991/100000)⟩, ⟨149, true, (314431/1000000)⟩, ⟨145, true, (164811/500000)⟩, ⟨139, true, (45243/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 0,3, true⟩, [69, 80, 105, 45, 77, 76], ⟨37, false, (120233/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,8, true⟩, [70, 81, 106, 46, 71, 69], ⟨78, false, (1311/2000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [71, 82, 107, 47, 117, 13, 43], ⟨257, true, (18751/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [72, 83, 108, 48, 113, 96, 50], ⟨357, true, (295361/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [73, 84, 109, 49, 24, 60], ⟨137, false, (316641/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [74, 85, 110, 50, 112, 11, 92], ⟨457, true, (185289/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [75, 86, 111, 51, 24, 54, 91], ⟨478, true, (168413/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [76, 87, 112, 52, 35, 12], ⟨479, true, (16113/125000)⟩⟩]
def state8 : List Endpoint := [⟨479, true, (16113/125000)⟩, ⟨478, true, (168413/1000000)⟩, ⟨457, true, (185289/1000000)⟩, ⟨137, false, (316641/1000000)⟩, ⟨357, true, (295361/1000000)⟩, ⟨257, true, (18751/100000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [77, 88, 113, 53, 25, 12, 89], ⟨578, true, (107873/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [76, 47, 109, 9, 124, 119, 116], ⟨56, true, (64941/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [77, 48, 110, 10, 124, 30, 56], ⟨16, true, (22337/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [78, 49, 111, 11, 122, 30, 39], ⟨69, true, (178543/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [79, 50, 112, 12, 25, 113], ⟨126, true, (81391/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,9, true⟩, [80, 51, 113, 13, 25, 112], ⟨269, true, (124449/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [81, 52, 114, 14, 81], ⟨346, false, (13581/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [82, 53, 115, 15, 81, 112], ⟨356, false, (51539/125000)⟩⟩]
def state9 : List Endpoint := [⟨356, false, (51539/125000)⟩, ⟨346, false, (13581/40000)⟩, ⟨269, true, (124449/1000000)⟩, ⟨126, true, (81391/500000)⟩, ⟨69, true, (178543/1000000)⟩, ⟨16, true, (22337/125000)⟩, ⟨56, true, (64941/250000)⟩, ⟨578, true, (107873/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [83, 54, 116, 16, 13, 12, 10], ⟨567, true, (204159/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [84, 55, 117, 17, 61, 60, 103], ⟨167, true, (28569/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [85, 56, 118, 18, 27, 25, 23], ⟨169, true, (85019/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [84, 110, 6, 19, 34, 115], ⟨346, true, (65231/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [85, 111, 7, 20, 34, 113], ⟨356, true, (39579/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,9, false⟩, [86, 112, 8, 21, 33, 28], ⟨369, true, (133661/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [87, 113, 9, 22, 124, 119, 28], ⟨456, true, (194027/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [88, 114, 10, 23, 33, 115, 27], ⟨568, true, (45011/250000)⟩⟩]
def state10 : List Endpoint := [⟨568, true, (45011/250000)⟩, ⟨456, true, (194027/1000000)⟩, ⟨369, true, (133661/1000000)⟩, ⟨356, true, (39579/250000)⟩, ⟨346, true, (65231/500000)⟩, ⟨169, true, (85019/250000)⟩, ⟨167, true, (28569/250000)⟩, ⟨567, true, (204159/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨568, true, (45011/250000)⟩, ⟨456, true, (194027/1000000)⟩, ⟨369, true, (133661/1000000)⟩, ⟨356, true, (39579/250000)⟩, ⟨346, true, (65231/500000)⟩, ⟨169, true, (85019/250000)⟩, ⟨167, true, (28569/250000)⟩, ⟨567, true, (204159/1000000)⟩, ⟨356, false, (51539/125000)⟩, ⟨346, false, (13581/40000)⟩, ⟨269, true, (124449/1000000)⟩, ⟨126, true, (81391/500000)⟩, ⟨69, true, (178543/1000000)⟩, ⟨16, true, (22337/125000)⟩, ⟨56, true, (64941/250000)⟩, ⟨578, true, (107873/500000)⟩, ⟨479, true, (16113/125000)⟩, ⟨478, true, (168413/1000000)⟩, ⟨457, true, (185289/1000000)⟩, ⟨137, false, (316641/1000000)⟩, ⟨357, true, (295361/1000000)⟩, ⟨257, true, (18751/100000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨236, true, (123743/1000000)⟩, ⟨468, true, (28769/200000)⟩, ⟨134, false, (335189/500000)⟩, ⟨189, true, (82359/250000)⟩, ⟨139, true, (45243/100000)⟩, ⟨289, true, (170803/500000)⟩, ⟨125, true, (6054/15625)⟩, ⟨19, true, (287259/1000000)⟩, ⟨13, true, (341121/1000000)⟩, ⟨34, true, (84939/250000)⟩, ⟨379, true, (49173/250000)⟩, ⟨279, true, (11873/125000)⟩, ⟨178, true, (93899/1000000)⟩, ⟨57, true, (32891/250000)⟩, ⟨46, true, (64813/500000)⟩, ⟨256, true, (3889/31250)⟩, ⟨168, true, (150073/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨127, true, (8667/62500)⟩, ⟨359, true, (22663/200000)⟩, ⟨457, false, (371449/1000000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (46729988069/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 35, 40, 44, 45, 47, 48, 50, 56, 58, 59, 60, 67, 68, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 118, 119, 120, 121, 122, 124, 125, 127, 129, 130, 132, 133, 134, 136, 137, 138, 139, 140, 141] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [59, 84, 11, 24, 29, 82, 27], ⟨689, true, (1403/8000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,3, true⟩, [54, 74, 36, 43, 60, 59], ⟨237, false, (593643/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [52, 75, 36, 43, 34, 33], ⟨17, true, (113727/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [52, 80, 82, 21, 105, 104, 103], ⟨27, true, (118961/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 81, 83, 22, 37, 101, 36], ⟨37, true, (74487/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 82, 84, 23, 43, 19, 18], ⟨67, true, (167647/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [55, 83, 85, 24, 97, 36], ⟨127, true, (2272/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [56, 84, 86, 25, 97, 46, 18], ⟨267, true, (121441/1000000)⟩⟩]
def state11 : List Endpoint := [⟨267, true, (121441/1000000)⟩, ⟨127, true, (2272/15625)⟩, ⟨67, true, (167647/1000000)⟩, ⟨37, true, (74487/200000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨17, true, (113727/1000000)⟩, ⟨237, false, (593643/1000000)⟩, ⟨689, true, (1403/8000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [57, 85, 87, 26, 96, 59], ⟨357, false, (13611/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [58, 86, 88, 27, 13, 12, 93], ⟨367, true, (55073/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [59, 87, 89, 28, 95, 53, 60], ⟨379, false, (402461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [60, 88, 90, 29, 91, 59], ⟨479, false, (16689/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [61, 89, 91, 30, 37, 12, 52], ⟨678, true, (75977/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 8,9, true⟩, [61, 86, 29, 92, 91, 59], ⟨789, false, (6698/15625)⟩⟩, ⟨.polynomial 62, [110, 52, 18], ⟨34, true, (5517/15625)⟩⟩, ⟨.polynomial 63, [111, 28, 99], ⟨13, true, (45587/125000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (45587/125000)⟩, ⟨34, true, (5517/15625)⟩, ⟨789, false, (6698/15625)⟩, ⟨678, true, (75977/500000)⟩, ⟨479, false, (16689/50000)⟩, ⟨379, false, (402461/1000000)⟩, ⟨367, true, (55073/500000)⟩, ⟨357, false, (13611/25000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [54, 110, 41], ⟨48, true, (366471/1000000)⟩⟩, ⟨.polynomial 65, [54, 14, 94], ⟨15, true, (338291/1000000)⟩⟩, ⟨.polynomial 66, [32, 112, 18], ⟨58, true, (66601/125000)⟩⟩, ⟨.polynomial 67, [32, 113, 59], ⟨18, true, (421769/1000000)⟩⟩, ⟨.polynomial 68, [14, 114, 7], ⟨78, true, (412601/1000000)⟩⟩, ⟨.polynomial 69, [115, 33, 20], ⟨89, true, (223459/500000)⟩⟩, ⟨.polynomial 1, [46, 112, 26], ⟨234, true, (69441/200000)⟩⟩, ⟨.polynomial 70, [47, 34, 107], ⟨123, true, (15181/40000)⟩⟩]
def state13 : List Endpoint := [⟨123, true, (15181/40000)⟩, ⟨234, true, (69441/200000)⟩, ⟨89, true, (223459/500000)⟩, ⟨78, true, (412601/1000000)⟩, ⟨18, true, (421769/1000000)⟩, ⟨58, true, (66601/125000)⟩, ⟨15, true, (338291/1000000)⟩, ⟨48, true, (366471/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [48, 16, 14], ⟨237, true, (35533/100000)⟩⟩, ⟨.polynomial 72, [49, 35, 27], ⟨239, true, (381853/1000000)⟩⟩, ⟨.polynomial 73, [116, 115, 51], ⟨248, true, (65969/200000)⟩⟩, ⟨.polynomial 74, [48, 20, 104], ⟨125, true, (212959/500000)⟩⟩, ⟨.polynomial 75, [21, 63, 101], ⟨129, true, (20837/62500)⟩⟩, ⟨.polynomial 76, [49, 70, 106], ⟨135, true, (551099/1000000)⟩⟩, ⟨.polynomial 2, [48, 109, 107], ⟨145, true, (371289/1000000)⟩⟩, ⟨.polynomial 3, [110, 47, 104], ⟨149, true, (39363/125000)⟩⟩]
def state14 : List Endpoint := [⟨149, true, (39363/125000)⟩, ⟨145, true, (371289/1000000)⟩, ⟨135, true, (551099/1000000)⟩, ⟨129, true, (20837/62500)⟩, ⟨125, true, (212959/500000)⟩, ⟨248, true, (65969/200000)⟩, ⟨239, true, (381853/1000000)⟩, ⟨237, true, (35533/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [109, 39, 38], ⟨156, true, (82287/200000)⟩⟩, ⟨.polynomial 78, [110, 48, 69], ⟨158, true, (80529/200000)⟩⟩, ⟨.polynomial 79, [137, 5, 134, 8, 93], ⟨29, true, (104613/1000000)⟩⟩, ⟨.polynomial 80, [12, 119, 59, 122, 94], ⟨346, true, (136909/1000000)⟩⟩, ⟨.polynomial 81, [12, 122, 128, 123, 97], ⟨138, true, (137439/1000000)⟩⟩, ⟨.polynomial 82, [125, 0, 123, 7, 63], ⟨358, true, (106447/1000000)⟩⟩, ⟨.polynomial 5, [125, 121, 124, 122, 47], ⟨138, true, (73347/500000)⟩⟩, ⟨.polynomial 83, [125, 67, 124, 0, 65], ⟨389, true, (113141/1000000)⟩⟩]
def state15 : List Endpoint := [⟨389, true, (113141/1000000)⟩, ⟨138, true, (73347/500000)⟩, ⟨358, true, (106447/1000000)⟩, ⟨138, true, (137439/1000000)⟩, ⟨346, true, (136909/1000000)⟩, ⟨29, true, (104613/1000000)⟩, ⟨158, true, (80529/200000)⟩, ⟨156, true, (82287/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨389, true, (113141/1000000)⟩, ⟨358, true, (106447/1000000)⟩, ⟨346, true, (136909/1000000)⟩, ⟨29, true, (104613/1000000)⟩, ⟨158, true, (80529/200000)⟩, ⟨156, true, (82287/200000)⟩, ⟨149, true, (39363/125000)⟩, ⟨145, true, (371289/1000000)⟩, ⟨135, true, (551099/1000000)⟩, ⟨125, true, (212959/500000)⟩, ⟨248, true, (65969/200000)⟩, ⟨237, true, (35533/100000)⟩, ⟨234, true, (69441/200000)⟩, ⟨89, true, (223459/500000)⟩, ⟨78, true, (412601/1000000)⟩, ⟨18, true, (421769/1000000)⟩, ⟨58, true, (66601/125000)⟩, ⟨15, true, (338291/1000000)⟩, ⟨48, true, (366471/1000000)⟩, ⟨13, true, (45587/125000)⟩, ⟨34, true, (5517/15625)⟩, ⟨789, false, (6698/15625)⟩, ⟨678, true, (75977/500000)⟩, ⟨479, false, (16689/50000)⟩, ⟨379, false, (402461/1000000)⟩, ⟨367, true, (55073/500000)⟩, ⟨357, false, (13611/25000)⟩, ⟨67, true, (167647/1000000)⟩, ⟨37, true, (74487/200000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨237, false, (593643/1000000)⟩, ⟨456, true, (194027/1000000)⟩, ⟨169, true, (85019/250000)⟩, ⟨356, false, (51539/125000)⟩, ⟨16, true, (22337/125000)⟩, ⟨56, true, (64941/250000)⟩, ⟨478, true, (168413/1000000)⟩, ⟨137, false, (316641/1000000)⟩, ⟨357, true, (295361/1000000)⟩, ⟨257, true, (18751/100000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨236, true, (123743/1000000)⟩, ⟨134, false, (335189/500000)⟩, ⟨139, true, (45243/100000)⟩, ⟨46, true, (64813/500000)⟩, ⟨168, true, (150073/1000000)⟩, ⟨457, false, (371449/1000000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (46729988069/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 38, 41, 45, 48, 53, 54, 57, 59, 60, 61, 62, 63, 64, 66, 68, 78, 80, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [8, 84, 1, 85, 33], ⟨138, true, (74157/500000)⟩⟩, ⟨.polynomial 85, [13, 8, 92, 90, 44], ⟨245, true, (148979/500000)⟩⟩, ⟨.polynomial 6, [93, 85, 12, 9, 62], ⟨148, true, (121371/500000)⟩⟩, ⟨.polynomial 86, [1, 81, 42, 85, 50], ⟨259, true, (121547/1000000)⟩⟩, ⟨.polynomial 11, [95, 84, 13, 85, 56], ⟨127, true, (6073/40000)⟩⟩, ⟨.polynomial 12, [93, 85, 13, 86, 57], ⟨137, true, (41443/250000)⟩⟩, ⟨.polynomial 87, [87, 10, 3, 86, 58], ⟨178, true, (10767/100000)⟩⟩, ⟨.polynomial 88, [36, 83, 100, 2, 55], ⟨279, true, (20751/200000)⟩⟩]
def state16 : List Endpoint := [⟨279, true, (20751/200000)⟩, ⟨178, true, (10767/100000)⟩, ⟨137, true, (41443/250000)⟩, ⟨127, true, (6073/40000)⟩, ⟨259, true, (121547/1000000)⟩, ⟨148, true, (121371/500000)⟩, ⟨245, true, (148979/500000)⟩, ⟨138, true, (74157/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [36, 86, 101, 46, 32], ⟨57, true, (154313/1000000)⟩⟩, ⟨.polynomial 90, [37, 85, 102, 3, 33], ⟨17, true, (124367/1000000)⟩⟩, ⟨.polynomial 90, [38, 86, 103, 4, 58], ⟨379, true, (103111/500000)⟩⟩, ⟨.polynomial 14, [25, 87, 104, 4, 59], ⟨789, true, (199349/1000000)⟩⟩, ⟨.polynomial 91, [98, 90, 1, 94, 35], ⟨359, true, (121603/1000000)⟩⟩, ⟨.polynomial 92, [25, 107, 100, 111, 105, 58, 71], ⟨36, true, (95263/1000000)⟩⟩, ⟨.polynomial 93, [20, 0, 58, 59, 100, 48, 57], ⟨69, true, (96799/500000)⟩⟩, ⟨.polynomial 17, [103, 108, 21, 43, 101, 5, 68], ⟨47, true, (54223/200000)⟩⟩]
def state17 : List Endpoint := [⟨47, true, (54223/200000)⟩, ⟨69, true, (96799/500000)⟩, ⟨36, true, (95263/1000000)⟩, ⟨359, true, (121603/1000000)⟩, ⟨789, true, (199349/1000000)⟩, ⟨379, true, (103111/500000)⟩, ⟨17, true, (124367/1000000)⟩, ⟨57, true, (154313/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 94, [14, 110, 47, 113, 106, 32, 86], ⟨256, true, (75037/500000)⟩⟩, ⟨.polynomial 95, [25, 111, 22, 112, 102, 33, 84], ⟨356, true, (186707/1000000)⟩⟩, ⟨.polynomial 96, [103, 31, 50, 113, 62, 112, 85], ⟨369, true, (77377/500000)⟩⟩, ⟨.polynomial 97, [103, 120, 113, 31, 114, 109, 77], ⟨36, true, (12641/125000)⟩⟩, ⟨.polynomial 98, [66, 121, 114, 111, 35, 110, 78], ⟨16, true, (195881/1000000)⟩⟩, ⟨.polynomial 24, [106, 31, 105, 112, 20, 111, 85], ⟨168, true, (160881/1000000)⟩⟩, ⟨.polynomial 99, [30, 120, 39, 64, 41, 5, 96], ⟨126, true, (86591/500000)⟩⟩, ⟨.polynomial 100, [112, 0, 30, 65, 31, 113, 66], ⟨256, true, (182783/1000000)⟩⟩]
def state18 : List Endpoint := [⟨256, true, (182783/1000000)⟩, ⟨126, true, (86591/500000)⟩, ⟨168, true, (160881/1000000)⟩, ⟨16, true, (195881/1000000)⟩, ⟨36, true, (12641/125000)⟩, ⟨369, true, (77377/500000)⟩, ⟨356, true, (186707/1000000)⟩, ⟨256, true, (75037/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 101, [30, 66, 68, 114, 110, 1, 67], ⟨269, true, (45091/250000)⟩⟩, ⟨.polynomial 27, [126, 110, 115, 44, 123, 113, 87], ⟨46, true, (1777/12500)⟩⟩, ⟨.polynomial 28, [0, 25, 120, 114, 44, 111, 99], ⟨468, true, (37871/250000)⟩⟩, ⟨.polynomial 29, [62, 26, 121, 35, 43, 112, 100], ⟨568, true, (219119/1000000)⟩⟩, ⟨.polynomial 34, [124, 34, 45, 114, 47, 110, 82], ⟨49, true, (20471/62500)⟩⟩, ⟨.polynomial 36, [19, 106, 105, 45, 122, 33, 95], ⟨578, true, (14369/62500)⟩⟩, ⟨.polynomial 102, [50, 110, 119, 20, 126, 111, 67], ⟨45, true, (79423/250000)⟩⟩, ⟨.polynomial 103, [114, 21, 47, 112, 49, 111, 103], ⟨178, true, (137969/1000000)⟩⟩]
def state19 : List Endpoint := [⟨178, true, (137969/1000000)⟩, ⟨45, true, (79423/250000)⟩, ⟨578, true, (14369/62500)⟩, ⟨49, true, (20471/62500)⟩, ⟨568, true, (219119/1000000)⟩, ⟨468, true, (37871/250000)⟩, ⟨46, true, (1777/12500)⟩, ⟨269, true, (45091/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 104, [134, 54, 43, 126, 61, 116, 73], ⟨268, true, (96879/1000000)⟩⟩, ⟨.polynomial 105, [39, 117, 77, 6, 119, 11, 76], ⟨689, true, (201169/1000000)⟩⟩, ⟨.polynomial 40, [130, 110, 42, 127, 53, 112, 103], ⟨379, true, (105943/500000)⟩⟩, ⟨.polynomial 41, [124, 111, 42, 0, 123, 113, 89], ⟨479, true, (78151/500000)⟩⟩, ⟨.polynomial 42, [16, 10, 38], ⟨34, true, (380197/1000000)⟩⟩, ⟨.polynomial 106, [17, 72, 19], ⟨35, true, (547599/1000000)⟩⟩, ⟨.polynomial 43, [18, 17, 123], ⟨13, true, (390009/1000000)⟩⟩, ⟨.polynomial 107, [19, 66, 64], ⟨37, true, (378921/1000000)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (378921/1000000)⟩, ⟨13, true, (390009/1000000)⟩, ⟨35, true, (547599/1000000)⟩, ⟨34, true, (380197/1000000)⟩, ⟨479, true, (78151/500000)⟩, ⟨379, true, (105943/500000)⟩, ⟨689, true, (201169/1000000)⟩, ⟨268, true, (96879/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨37, true, (378921/1000000)⟩, ⟨13, true, (390009/1000000)⟩, ⟨35, true, (547599/1000000)⟩, ⟨34, true, (380197/1000000)⟩, ⟨479, true, (78151/500000)⟩, ⟨379, true, (105943/500000)⟩, ⟨689, true, (201169/1000000)⟩, ⟨268, true, (96879/1000000)⟩, ⟨178, true, (137969/1000000)⟩, ⟨45, true, (79423/250000)⟩, ⟨578, true, (14369/62500)⟩, ⟨49, true, (20471/62500)⟩, ⟨568, true, (219119/1000000)⟩, ⟨468, true, (37871/250000)⟩, ⟨46, true, (1777/12500)⟩, ⟨269, true, (45091/250000)⟩, ⟨256, true, (182783/1000000)⟩, ⟨126, true, (86591/500000)⟩, ⟨168, true, (160881/1000000)⟩, ⟨16, true, (195881/1000000)⟩, ⟨36, true, (12641/125000)⟩, ⟨369, true, (77377/500000)⟩, ⟨356, true, (186707/1000000)⟩, ⟨47, true, (54223/200000)⟩, ⟨69, true, (96799/500000)⟩, ⟨359, true, (121603/1000000)⟩, ⟨789, true, (199349/1000000)⟩, ⟨17, true, (124367/1000000)⟩, ⟨57, true, (154313/1000000)⟩, ⟨279, true, (20751/200000)⟩, ⟨137, true, (41443/250000)⟩, ⟨127, true, (6073/40000)⟩, ⟨259, true, (121547/1000000)⟩, ⟨148, true, (121371/500000)⟩, ⟨138, true, (74157/500000)⟩, ⟨389, true, (113141/1000000)⟩, ⟨358, true, (106447/1000000)⟩, ⟨346, true, (136909/1000000)⟩, ⟨29, true, (104613/1000000)⟩, ⟨145, true, (371289/1000000)⟩, ⟨789, false, (6698/15625)⟩, ⟨479, false, (16689/50000)⟩, ⟨367, true, (55073/500000)⟩, ⟨357, false, (13611/25000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨237, false, (593643/1000000)⟩, ⟨56, true, (64941/250000)⟩, ⟨478, true, (168413/1000000)⟩, ⟨357, true, (295361/1000000)⟩, ⟨257, true, (18751/100000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨236, true, (123743/1000000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31, 32, 34, 35, 36, 37, 39, 40, 41, 42, 43, 47, 61, 63, 65, 66, 69, 70, 75, 76, 78, 79, 80, 81, 82, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 138, 139, 140, 141, 142] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [20, 24, 21], ⟨39, true, (11237/25000)⟩⟩, ⟨.polynomial 45, [15, 98, 14], ⟨48, true, (96661/250000)⟩⟩, ⟨.polynomial 108, [30, 29, 85], ⟨15, true, (2323/6250)⟩⟩, ⟨.polynomial 46, [49, 100, 15], ⟨58, true, (571883/1000000)⟩⟩, ⟨.polynomial 109, [23, 101, 22], ⟨18, true, (224881/500000)⟩⟩, ⟨.polynomial 47, [32, 101, 84], ⟨19, true, (310367/1000000)⟩⟩, ⟨.polynomial 48, [58, 99, 43], ⟨234, true, (88413/250000)⟩⟩, ⟨.polynomial 49, [59, 23, 29], ⟨235, true, (493233/1000000)⟩⟩]
def state21 : List Endpoint := [⟨235, true, (493233/1000000)⟩, ⟨234, true, (88413/250000)⟩, ⟨19, true, (310367/1000000)⟩, ⟨18, true, (224881/500000)⟩, ⟨58, true, (571883/1000000)⟩, ⟨15, true, (2323/6250)⟩, ⟨48, true, (96661/250000)⟩, ⟨39, true, (11237/25000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 50, [60, 25, 96], ⟨123, true, (15597/40000)⟩⟩, ⟨.polynomial 51, [61, 24, 30], ⟨239, true, (458861/1000000)⟩⟩, ⟨.polynomial 110, [103, 17, 23], ⟨248, true, (341363/1000000)⟩⟩, ⟨.polynomial 52, [60, 42, 94], ⟨125, true, (86467/200000)⟩⟩, ⟨.polynomial 53, [28, 19, 24], ⟨258, true, (498781/1000000)⟩⟩, ⟨.polynomial 54, [44, 42, 92], ⟨129, true, (17429/50000)⟩⟩, ⟨.polynomial 55, [21, 29, 20], ⟨289, true, (119603/250000)⟩⟩, ⟨.polynomial 111, [63, 45, 98], ⟨135, true, (554133/1000000)⟩⟩]
def state22 : List Endpoint := [⟨135, true, (554133/1000000)⟩, ⟨289, true, (119603/250000)⟩, ⟨129, true, (17429/50000)⟩, ⟨258, true, (498781/1000000)⟩, ⟨125, true, (86467/200000)⟩, ⟨248, true, (341363/1000000)⟩, ⟨239, true, (458861/1000000)⟩, ⟨123, true, (15597/40000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 56, [46, 21, 95], ⟨139, true, (235329/500000)⟩⟩, ⟨.polynomial 58, [101, 21, 96], ⟨149, true, (171151/500000)⟩⟩, ⟨.polynomial 59, [101, 28, 26], ⟨158, true, (460873/1000000)⟩⟩, ⟨.polynomial 60, [27, 98, 45], ⟨189, true, (215159/500000)⟩⟩, ⟨.polynomial 112, [67, 60], ⟨489, true, (48921/500000)⟩⟩, ⟨.polynomial 61, [60], ⟨134, false, (628711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [98, 110, 41, 42, 18, 58, 3], ⟨568, true, (28861/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [95, 0, 120, 69, 126, 15, 118], ⟨236, true, (8479/62500)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (8479/62500)⟩, ⟨568, true, (28861/125000)⟩, ⟨134, false, (628711/1000000)⟩, ⟨489, true, (48921/500000)⟩, ⟨189, true, (215159/500000)⟩, ⟨158, true, (460873/1000000)⟩, ⟨149, true, (171151/500000)⟩, ⟨139, true, (235329/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [94, 103, 120, 51, 125, 12, 56], ⟨257, true, (100487/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [95, 104, 121, 52, 124, 42, 40], ⟨267, true, (135737/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [96, 105, 122, 53, 29, 117, 115], ⟨347, true, (308813/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [97, 106, 123, 54, 29, 11, 52], ⟨357, true, (307841/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [98, 107, 124, 55, 37, 67, 113], ⟨457, true, (20211/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [99, 108, 125, 56, 27, 62, 8], ⟨478, true, (47981/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [100, 109, 126, 57, 26, 11, 110], ⟨578, true, (69171/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 1,8, true⟩, [101, 110, 127, 58, 26, 85], ⟨178, false, (146537/500000)⟩⟩]
def state24 : List Endpoint := [⟨178, false, (146537/500000)⟩, ⟨578, true, (69171/250000)⟩, ⟨478, true, (47981/250000)⟩, ⟨457, true, (20211/100000)⟩, ⟨357, true, (307841/1000000)⟩, ⟨347, true, (308813/1000000)⟩, ⟨267, true, (135737/1000000)⟩, ⟨257, true, (100487/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [100, 69, 125, 8, 133, 34, 41], ⟨56, true, (54643/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [101, 70, 126, 9, 77, 33, 56], ⟨67, true, (19953/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [102, 71, 127, 10, 72, 33, 45], ⟨69, true, (54159/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [103, 72, 128, 11, 26, 129], ⟨126, true, (183261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [104, 73, 129, 12, 104], ⟨346, false, (81901/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [105, 74, 130, 13, 104, 129], ⟨356, false, (393557/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [106, 75, 131, 14, 13, 10, 9], ⟨567, true, (219117/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [107, 76, 132, 15, 70, 69, 123], ⟨167, true, (29911/250000)⟩⟩]
def state25 : List Endpoint := [⟨167, true, (29911/250000)⟩, ⟨567, true, (219117/1000000)⟩, ⟨356, false, (393557/1000000)⟩, ⟨346, false, (81901/250000)⟩, ⟨126, true, (183261/1000000)⟩, ⟨69, true, (54159/250000)⟩, ⟨67, true, (19953/100000)⟩, ⟨56, true, (54643/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨167, true, (29911/250000)⟩, ⟨567, true, (219117/1000000)⟩, ⟨356, false, (393557/1000000)⟩, ⟨346, false, (81901/250000)⟩, ⟨126, true, (183261/1000000)⟩, ⟨69, true, (54159/250000)⟩, ⟨67, true, (19953/100000)⟩, ⟨56, true, (54643/200000)⟩, ⟨178, false, (146537/500000)⟩, ⟨578, true, (69171/250000)⟩, ⟨478, true, (47981/250000)⟩, ⟨457, true, (20211/100000)⟩, ⟨357, true, (307841/1000000)⟩, ⟨347, true, (308813/1000000)⟩, ⟨267, true, (135737/1000000)⟩, ⟨257, true, (100487/500000)⟩, ⟨236, true, (8479/62500)⟩, ⟨134, false, (628711/1000000)⟩, ⟨489, true, (48921/500000)⟩, ⟨189, true, (215159/500000)⟩, ⟨158, true, (460873/1000000)⟩, ⟨149, true, (171151/500000)⟩, ⟨139, true, (235329/500000)⟩, ⟨135, true, (554133/1000000)⟩, ⟨289, true, (119603/250000)⟩, ⟨129, true, (17429/50000)⟩, ⟨258, true, (498781/1000000)⟩, ⟨125, true, (86467/200000)⟩, ⟨248, true, (341363/1000000)⟩, ⟨239, true, (458861/1000000)⟩, ⟨235, true, (493233/1000000)⟩, ⟨234, true, (88413/250000)⟩, ⟨19, true, (310367/1000000)⟩, ⟨15, true, (2323/6250)⟩, ⟨13, true, (390009/1000000)⟩, ⟨479, true, (78151/500000)⟩, ⟨379, true, (105943/500000)⟩, ⟨268, true, (96879/1000000)⟩, ⟨178, true, (137969/1000000)⟩, ⟨46, true, (1777/12500)⟩, ⟨269, true, (45091/250000)⟩, ⟨256, true, (182783/1000000)⟩, ⟨168, true, (160881/1000000)⟩, ⟨36, true, (12641/125000)⟩, ⟨356, true, (186707/1000000)⟩, ⟨359, true, (121603/1000000)⟩, ⟨57, true, (154313/1000000)⟩, ⟨279, true, (20751/200000)⟩, ⟨137, true, (41443/250000)⟩, ⟨127, true, (6073/40000)⟩, ⟨138, true, (74157/500000)⟩, ⟨389, true, (113141/1000000)⟩, ⟨358, true, (106447/1000000)⟩, ⟨346, true, (136909/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨367, true, (55073/500000)⟩, ⟨357, false, (13611/25000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨237, false, (593643/1000000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 37, 41, 44, 45, 47, 48, 54, 55, 56, 58, 60, 62, 65, 68, 69, 70, 71, 74, 75, 76, 77, 81, 82, 83, 84, 85, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [76, 53, 100, 16, 25, 22, 21], ⟨169, true, (182653/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [76, 45, 42, 17, 108, 35, 34], ⟨16, true, (109679/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [76, 97, 6, 18, 33, 100], ⟨346, true, (146149/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [77, 98, 7, 19, 33, 26], ⟨356, true, (190371/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,9, false⟩, [78, 99, 8, 20, 33, 26], ⟨369, true, (83767/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [79, 100, 9, 21, 31, 57, 25], ⟨568, true, (239451/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [80, 101, 10, 22, 30, 57, 25], ⟨689, true, (234239/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [65, 62, 21, 23, 35, 104, 17], ⟨468, true, (20211/125000)⟩⟩]
def state26 : List Endpoint := [⟨468, true, (20211/125000)⟩, ⟨689, true, (234239/1000000)⟩, ⟨568, true, (239451/1000000)⟩, ⟨369, true, (83767/500000)⟩, ⟨356, true, (190371/1000000)⟩, ⟨346, true, (146149/1000000)⟩, ⟨16, true, (109679/500000)⟩, ⟨169, true, (182653/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 2,3, true⟩, [77, 95, 55, 57, 82, 81], ⟨237, false, (148051/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [75, 96, 45, 57, 43, 41], ⟨17, true, (127131/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [75, 100, 101, 21, 111, 37], ⟨127, true, (30579/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [76, 101, 102, 22, 111, 52, 15], ⟨267, true, (140703/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [77, 102, 103, 23, 110, 35], ⟨137, true, (83139/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [78, 103, 104, 24, 10, 9, 108], ⟨367, true, (118111/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [79, 104, 105, 25, 110, 59, 80], ⟨379, false, (200539/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [80, 105, 106, 26, 7, 9, 57], ⟨678, true, (174123/1000000)⟩⟩]
def state27 : List Endpoint := [⟨678, true, (174123/1000000)⟩, ⟨379, false, (200539/500000)⟩, ⟨367, true, (118111/1000000)⟩, ⟨137, true, (83139/500000)⟩, ⟨267, true, (140703/1000000)⟩, ⟨127, true, (30579/200000)⟩, ⟨17, true, (127131/1000000)⟩, ⟨237, false, (148051/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 8,9, true⟩, [80, 103, 51, 107, 34, 78], ⟨789, false, (427813/1000000)⟩⟩, ⟨.polynomial 113, [60, 24, 13], ⟨35, true, (282357/500000)⟩⟩, ⟨.polynomial 63, [61, 16, 113], ⟨13, true, (206743/500000)⟩⟩, ⟨.polynomial 114, [62, 25, 5], ⟨37, true, (418769/1000000)⟩⟩, ⟨.polynomial 64, [59, 124, 12], ⟨48, true, (24803/62500)⟩⟩, ⟨.polynomial 65, [67, 11, 111], ⟨15, true, (93611/250000)⟩⟩, ⟨.polynomial 66, [29, 126, 16], ⟨58, true, (302833/500000)⟩⟩, ⟨.polynomial 67, [21, 127, 65], ⟨18, true, (473239/1000000)⟩⟩]
def state28 : List Endpoint := [⟨18, true, (473239/1000000)⟩, ⟨58, true, (302833/500000)⟩, ⟨15, true, (93611/250000)⟩, ⟨48, true, (24803/62500)⟩, ⟨37, true, (418769/1000000)⟩, ⟨13, true, (206743/500000)⟩, ⟨35, true, (282357/500000)⟩, ⟨789, false, (427813/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 0, [14, 127, 111], ⟨19, true, (313131/1000000)⟩⟩, ⟨.polynomial 69, [129, 30, 18], ⟨89, true, (4351/8000)⟩⟩, ⟨.polynomial 1, [42, 126, 23], ⟨234, true, (374813/1000000)⟩⟩, ⟨.polynomial 70, [43, 31, 122], ⟨123, true, (16477/40000)⟩⟩, ⟨.polynomial 71, [44, 16, 14], ⟨237, true, (197239/500000)⟩⟩, ⟨.polynomial 72, [45, 69, 24], ⟨239, true, (241781/500000)⟩⟩, ⟨.polynomial 73, [130, 67, 22], ⟨248, true, (351567/1000000)⟩⟩, ⟨.polynomial 74, [46, 20, 121], ⟨125, true, (446869/1000000)⟩⟩]
def state29 : List Endpoint := [⟨125, true, (446869/1000000)⟩, ⟨248, true, (351567/1000000)⟩, ⟨239, true, (241781/500000)⟩, ⟨237, true, (197239/500000)⟩, ⟨123, true, (16477/40000)⟩, ⟨234, true, (374813/1000000)⟩, ⟨89, true, (4351/8000)⟩, ⟨19, true, (313131/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨125, true, (446869/1000000)⟩, ⟨248, true, (351567/1000000)⟩, ⟨239, true, (241781/500000)⟩, ⟨237, true, (197239/500000)⟩, ⟨123, true, (16477/40000)⟩, ⟨234, true, (374813/1000000)⟩, ⟨89, true, (4351/8000)⟩, ⟨19, true, (313131/1000000)⟩, ⟨18, true, (473239/1000000)⟩, ⟨58, true, (302833/500000)⟩, ⟨15, true, (93611/250000)⟩, ⟨48, true, (24803/62500)⟩, ⟨37, true, (418769/1000000)⟩, ⟨13, true, (206743/500000)⟩, ⟨35, true, (282357/500000)⟩, ⟨789, false, (427813/1000000)⟩, ⟨678, true, (174123/1000000)⟩, ⟨379, false, (200539/500000)⟩, ⟨367, true, (118111/1000000)⟩, ⟨137, true, (83139/500000)⟩, ⟨127, true, (30579/200000)⟩, ⟨237, false, (148051/250000)⟩, ⟨468, true, (20211/125000)⟩, ⟨689, true, (234239/1000000)⟩, ⟨16, true, (109679/500000)⟩, ⟨169, true, (182653/500000)⟩, ⟨167, true, (29911/250000)⟩, ⟨567, true, (219117/1000000)⟩, ⟨356, false, (393557/1000000)⟩, ⟨346, false, (81901/250000)⟩, ⟨67, true, (19953/100000)⟩, ⟨56, true, (54643/200000)⟩, ⟨178, false, (146537/500000)⟩, ⟨578, true, (69171/250000)⟩, ⟨478, true, (47981/250000)⟩, ⟨457, true, (20211/100000)⟩, ⟨357, true, (307841/1000000)⟩, ⟨347, true, (308813/1000000)⟩, ⟨257, true, (100487/500000)⟩, ⟨236, true, (8479/62500)⟩, ⟨134, false, (628711/1000000)⟩, ⟨149, true, (171151/500000)⟩, ⟨379, true, (105943/500000)⟩, ⟨178, true, (137969/1000000)⟩, ⟨46, true, (1777/12500)⟩, ⟨256, true, (182783/1000000)⟩, ⟨359, true, (121603/1000000)⟩, ⟨279, true, (20751/200000)⟩, ⟨138, true, (74157/500000)⟩, ⟨479, false, (16689/50000)⟩, ⟨357, false, (13611/25000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 53, 68, 70, 71, 73, 77, 79, 82, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 75, [20, 47, 80], ⟨129, true, (6993/20000)⟩⟩, ⟨.polynomial 76, [37, 20, 84], ⟨135, true, (567119/1000000)⟩⟩, ⟨.polynomial 115, [21, 44, 82], ⟨139, true, (117791/250000)⟩⟩, ⟨.polynomial 2, [38, 87, 86], ⟨145, true, (38811/100000)⟩⟩, ⟨.polynomial 77, [87, 31, 30], ⟨156, true, (431761/1000000)⟩⟩, ⟨.polynomial 78, [88, 38, 48], ⟨158, true, (507653/1000000)⟩⟩, ⟨.polynomial 79, [109, 5, 106, 8, 73], ⟨29, true, (121867/1000000)⟩⟩, ⟨.polynomial 80, [12, 95, 46, 98, 74], ⟨346, true, (37311/250000)⟩⟩]
def state30 : List Endpoint := [⟨346, true, (37311/250000)⟩, ⟨29, true, (121867/1000000)⟩, ⟨158, true, (507653/1000000)⟩, ⟨156, true, (431761/1000000)⟩, ⟨145, true, (38811/100000)⟩, ⟨139, true, (117791/250000)⟩, ⟨135, true, (567119/1000000)⟩, ⟨129, true, (6993/20000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 82, [100, 56, 98, 6, 48], ⟨358, true, (118403/1000000)⟩⟩, ⟨.polynomial 5, [100, 96, 99, 97, 38], ⟨138, true, (4751/31250)⟩⟩, ⟨.polynomial 83, [100, 7, 99, 0, 50], ⟨389, true, (25073/200000)⟩⟩, ⟨.polynomial 84, [9, 98, 2, 99, 39], ⟨138, true, (161993/1000000)⟩⟩, ⟨.polynomial 85, [17, 8, 106, 104, 52], ⟨245, true, (344037/1000000)⟩⟩, ⟨.polynomial 116, [99, 95, 98, 7, 71], ⟨589, true, (100207/1000000)⟩⟩, ⟨.polynomial 9, [27, 55, 21, 105, 73], ⟨14, true, (202981/500000)⟩⟩, ⟨.polynomial 11, [109, 98, 15, 99, 73], ⟨127, true, (3883/25000)⟩⟩]
def state31 : List Endpoint := [⟨127, true, (3883/25000)⟩, ⟨14, true, (202981/500000)⟩, ⟨589, true, (100207/1000000)⟩, ⟨245, true, (344037/1000000)⟩, ⟨138, true, (161993/1000000)⟩, ⟨389, true, (25073/200000)⟩, ⟨138, true, (4751/31250)⟩, ⟨358, true, (118403/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 12, [107, 99, 14, 100, 74], ⟨137, true, (33689/200000)⟩⟩, ⟨.polynomial 88, [68, 97, 113, 1, 71], ⟨279, true, (21019/200000)⟩⟩, ⟨.polynomial 89, [30, 99, 114, 54, 35], ⟨57, true, (84241/500000)⟩⟩, ⟨.polynomial 90, [31, 99, 115, 2, 36], ⟨17, true, (851/6250)⟩⟩, ⟨.polynomial 90, [32, 100, 116, 3, 74], ⟨379, true, (9/40)⟩⟩, ⟨.polynomial 117, [32, 15, 29, 107, 94], ⟨148, true, (56273/200000)⟩⟩, ⟨.polynomial 118, [24, 103, 4, 68, 39], ⟨259, true, (143989/1000000)⟩⟩, ⟨.polynomial 91, [112, 104, 2, 108, 72], ⟨359, true, (25367/200000)⟩⟩]
def state32 : List Endpoint := [⟨359, true, (25367/200000)⟩, ⟨259, true, (143989/1000000)⟩, ⟨148, true, (56273/200000)⟩, ⟨379, true, (9/40)⟩, ⟨17, true, (851/6250)⟩, ⟨57, true, (84241/500000)⟩, ⟨279, true, (21019/200000)⟩, ⟨137, true, (33689/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 92, [29, 121, 114, 123, 119, 68, 88], ⟨36, true, (50987/500000)⟩⟩, ⟨.polynomial 93, [66, 0, 22, 69, 114, 49, 65], ⟨69, true, (242379/1000000)⟩⟩, ⟨.polynomial 17, [117, 122, 67, 38, 115, 6, 85], ⟨47, true, (39103/125000)⟩⟩, ⟨.polynomial 95, [25, 124, 22, 125, 115, 36, 99], ⟨356, true, (200343/1000000)⟩⟩, ⟨.polynomial 96, [116, 34, 53, 126, 25, 125, 100], ⟨369, true, (172349/1000000)⟩⟩, ⟨.polynomial 97, [116, 131, 126, 34, 127, 122, 93], ⟨36, true, (6609/62500)⟩⟩, ⟨.polynomial 24, [118, 31, 117, 124, 18, 123, 99], ⟨168, true, (166799/1000000)⟩⟩, ⟨.polynomial 119, [68, 130, 4, 70, 43, 124, 110], ⟨267, true, (153309/1000000)⟩⟩]
def state33 : List Endpoint := [⟨267, true, (153309/1000000)⟩, ⟨168, true, (166799/1000000)⟩, ⟨36, true, (6609/62500)⟩, ⟨369, true, (172349/1000000)⟩, ⟨356, true, (200343/1000000)⟩, ⟨47, true, (39103/125000)⟩, ⟨69, true, (242379/1000000)⟩, ⟨36, true, (50987/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 99, [30, 131, 42, 71, 45, 77, 110], ⟨126, true, (26227/125000)⟩⟩, ⟨.polynomial 100, [125, 0, 29, 72, 31, 126, 73], ⟨256, true, (216461/1000000)⟩⟩, ⟨.polynomial 101, [75, 73, 31, 127, 123, 1, 74], ⟨269, true, (110193/500000)⟩⟩, ⟨.polynomial 27, [137, 123, 128, 48, 134, 126, 102], ⟨46, true, (9331/62500)⟩⟩, ⟨.polynomial 34, [50, 77, 46, 125, 49, 121, 96], ⟨49, true, (93113/250000)⟩⟩, ⟨.polynomial 120, [42, 32, 129, 4, 24, 125, 105], ⟨146, true, (308053/1000000)⟩⟩, ⟨.polynomial 103, [124, 18, 47, 122, 49, 121, 70], ⟨45, true, (36133/100000)⟩⟩, ⟨.polynomial 103, [125, 19, 48, 123, 50, 122, 115], ⟨178, true, (153473/1000000)⟩⟩]
def state34 : List Endpoint := [⟨178, true, (153473/1000000)⟩, ⟨45, true, (36133/100000)⟩, ⟨146, true, (308053/1000000)⟩, ⟨49, true, (93113/250000)⟩, ⟨46, true, (9331/62500)⟩, ⟨269, true, (110193/500000)⟩, ⟨256, true, (216461/1000000)⟩, ⟨126, true, (26227/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨178, true, (153473/1000000)⟩, ⟨45, true, (36133/100000)⟩, ⟨146, true, (308053/1000000)⟩, ⟨49, true, (93113/250000)⟩, ⟨46, true, (9331/62500)⟩, ⟨269, true, (110193/500000)⟩, ⟨256, true, (216461/1000000)⟩, ⟨126, true, (26227/125000)⟩, ⟨267, true, (153309/1000000)⟩, ⟨168, true, (166799/1000000)⟩, ⟨36, true, (6609/62500)⟩, ⟨369, true, (172349/1000000)⟩, ⟨356, true, (200343/1000000)⟩, ⟨47, true, (39103/125000)⟩, ⟨69, true, (242379/1000000)⟩, ⟨359, true, (25367/200000)⟩, ⟨259, true, (143989/1000000)⟩, ⟨148, true, (56273/200000)⟩, ⟨379, true, (9/40)⟩, ⟨17, true, (851/6250)⟩, ⟨57, true, (84241/500000)⟩, ⟨137, true, (33689/200000)⟩, ⟨127, true, (3883/25000)⟩, ⟨14, true, (202981/500000)⟩, ⟨589, true, (100207/1000000)⟩, ⟨245, true, (344037/1000000)⟩, ⟨138, true, (161993/1000000)⟩, ⟨389, true, (25073/200000)⟩, ⟨358, true, (118403/1000000)⟩, ⟨346, true, (37311/250000)⟩, ⟨29, true, (121867/1000000)⟩, ⟨158, true, (507653/1000000)⟩, ⟨145, true, (38811/100000)⟩, ⟨135, true, (567119/1000000)⟩, ⟨237, true, (197239/500000)⟩, ⟨123, true, (16477/40000)⟩, ⟨18, true, (473239/1000000)⟩, ⟨58, true, (302833/500000)⟩, ⟨13, true, (206743/500000)⟩, ⟨35, true, (282357/500000)⟩, ⟨789, false, (427813/1000000)⟩, ⟨678, true, (174123/1000000)⟩, ⟨367, true, (118111/1000000)⟩, ⟨237, false, (148051/250000)⟩, ⟨468, true, (20211/125000)⟩, ⟨689, true, (234239/1000000)⟩, ⟨16, true, (109679/500000)⟩, ⟨67, true, (19953/100000)⟩, ⟨56, true, (54643/200000)⟩, ⟨578, true, (69171/250000)⟩, ⟨478, true, (47981/250000)⟩, ⟨357, true, (307841/1000000)⟩, ⟨257, true, (100487/500000)⟩, ⟨236, true, (8479/62500)⟩, ⟨134, false, (628711/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨357, false, (13611/25000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 36, 38, 43, 44, 48, 49, 53, 54, 55, 56, 58, 61, 62, 63, 64, 70, 71, 73, 74, 76, 78, 79, 80, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139, 140, 141, 142, 143] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 104, [105, 41, 34, 100, 57, 90, 59], ⟨268, true, (21273/200000)⟩⟩, ⟨.polynomial 121, [96, 10, 33, 91, 34, 45, 55], ⟨568, true, (242073/1000000)⟩⟩, ⟨.polynomial 122, [107, 85, 37, 101, 104, 20, 83], ⟨279, true, (106757/1000000)⟩⟩, ⟨.polynomial 40, [42, 86, 36, 102, 41, 87, 81], ⟨379, true, (45203/200000)⟩⟩, ⟨.polynomial 123, [5, 87, 36, 103, 27, 88, 82], ⟨479, true, (84493/500000)⟩⟩, ⟨.polynomial 124, [36, 104, 41, 89, 42, 88, 83], ⟨789, true, (232047/1000000)⟩⟩, ⟨.polynomial 106, [16, 54, 18], ⟨35, true, (289651/500000)⟩⟩, ⟨.polynomial 43, [17, 53, 98], ⟨13, true, (209051/500000)⟩⟩]
def state35 : List Endpoint := [⟨13, true, (209051/500000)⟩, ⟨35, true, (289651/500000)⟩, ⟨789, true, (232047/1000000)⟩, ⟨479, true, (84493/500000)⟩, ⟨379, true, (45203/200000)⟩, ⟨279, true, (106757/1000000)⟩, ⟨568, true, (242073/1000000)⟩, ⟨268, true, (21273/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 107, [18, 55, 50], ⟨37, true, (84677/200000)⟩⟩, ⟨.polynomial 44, [19, 23, 20], ⟨39, true, (65059/125000)⟩⟩, ⟨.polynomial 45, [14, 110, 54], ⟨48, true, (25249/62500)⟩⟩, ⟨.polynomial 108, [31, 30, 97], ⟨15, true, (198821/500000)⟩⟩, ⟨.polynomial 46, [60, 112, 10], ⟨58, true, (19009/31250)⟩⟩, ⟨.polynomial 109, [59, 113, 22], ⟨18, true, (479157/1000000)⟩⟩, ⟨.polynomial 125, [74, 72, 14], ⟨18, false, (372371/500000)⟩⟩, ⟨.polynomial 47, [34, 114, 98], ⟨19, true, (4027/12500)⟩⟩]
def state36 : List Endpoint := [⟨19, true, (4027/12500)⟩, ⟨18, false, (372371/500000)⟩, ⟨18, true, (479157/1000000)⟩, ⟨58, true, (19009/31250)⟩, ⟨15, true, (198821/500000)⟩, ⟨48, true, (25249/62500)⟩, ⟨39, true, (65059/125000)⟩, ⟨37, true, (84677/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 48, [69, 112, 45], ⟨234, true, (94477/250000)⟩⟩, ⟨.polynomial 49, [70, 23, 29], ⟨235, true, (138117/250000)⟩⟩, ⟨.polynomial 50, [71, 25, 109], ⟨123, true, (5481/12500)⟩⟩, ⟨.polynomial 126, [72, 27, 61], ⟨237, true, (101771/250000)⟩⟩, ⟨.polynomial 51, [73, 25, 31], ⟨239, true, (528399/1000000)⟩⟩, ⟨.polynomial 110, [117, 20, 65], ⟨248, true, (361053/1000000)⟩⟩, ⟨.polynomial 52, [74, 44, 108], ⟨125, true, (224647/500000)⟩⟩, ⟨.polynomial 53, [29, 22, 21], ⟨258, true, (564899/1000000)⟩⟩]
def state37 : List Endpoint := [⟨258, true, (564899/1000000)⟩, ⟨125, true, (224647/500000)⟩, ⟨248, true, (361053/1000000)⟩, ⟨239, true, (528399/1000000)⟩, ⟨237, true, (101771/250000)⟩, ⟨123, true, (5481/12500)⟩, ⟨235, true, (138117/250000)⟩, ⟨234, true, (94477/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 55, [23, 29, 69], ⟨289, true, (56099/100000)⟩⟩, ⟨.polynomial 111, [76, 46, 111], ⟨135, true, (284643/500000)⟩⟩, ⟨.polynomial 56, [47, 22, 109], ⟨139, true, (24373/50000)⟩⟩, ⟨.polynomial 58, [114, 22, 110], ⟨149, true, (177493/500000)⟩⟩, ⟨.polynomial 59, [114, 77, 28], ⟨158, true, (523157/1000000)⟩⟩, ⟨.polynomial 60, [29, 112, 23], ⟨189, true, (11963/25000)⟩⟩, ⟨.polynomial 112, [80, 70], ⟨489, true, (55831/500000)⟩⟩, ⟨.polynomial 61, [63], ⟨134, false, (61189/100000)⟩⟩]
def state38 : List Endpoint := [⟨134, false, (61189/100000)⟩, ⟨489, true, (55831/500000)⟩, ⟨189, true, (11963/25000)⟩, ⟨158, true, (523157/1000000)⟩, ⟨149, true, (177493/500000)⟩, ⟨139, true, (24373/50000)⟩, ⟨135, true, (284643/500000)⟩, ⟨289, true, (56099/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [113, 123, 78, 42, 19, 60, 3], ⟨568, true, (257363/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [110, 0, 133, 81, 138, 15, 131], ⟨236, true, (70989/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,8, true⟩, [110, 117, 133, 53, 19, 109], ⟨78, false, (16387/25000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [111, 118, 134, 54, 138, 12, 51], ⟨257, true, (108679/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [112, 119, 135, 55, 29, 10, 51], ⟨357, true, (320967/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [113, 120, 136, 56, 29, 102], ⟨137, false, (149971/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [114, 121, 137, 57, 39, 70, 126], ⟨457, true, (8609/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [115, 122, 138, 58, 28, 56, 8], ⟨478, true, (13243/62500)⟩⟩]
def state39 : List Endpoint := [⟨478, true, (13243/62500)⟩, ⟨457, true, (8609/40000)⟩, ⟨137, false, (149971/500000)⟩, ⟨357, true, (320967/1000000)⟩, ⟨257, true, (108679/500000)⟩, ⟨78, false, (16387/25000)⟩, ⟨236, true, (70989/500000)⟩, ⟨568, true, (257363/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨478, true, (13243/62500)⟩, ⟨457, true, (8609/40000)⟩, ⟨137, false, (149971/500000)⟩, ⟨357, true, (320967/1000000)⟩, ⟨257, true, (108679/500000)⟩, ⟨78, false, (16387/25000)⟩, ⟨236, true, (70989/500000)⟩, ⟨134, false, (61189/100000)⟩, ⟨489, true, (55831/500000)⟩, ⟨189, true, (11963/25000)⟩, ⟨158, true, (523157/1000000)⟩, ⟨149, true, (177493/500000)⟩, ⟨139, true, (24373/50000)⟩, ⟨135, true, (284643/500000)⟩, ⟨289, true, (56099/100000)⟩, ⟨258, true, (564899/1000000)⟩, ⟨125, true, (224647/500000)⟩, ⟨248, true, (361053/1000000)⟩, ⟨239, true, (528399/1000000)⟩, ⟨237, true, (101771/250000)⟩, ⟨123, true, (5481/12500)⟩, ⟨235, true, (138117/250000)⟩, ⟨234, true, (94477/250000)⟩, ⟨19, true, (4027/12500)⟩, ⟨18, false, (372371/500000)⟩, ⟨18, true, (479157/1000000)⟩, ⟨58, true, (19009/31250)⟩, ⟨15, true, (198821/500000)⟩, ⟨39, true, (65059/125000)⟩, ⟨37, true, (84677/200000)⟩, ⟨13, true, (209051/500000)⟩, ⟨35, true, (289651/500000)⟩, ⟨789, true, (232047/1000000)⟩, ⟨479, true, (84493/500000)⟩, ⟨379, true, (45203/200000)⟩, ⟨279, true, (106757/1000000)⟩, ⟨268, true, (21273/200000)⟩, ⟨178, true, (153473/1000000)⟩, ⟨45, true, (36133/100000)⟩, ⟨146, true, (308053/1000000)⟩, ⟨49, true, (93113/250000)⟩, ⟨46, true, (9331/62500)⟩, ⟨269, true, (110193/500000)⟩, ⟨256, true, (216461/1000000)⟩, ⟨168, true, (166799/1000000)⟩, ⟨36, true, (6609/62500)⟩, ⟨356, true, (200343/1000000)⟩, ⟨47, true, (39103/125000)⟩, ⟨359, true, (25367/200000)⟩, ⟨17, true, (851/6250)⟩, ⟨57, true, (84241/500000)⟩, ⟨127, true, (3883/25000)⟩, ⟨589, true, (100207/1000000)⟩, ⟨245, true, (344037/1000000)⟩, ⟨138, true, (161993/1000000)⟩, ⟨389, true, (25073/200000)⟩, ⟨358, true, (118403/1000000)⟩, ⟨346, true, (37311/250000)⟩, ⟨29, true, (121867/1000000)⟩, ⟨145, true, (38811/100000)⟩, ⟨367, true, (118111/1000000)⟩, ⟨237, false, (148051/250000)⟩, ⟨479, false, (16689/50000)⟩, ⟨357, false, (13611/25000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨37, false, (120233/200000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 49, 50, 52, 53, 55, 59, 60, 62, 64, 65, 66, 67, 68, 69, 70, 72, 82, 83, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [82, 89, 105, 49, 26, 10, 52], ⟨578, true, (302173/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 1,8, true⟩, [83, 90, 106, 50, 26, 68], ⟨178, false, (143349/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [82, 59, 104, 8, 111, 33, 40], ⟨56, true, (72813/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [83, 60, 105, 9, 67, 32, 50], ⟨67, true, (27417/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [84, 61, 106, 10, 62, 32, 44], ⟨69, true, (50493/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [85, 62, 107, 11, 21, 18, 64], ⟨156, true, (86963/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [86, 63, 108, 12, 10, 9, 7], ⟨567, true, (9339/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [86, 53, 50, 13, 115, 37, 34], ⟨16, true, (248897/1000000)⟩⟩]
def state40 : List Endpoint := [⟨16, true, (248897/1000000)⟩, ⟨567, true, (9339/40000)⟩, ⟨156, true, (86963/200000)⟩, ⟨69, true, (50493/200000)⟩, ⟨67, true, (27417/125000)⟩, ⟨56, true, (72813/250000)⟩, ⟨178, false, (143349/500000)⟩, ⟨578, true, (302173/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 2,1, true⟩, [87, 54, 51, 14, 28, 24], ⟨126, true, (217747/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,7, true⟩, [88, 55, 52, 15, 28, 13], ⟨267, true, (81621/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [89, 56, 53, 16, 89], ⟨356, false, (370403/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,1, true⟩, [90, 57, 54, 17, 87, 18, 70], ⟨146, false, (542557/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,1, false⟩, [90, 109, 3, 18, 90], ⟨126, false, (80173/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [91, 110, 4, 19, 35, 113], ⟨346, true, (154091/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [92, 111, 5, 20, 35, 27], ⟨356, true, (207921/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,9, false⟩, [93, 112, 6, 21, 33, 27], ⟨369, true, (18613/100000)⟩⟩]
def state41 : List Endpoint := [⟨369, true, (18613/100000)⟩, ⟨356, true, (207921/1000000)⟩, ⟨346, true, (154091/1000000)⟩, ⟨126, false, (80173/200000)⟩, ⟨146, false, (542557/1000000)⟩, ⟨356, false, (370403/1000000)⟩, ⟨267, true, (81621/500000)⟩, ⟨126, true, (217747/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [94, 113, 7, 22, 69, 117, 75], ⟨456, true, (229219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [95, 114, 8, 23, 32, 73, 27], ⟨568, true, (137043/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [96, 115, 9, 24, 32, 73, 27], ⟨689, true, (267937/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, false⟩, [80, 79, 9, 25, 98, 23], ⟨256, false, (356633/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [81, 80, 10, 26, 37, 119, 20], ⟨468, true, (43741/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,3, true⟩, [94, 110, 56, 72, 99, 98], ⟨237, false, (591711/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [92, 114, 115, 23, 44, 43, 42], ⟨237, true, (26901/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [93, 115, 116, 24, 126, 39], ⟨127, true, (38931/250000)⟩⟩]
def state42 : List Endpoint := [⟨127, true, (38931/250000)⟩, ⟨237, true, (26901/62500)⟩, ⟨237, false, (591711/1000000)⟩, ⟨468, true, (43741/250000)⟩, ⟨256, false, (356633/1000000)⟩, ⟨689, true, (267937/1000000)⟩, ⟨568, true, (137043/500000)⟩, ⟨456, true, (229219/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨127, true, (38931/250000)⟩, ⟨237, true, (26901/62500)⟩, ⟨237, false, (591711/1000000)⟩, ⟨468, true, (43741/250000)⟩, ⟨256, false, (356633/1000000)⟩, ⟨689, true, (267937/1000000)⟩, ⟨568, true, (137043/500000)⟩, ⟨456, true, (229219/1000000)⟩, ⟨369, true, (18613/100000)⟩, ⟨356, true, (207921/1000000)⟩, ⟨346, true, (154091/1000000)⟩, ⟨126, false, (80173/200000)⟩, ⟨146, false, (542557/1000000)⟩, ⟨356, false, (370403/1000000)⟩, ⟨126, true, (217747/1000000)⟩, ⟨16, true, (248897/1000000)⟩, ⟨567, true, (9339/40000)⟩, ⟨156, true, (86963/200000)⟩, ⟨69, true, (50493/200000)⟩, ⟨67, true, (27417/125000)⟩, ⟨56, true, (72813/250000)⟩, ⟨178, false, (143349/500000)⟩, ⟨578, true, (302173/1000000)⟩, ⟨478, true, (13243/62500)⟩, ⟨457, true, (8609/40000)⟩, ⟨137, false, (149971/500000)⟩, ⟨357, true, (320967/1000000)⟩, ⟨257, true, (108679/500000)⟩, ⟨78, false, (16387/25000)⟩, ⟨236, true, (70989/500000)⟩, ⟨134, false, (61189/100000)⟩, ⟨489, true, (55831/500000)⟩, ⟨149, true, (177493/500000)⟩, ⟨135, true, (284643/500000)⟩, ⟨19, true, (4027/12500)⟩, ⟨18, false, (372371/500000)⟩, ⟨18, true, (479157/1000000)⟩, ⟨789, true, (232047/1000000)⟩, ⟨479, true, (84493/500000)⟩, ⟨379, true, (45203/200000)⟩, ⟨279, true, (106757/1000000)⟩, ⟨268, true, (21273/200000)⟩, ⟨178, true, (153473/1000000)⟩, ⟨146, true, (308053/1000000)⟩, ⟨46, true, (9331/62500)⟩, ⟨269, true, (110193/500000)⟩, ⟨256, true, (216461/1000000)⟩, ⟨168, true, (166799/1000000)⟩, ⟨36, true, (6609/62500)⟩, ⟨359, true, (25367/200000)⟩, ⟨57, true, (84241/500000)⟩, ⟨589, true, (100207/1000000)⟩, ⟨138, true, (161993/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨357, false, (13611/25000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨37, false, (120233/200000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 37, 47, 48, 49, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 72, 74, 76, 78, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [61, 82, 83, 24, 90, 33], ⟨137, true, (84403/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [62, 83, 84, 25, 11, 10, 88], ⟨367, true, (30591/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [63, 84, 85, 26, 90, 51, 64], ⟨379, false, (80041/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [64, 85, 86, 27, 46, 20], ⟨167, true, (123933/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [65, 86, 87, 28, 35, 55, 62], ⟨789, false, (212213/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [65, 84, 43, 88, 8, 52, 10], ⟨678, true, (18619/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,1, true⟩, [64, 43, 85, 48, 42, 40], ⟨17, true, (68119/500000)⟩⟩, ⟨.polynomial 113, [55, 27, 16], ⟨35, true, (604917/1000000)⟩⟩]
def state43 : List Endpoint := [⟨35, true, (604917/1000000)⟩, ⟨17, true, (68119/500000)⟩, ⟨678, true, (18619/100000)⟩, ⟨789, false, (212213/500000)⟩, ⟨167, true, (123933/1000000)⟩, ⟨379, false, (80041/200000)⟩, ⟨367, true, (30591/250000)⟩, ⟨137, true, (84403/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 63, [56, 23, 95], ⟨13, true, (447641/1000000)⟩⟩, ⟨.polynomial 114, [57, 28, 7], ⟨37, true, (111861/250000)⟩⟩, ⟨.polynomial 64, [54, 106, 13], ⟨48, true, (20863/50000)⟩⟩, ⟨.polynomial 65, [61, 4, 93], ⟨15, true, (9943/25000)⟩⟩, ⟨.polynomial 66, [32, 108, 18], ⟨58, true, (329169/500000)⟩⟩, ⟨.polynomial 67, [28, 109, 60], ⟨18, true, (63587/125000)⟩⟩, ⟨.polynomial 0, [7, 109, 93], ⟨19, true, (161119/500000)⟩⟩, ⟨.polynomial 68, [34, 111, 9], ⟨78, true, (249263/500000)⟩⟩]
def state44 : List Endpoint := [⟨78, true, (249263/500000)⟩, ⟨19, true, (161119/500000)⟩, ⟨18, true, (63587/125000)⟩, ⟨58, true, (329169/500000)⟩, ⟨15, true, (9943/25000)⟩, ⟨48, true, (20863/50000)⟩, ⟨37, true, (111861/250000)⟩, ⟨13, true, (447641/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 69, [112, 34, 21], ⟨89, true, (306701/500000)⟩⟩, ⟨.polynomial 1, [46, 109, 27], ⟨234, true, (389069/1000000)⟩⟩, ⟨.polynomial 127, [47, 64, 27], ⟨235, true, (14159/25000)⟩⟩, ⟨.polynomial 70, [48, 33, 106], ⟨123, true, (18109/40000)⟩⟩, ⟨.polynomial 72, [49, 65, 28], ⟨239, true, (274247/500000)⟩⟩, ⟨.polynomial 74, [48, 21, 103], ⟨125, true, (233041/500000)⟩⟩, ⟨.polynomial 128, [68, 63, 28], ⟨258, true, (37307/62500)⟩⟩, ⟨.polynomial 75, [23, 63, 102], ⟨129, true, (355481/1000000)⟩⟩]
def state45 : List Endpoint := [⟨129, true, (355481/1000000)⟩, ⟨258, true, (37307/62500)⟩, ⟨125, true, (233041/500000)⟩, ⟨239, true, (274247/500000)⟩, ⟨123, true, (18109/40000)⟩, ⟨235, true, (14159/25000)⟩, ⟨234, true, (389069/1000000)⟩, ⟨89, true, (306701/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 76, [50, 23, 106], ⟨135, true, (582773/1000000)⟩⟩, ⟨.polynomial 115, [24, 64, 104], ⟨139, true, (487821/1000000)⟩⟩, ⟨.polynomial 2, [50, 109, 108], ⟨145, true, (16049/40000)⟩⟩, ⟨.polynomial 77, [109, 43, 23], ⟨156, true, (56301/125000)⟩⟩, ⟨.polynomial 78, [110, 50, 70], ⟨158, true, (274323/500000)⟩⟩, ⟨.polynomial 129, [127, 74, 126, 5, 40], ⟨29, true, (167/1250)⟩⟩, ⟨.polynomial 130, [59, 4, 9, 117, 98], ⟨369, true, (3783/20000)⟩⟩, ⟨.polynomial 82, [122, 83, 120, 6, 61], ⟨358, true, (127307/1000000)⟩⟩]
def state46 : List Endpoint := [⟨358, true, (127307/1000000)⟩, ⟨369, true, (3783/20000)⟩, ⟨29, true, (167/1250)⟩, ⟨158, true, (274323/500000)⟩, ⟨156, true, (56301/125000)⟩, ⟨145, true, (16049/40000)⟩, ⟨139, true, (487821/1000000)⟩, ⟨135, true, (582773/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 83, [121, 6, 120, 84, 62], ⟨389, true, (135091/1000000)⟩⟩, ⟨.polynomial 84, [8, 119, 1, 120, 46], ⟨138, true, (35657/200000)⟩⟩, ⟨.polynomial 85, [16, 7, 127, 125, 64], ⟨245, true, (92719/250000)⟩⟩, ⟨.polynomial 131, [27, 115, 85, 84, 89], ⟨59, true, (7129/50000)⟩⟩, ⟨.polynomial 132, [23, 120, 0, 121, 112], ⟨589, true, (107949/1000000)⟩⟩, ⟨.polynomial 9, [28, 69, 22, 127, 99], ⟨14, true, (17479/40000)⟩⟩, ⟨.polynomial 11, [131, 120, 16, 121, 99], ⟨127, true, (6341/40000)⟩⟩, ⟨.polynomial 12, [129, 121, 14, 122, 100], ⟨137, true, (10691/62500)⟩⟩]
def state47 : List Endpoint := [⟨137, true, (10691/62500)⟩, ⟨127, true, (6341/40000)⟩, ⟨14, true, (17479/40000)⟩, ⟨589, true, (107949/1000000)⟩, ⟨59, true, (7129/50000)⟩, ⟨245, true, (92719/250000)⟩, ⟨138, true, (35657/200000)⟩, ⟨389, true, (135091/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨137, true, (10691/62500)⟩, ⟨127, true, (6341/40000)⟩, ⟨14, true, (17479/40000)⟩, ⟨589, true, (107949/1000000)⟩, ⟨245, true, (92719/250000)⟩, ⟨138, true, (35657/200000)⟩, ⟨389, true, (135091/1000000)⟩, ⟨358, true, (127307/1000000)⟩, ⟨369, true, (3783/20000)⟩, ⟨29, true, (167/1250)⟩, ⟨158, true, (274323/500000)⟩, ⟨156, true, (56301/125000)⟩, ⟨145, true, (16049/40000)⟩, ⟨139, true, (487821/1000000)⟩, ⟨135, true, (582773/1000000)⟩, ⟨258, true, (37307/62500)⟩, ⟨125, true, (233041/500000)⟩, ⟨239, true, (274247/500000)⟩, ⟨123, true, (18109/40000)⟩, ⟨235, true, (14159/25000)⟩, ⟨234, true, (389069/1000000)⟩, ⟨89, true, (306701/500000)⟩, ⟨78, true, (249263/500000)⟩, ⟨18, true, (63587/125000)⟩, ⟨58, true, (329169/500000)⟩, ⟨15, true, (9943/25000)⟩, ⟨48, true, (20863/50000)⟩, ⟨37, true, (111861/250000)⟩, ⟨13, true, (447641/1000000)⟩, ⟨35, true, (604917/1000000)⟩, ⟨678, true, (18619/100000)⟩, ⟨789, false, (212213/500000)⟩, ⟨379, false, (80041/200000)⟩, ⟨367, true, (30591/250000)⟩, ⟨237, true, (26901/62500)⟩, ⟨237, false, (591711/1000000)⟩, ⟨468, true, (43741/250000)⟩, ⟨256, false, (356633/1000000)⟩, ⟨689, true, (267937/1000000)⟩, ⟨568, true, (137043/500000)⟩, ⟨456, true, (229219/1000000)⟩, ⟨126, false, (80173/200000)⟩, ⟨146, false, (542557/1000000)⟩, ⟨16, true, (248897/1000000)⟩, ⟨567, true, (9339/40000)⟩, ⟨67, true, (27417/125000)⟩, ⟨56, true, (72813/250000)⟩, ⟨178, false, (143349/500000)⟩, ⟨478, true, (13243/62500)⟩, ⟨137, false, (149971/500000)⟩, ⟨357, true, (320967/1000000)⟩, ⟨257, true, (108679/500000)⟩, ⟨78, false, (16387/25000)⟩, ⟨236, true, (70989/500000)⟩, ⟨134, false, (61189/100000)⟩, ⟨149, true, (177493/500000)⟩, ⟨18, false, (372371/500000)⟩, ⟨379, true, (45203/200000)⟩, ⟨268, true, (21273/200000)⟩, ⟨178, true, (153473/1000000)⟩, ⟨146, true, (308053/1000000)⟩, ⟨46, true, (9331/62500)⟩, ⟨256, true, (216461/1000000)⟩, ⟨359, true, (25367/200000)⟩, ⟨479, false, (16689/50000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨37, false, (120233/200000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 37, 38, 41, 42, 43, 44, 45, 46, 47, 51, 52, 55, 56, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 72, 75, 79, 81, 82, 83, 84, 86, 89, 93, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140, 141] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 133, [60, 91, 92, 11, 70], ⟨167, true, (25307/200000)⟩⟩, ⟨.polynomial 134, [66, 58, 104, 35, 67], ⟨279, true, (111309/1000000)⟩⟩, ⟨.polynomial 89, [29, 91, 105, 52, 34], ⟨57, true, (44641/250000)⟩⟩, ⟨.polynomial 90, [30, 91, 106, 3, 35], ⟨17, true, (143727/1000000)⟩⟩, ⟨.polynomial 90, [31, 92, 107, 4, 71], ⟨379, true, (236987/1000000)⟩⟩, ⟨.polynomial 135, [108, 8, 26, 94, 36], ⟨59, true, (79031/500000)⟩⟩, ⟨.polynomial 118, [23, 95, 4, 69, 38], ⟨259, true, (10171/62500)⟩⟩, ⟨.polynomial 91, [104, 96, 2, 100, 71], ⟨359, true, (5207/40000)⟩⟩]
def state48 : List Endpoint := [⟨359, true, (5207/40000)⟩, ⟨259, true, (10171/62500)⟩, ⟨59, true, (79031/500000)⟩, ⟨379, true, (236987/1000000)⟩, ⟨17, true, (143727/1000000)⟩, ⟨57, true, (44641/250000)⟩, ⟨279, true, (111309/1000000)⟩, ⟨167, true, (25307/200000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 136, [27, 112, 15, 113, 110, 54, 82], ⟨36, true, (27821/250000)⟩⟩, ⟨.polynomial 93, [64, 0, 22, 70, 106, 52, 63], ⟨69, true, (27723/100000)⟩⟩, ⟨.polynomial 17, [109, 113, 65, 37, 107, 6, 81], ⟨47, true, (1689/5000)⟩⟩, ⟨.polynomial 137, [102, 32, 70, 5, 21, 114, 92], ⟨578, true, (38583/125000)⟩⟩, ⟨.polynomial 138, [108, 27, 107, 28, 17, 74, 90], ⟨168, true, (188587/1000000)⟩⟩, ⟨.polynomial 99, [27, 118, 38, 66, 41, 75, 100], ⟨126, true, (121567/500000)⟩⟩, ⟨.polynomial 139, [11, 72, 2, 119, 36, 76, 96], ⟨267, true, (178363/1000000)⟩⟩, ⟨.polynomial 100, [115, 1, 27, 68, 29, 116, 69], ⟨256, true, (119903/500000)⟩⟩]
def state49 : List Endpoint := [⟨256, true, (119903/500000)⟩, ⟨267, true, (178363/1000000)⟩, ⟨126, true, (121567/500000)⟩, ⟨168, true, (188587/1000000)⟩, ⟨578, true, (38583/125000)⟩, ⟨47, true, (1689/5000)⟩, ⟨69, true, (27723/100000)⟩, ⟨36, true, (27821/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 101, [71, 69, 29, 117, 113, 2, 70], ⟨269, true, (247987/1000000)⟩⟩, ⟨.polynomial 140, [29, 75, 27, 118, 111, 3, 54], ⟨148, true, (163069/500000)⟩⟩, ⟨.polynomial 27, [126, 114, 119, 46, 123, 117, 95], ⟨46, true, (38573/250000)⟩⟩, ⟨.polynomial 141, [8, 114, 67, 10, 45, 52, 71], ⟨346, true, (80897/500000)⟩⟩, ⟨.polynomial 142, [45, 115, 30, 11, 44, 116, 76], ⟨356, true, (213857/1000000)⟩⟩, ⟨.polynomial 120, [41, 32, 121, 7, 25, 117, 99], ⟨146, true, (67313/200000)⟩⟩, ⟨.polynomial 103, [116, 18, 46, 114, 48, 113, 69], ⟨45, true, (49441/125000)⟩⟩, ⟨.polynomial 103, [117, 19, 47, 115, 49, 114, 108], ⟨178, true, (164343/1000000)⟩⟩]
def state50 : List Endpoint := [⟨178, true, (164343/1000000)⟩, ⟨45, true, (49441/125000)⟩, ⟨146, true, (67313/200000)⟩, ⟨356, true, (213857/1000000)⟩, ⟨346, true, (80897/500000)⟩, ⟨46, true, (38573/250000)⟩, ⟨148, true, (163069/500000)⟩, ⟨269, true, (247987/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 143, [44, 115, 124, 25, 43, 116, 73], ⟨245, true, (74713/200000)⟩⟩, ⟨.polynomial 144, [114, 48, 128, 35, 19, 1, 93], ⟨57, true, (90079/500000)⟩⟩, ⟨.polynomial 104, [135, 56, 60, 130, 91, 121, 92], ⟨268, true, (113791/1000000)⟩⟩, ⟨.polynomial 122, [136, 115, 45, 130, 133, 22, 113], ⟨279, true, (57239/500000)⟩⟩, ⟨.polynomial 40, [57, 116, 42, 131, 56, 117, 111], ⟨379, true, (11959/50000)⟩⟩, ⟨.polynomial 123, [6, 117, 41, 132, 31, 118, 112], ⟨479, true, (90221/500000)⟩⟩, ⟨.polynomial 124, [40, 133, 53, 119, 54, 118, 113], ⟨789, true, (62733/250000)⟩⟩, ⟨.polynomial 42, [22, 12, 11], ⟨34, true, (42737/100000)⟩⟩]
def state51 : List Endpoint := [⟨34, true, (42737/100000)⟩, ⟨789, true, (62733/250000)⟩, ⟨479, true, (90221/500000)⟩, ⟨379, true, (11959/50000)⟩, ⟨279, true, (57239/500000)⟩, ⟨268, true, (113791/1000000)⟩, ⟨57, true, (90079/500000)⟩, ⟨245, true, (74713/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨34, true, (42737/100000)⟩, ⟨789, true, (62733/250000)⟩, ⟨479, true, (90221/500000)⟩, ⟨379, true, (11959/50000)⟩, ⟨279, true, (57239/500000)⟩, ⟨268, true, (113791/1000000)⟩, ⟨57, true, (90079/500000)⟩, ⟨245, true, (74713/200000)⟩, ⟨178, true, (164343/1000000)⟩, ⟨45, true, (49441/125000)⟩, ⟨146, true, (67313/200000)⟩, ⟨356, true, (213857/1000000)⟩, ⟨346, true, (80897/500000)⟩, ⟨46, true, (38573/250000)⟩, ⟨148, true, (163069/500000)⟩, ⟨269, true, (247987/1000000)⟩, ⟨256, true, (119903/500000)⟩, ⟨267, true, (178363/1000000)⟩, ⟨126, true, (121567/500000)⟩, ⟨168, true, (188587/1000000)⟩, ⟨578, true, (38583/125000)⟩, ⟨69, true, (27723/100000)⟩, ⟨36, true, (27821/250000)⟩, ⟨359, true, (5207/40000)⟩, ⟨259, true, (10171/62500)⟩, ⟨59, true, (79031/500000)⟩, ⟨17, true, (143727/1000000)⟩, ⟨167, true, (25307/200000)⟩, ⟨137, true, (10691/62500)⟩, ⟨127, true, (6341/40000)⟩, ⟨589, true, (107949/1000000)⟩, ⟨138, true, (35657/200000)⟩, ⟨389, true, (135091/1000000)⟩, ⟨358, true, (127307/1000000)⟩, ⟨369, true, (3783/20000)⟩, ⟨29, true, (167/1250)⟩, ⟨145, true, (16049/40000)⟩, ⟨58, true, (329169/500000)⟩, ⟨789, false, (212213/500000)⟩, ⟨367, true, (30591/250000)⟩, ⟨237, false, (591711/1000000)⟩, ⟨468, true, (43741/250000)⟩, ⟨689, true, (267937/1000000)⟩, ⟨568, true, (137043/500000)⟩, ⟨456, true, (229219/1000000)⟩, ⟨126, false, (80173/200000)⟩, ⟨146, false, (542557/1000000)⟩, ⟨16, true, (248897/1000000)⟩, ⟨567, true, (9339/40000)⟩, ⟨67, true, (27417/125000)⟩, ⟨56, true, (72813/250000)⟩, ⟨478, true, (13243/62500)⟩, ⟨357, true, (320967/1000000)⟩, ⟨257, true, (108679/500000)⟩, ⟨78, false, (16387/25000)⟩, ⟨236, true, (70989/500000)⟩, ⟨479, false, (16689/50000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨37, false, (120233/200000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 31, 32, 33, 35, 37, 38, 39, 40, 41, 44, 56, 63, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 106, [22, 50, 11], ⟨35, true, (616393/1000000)⟩⟩, ⟨.polynomial 43, [23, 48, 89], ⟨13, true, (453181/1000000)⟩⟩, ⟨.polynomial 107, [24, 51, 41], ⟨37, true, (56623/125000)⟩⟩, ⟨.polynomial 44, [25, 24, 37], ⟨39, true, (9026/15625)⟩⟩, ⟨.polynomial 45, [17, 99, 45], ⟨48, true, (26391/62500)⟩⟩, ⟨.polynomial 108, [11, 31, 88], ⟨15, true, (83377/200000)⟩⟩, ⟨.polynomial 109, [53, 101, 25], ⟨18, true, (132621/250000)⟩⟩, ⟨.polynomial 125, [66, 61, 15], ⟨18, false, (183463/250000)⟩⟩]
def state52 : List Endpoint := [⟨18, false, (183463/250000)⟩, ⟨18, true, (132621/250000)⟩, ⟨15, true, (83377/200000)⟩, ⟨48, true, (26391/62500)⟩, ⟨39, true, (9026/15625)⟩, ⟨37, true, (56623/125000)⟩, ⟨13, true, (453181/1000000)⟩, ⟨35, true, (616393/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 47, [34, 102, 88], ⟨19, true, (329727/1000000)⟩⟩, ⟨.polynomial 49, [64, 25, 20], ⟨235, true, (595641/1000000)⟩⟩, ⟨.polynomial 49, [80, 65, 26], ⟨356, false, (173529/500000)⟩⟩, ⟨.polynomial 50, [66, 29, 99], ⟨123, true, (14941/31250)⟩⟩, ⟨.polynomial 126, [67, 29, 51], ⟨237, true, (88541/200000)⟩⟩, ⟨.polynomial 145, [105, 58, 59], ⟨124, false, (425211/500000)⟩⟩, ⟨.polynomial 110, [106, 19, 55], ⟨248, true, (76351/200000)⟩⟩, ⟨.polynomial 52, [68, 44, 98], ⟨125, true, (468883/1000000)⟩⟩]
def state53 : List Endpoint := [⟨125, true, (468883/1000000)⟩, ⟨248, true, (76351/200000)⟩, ⟨124, false, (425211/500000)⟩, ⟨237, true, (88541/200000)⟩, ⟨123, true, (14941/31250)⟩, ⟨356, false, (173529/500000)⟩, ⟨235, true, (595641/1000000)⟩, ⟨19, true, (329727/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 53, [32, 21, 59], ⟨258, true, (627683/1000000)⟩⟩, ⟨.polynomial 146, [35, 22, 36], ⟨128, true, (68189/125000)⟩⟩, ⟨.polynomial 54, [47, 22, 98], ⟨129, true, (366003/1000000)⟩⟩, ⟨.polynomial 55, [24, 34, 61], ⟨289, true, (125943/200000)⟩⟩, ⟨.polynomial 111, [72, 48, 103], ⟨135, true, (585023/1000000)⟩⟩, ⟨.polynomial 58, [105, 23, 101], ⟨149, true, (183221/500000)⟩⟩, ⟨.polynomial 147, [105, 70, 49], ⟨156, true, (45301/100000)⟩⟩, ⟨.polynomial 59, [106, 43, 31], ⟨158, true, (566007/1000000)⟩⟩]
def state54 : List Endpoint := [⟨158, true, (566007/1000000)⟩, ⟨156, true, (45301/100000)⟩, ⟨149, true, (183221/500000)⟩, ⟨135, true, (585023/1000000)⟩, ⟨289, true, (125943/200000)⟩, ⟨129, true, (366003/1000000)⟩, ⟨128, true, (68189/125000)⟩, ⟨258, true, (627683/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 60, [32, 104, 25], ⟨189, true, (20331/40000)⟩⟩, ⟨.polynomial 148, [69, 14], ⟨345, true, (30291/200000)⟩⟩, ⟨.polynomial 112, [77, 64], ⟨489, true, (123979/1000000)⟩⟩, ⟨.polynomial 61, [63], ⟨134, false, (23951/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [106, 116, 75, 50, 65, 61, 4], ⟨568, true, (35219/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [103, 0, 124, 79, 129, 19, 122], ⟨236, true, (7329/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,8, true⟩, [103, 110, 124, 56, 22, 102], ⟨78, false, (653117/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [104, 111, 125, 57, 129, 15, 55], ⟨257, true, (232221/1000000)⟩⟩]
def state55 : List Endpoint := [⟨257, true, (232221/1000000)⟩, ⟨78, false, (653117/1000000)⟩, ⟨236, true, (7329/50000)⟩, ⟨568, true, (35219/125000)⟩, ⟨134, false, (23951/40000)⟩, ⟨489, true, (123979/1000000)⟩, ⟨345, true, (30291/200000)⟩, ⟨189, true, (20331/40000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [105, 112, 126, 58, 31, 11, 55], ⟨357, true, (167159/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [106, 113, 127, 59, 42, 69, 118], ⟨457, true, (225489/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [107, 114, 128, 60, 29, 48, 7], ⟨478, true, (232537/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [108, 115, 129, 61, 72, 11, 65], ⟨578, true, (326709/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 1,8, true⟩, [109, 116, 130, 62, 29, 96], ⟨178, false, (275563/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [108, 49, 129, 7, 135, 36, 46], ⟨56, true, (30799/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [109, 50, 130, 8, 6, 5, 4], ⟨567, true, (245641/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [109, 50, 55, 9, 136, 37, 33], ⟨16, true, (55329/200000)⟩⟩]
def state56 : List Endpoint := [⟨16, true, (55329/200000)⟩, ⟨567, true, (245641/1000000)⟩, ⟨56, true, (30799/100000)⟩, ⟨178, false, (275563/1000000)⟩, ⟨578, true, (326709/1000000)⟩, ⟨478, true, (232537/1000000)⟩, ⟨457, true, (225489/1000000)⟩, ⟨357, true, (167159/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨16, true, (55329/200000)⟩, ⟨567, true, (245641/1000000)⟩, ⟨56, true, (30799/100000)⟩, ⟨178, false, (275563/1000000)⟩, ⟨578, true, (326709/1000000)⟩, ⟨478, true, (232537/1000000)⟩, ⟨457, true, (225489/1000000)⟩, ⟨357, true, (167159/500000)⟩, ⟨257, true, (232221/1000000)⟩, ⟨78, false, (653117/1000000)⟩, ⟨236, true, (7329/50000)⟩, ⟨134, false, (23951/40000)⟩, ⟨489, true, (123979/1000000)⟩, ⟨345, true, (30291/200000)⟩, ⟨189, true, (20331/40000)⟩, ⟨158, true, (566007/1000000)⟩, ⟨156, true, (45301/100000)⟩, ⟨149, true, (183221/500000)⟩, ⟨135, true, (585023/1000000)⟩, ⟨289, true, (125943/200000)⟩, ⟨129, true, (366003/1000000)⟩, ⟨128, true, (68189/125000)⟩, ⟨258, true, (627683/1000000)⟩, ⟨125, true, (468883/1000000)⟩, ⟨248, true, (76351/200000)⟩, ⟨124, false, (425211/500000)⟩, ⟨237, true, (88541/200000)⟩, ⟨123, true, (14941/31250)⟩, ⟨235, true, (595641/1000000)⟩, ⟨19, true, (329727/1000000)⟩, ⟨18, false, (183463/250000)⟩, ⟨18, true, (132621/250000)⟩, ⟨39, true, (9026/15625)⟩, ⟨37, true, (56623/125000)⟩, ⟨34, true, (42737/100000)⟩, ⟨789, true, (62733/250000)⟩, ⟨379, true, (11959/50000)⟩, ⟨279, true, (57239/500000)⟩, ⟨268, true, (113791/1000000)⟩, ⟨57, true, (90079/500000)⟩, ⟨245, true, (74713/200000)⟩, ⟨178, true, (164343/1000000)⟩, ⟨146, true, (67313/200000)⟩, ⟨356, true, (213857/1000000)⟩, ⟨346, true, (80897/500000)⟩, ⟨46, true, (38573/250000)⟩, ⟨148, true, (163069/500000)⟩, ⟨269, true, (247987/1000000)⟩, ⟨256, true, (119903/500000)⟩, ⟨168, true, (188587/1000000)⟩, ⟨36, true, (27821/250000)⟩, ⟨359, true, (5207/40000)⟩, ⟨59, true, (79031/500000)⟩, ⟨127, true, (6341/40000)⟩, ⟨589, true, (107949/1000000)⟩, ⟨138, true, (35657/200000)⟩, ⟨389, true, (135091/1000000)⟩, ⟨358, true, (127307/1000000)⟩, ⟨29, true, (167/1250)⟩, ⟨145, true, (16049/40000)⟩, ⟨367, true, (30591/250000)⟩, ⟨237, false, (591711/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨37, false, (120233/200000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 36, 37, 40, 41, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 59, 62, 63, 65, 69, 70, 71, 72, 73, 75, 76, 79, 80, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [76, 43, 48, 10, 63, 33, 39], ⟨67, true, (241169/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [77, 44, 49, 11, 59, 33, 53], ⟨69, true, (284627/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,1, true⟩, [78, 45, 50, 12, 29, 25], ⟨126, true, (31451/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,7, true⟩, [79, 46, 51, 13, 29, 11], ⟨267, true, (192363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [80, 47, 52, 14, 80], ⟨356, false, (42807/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,1, true⟩, [81, 48, 53, 15, 30, 16, 64], ⟨146, false, (257951/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,1, false⟩, [81, 100, 3, 16, 81], ⟨126, false, (396263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [82, 101, 4, 17, 35, 25], ⟨356, true, (6937/31250)⟩⟩]
def state57 : List Endpoint := [⟨356, true, (6937/31250)⟩, ⟨126, false, (396263/1000000)⟩, ⟨146, false, (257951/500000)⟩, ⟨356, false, (42807/125000)⟩, ⟨267, true, (192363/1000000)⟩, ⟨126, true, (31451/125000)⟩, ⟨69, true, (284627/1000000)⟩, ⟨67, true, (241169/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [83, 102, 5, 18, 48, 21, 67], ⟨456, true, (3019/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [84, 103, 6, 19, 33, 105, 55], ⟨468, true, (188979/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [85, 104, 7, 20, 32, 67, 25], ⟨568, true, (150813/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [86, 105, 8, 21, 30, 67, 25], ⟨689, true, (58693/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, false⟩, [73, 72, 8, 22, 88, 20], ⟨256, false, (85011/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, false⟩, [74, 73, 9, 23, 87, 50], ⟨269, false, (369211/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,3, true⟩, [85, 100, 51, 67, 89, 88], ⟨237, false, (147611/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [83, 104, 105, 21, 112, 33], ⟨137, true, (21429/125000)⟩⟩]
def state58 : List Endpoint := [⟨137, true, (21429/125000)⟩, ⟨237, false, (147611/250000)⟩, ⟨269, false, (369211/1000000)⟩, ⟨256, false, (85011/250000)⟩, ⟨689, true, (58693/200000)⟩, ⟨568, true, (150813/500000)⟩, ⟨468, true, (188979/1000000)⟩, ⟨456, true, (3019/12500)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [84, 105, 106, 22, 60, 8, 110], ⟨367, true, (25199/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [85, 106, 107, 23, 112, 68, 86], ⟨379, false, (12489/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [86, 107, 108, 24, 60, 34], ⟨167, true, (65863/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [87, 108, 109, 25, 9, 8, 68], ⟨678, true, (20751/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [88, 109, 110, 26, 32, 74, 86], ⟨789, false, (10527/25000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,1, true⟩, [87, 56, 107, 62, 52, 50], ⟨17, true, (150033/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,1, true⟩, [88, 57, 108, 63, 43, 42], ⟨127, true, (160699/1000000)⟩⟩, ⟨.polynomial 113, [73, 25, 15], ⟨35, true, (320629/500000)⟩⟩]
def state59 : List Endpoint := [⟨35, true, (320629/500000)⟩, ⟨127, true, (160699/1000000)⟩, ⟨17, true, (150033/1000000)⟩, ⟨789, false, (10527/25000)⟩, ⟨678, true, (20751/100000)⟩, ⟨167, true, (65863/500000)⟩, ⟨379, false, (12489/31250)⟩, ⟨367, true, (25199/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 63, [74, 24, 118], ⟨13, true, (480929/1000000)⟩⟩, ⟨.polynomial 114, [75, 24, 8], ⟨37, true, (29903/62500)⟩⟩, ⟨.polynomial 64, [71, 127, 16], ⟨48, true, (436271/1000000)⟩⟩, ⟨.polynomial 65, [66, 5, 116], ⟨15, true, (423191/1000000)⟩⟩, ⟨.polynomial 66, [30, 129, 17], ⟨58, true, (87827/125000)⟩⟩, ⟨.polynomial 67, [29, 130, 78], ⟨18, true, (69779/125000)⟩⟩, ⟨.polynomial 0, [8, 130, 116], ⟨19, true, (336033/1000000)⟩⟩, ⟨.polynomial 68, [30, 132, 11], ⟨78, true, (541679/1000000)⟩⟩]
def state60 : List Endpoint := [⟨78, true, (541679/1000000)⟩, ⟨19, true, (336033/1000000)⟩, ⟨18, true, (69779/125000)⟩, ⟨58, true, (87827/125000)⟩, ⟨15, true, (423191/1000000)⟩, ⟨48, true, (436271/1000000)⟩, ⟨37, true, (29903/62500)⟩, ⟨13, true, (480929/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨78, true, (541679/1000000)⟩, ⟨19, true, (336033/1000000)⟩, ⟨18, true, (69779/125000)⟩, ⟨58, true, (87827/125000)⟩, ⟨15, true, (423191/1000000)⟩, ⟨48, true, (436271/1000000)⟩, ⟨37, true, (29903/62500)⟩, ⟨13, true, (480929/1000000)⟩, ⟨35, true, (320629/500000)⟩, ⟨127, true, (160699/1000000)⟩, ⟨789, false, (10527/25000)⟩, ⟨678, true, (20751/100000)⟩, ⟨167, true, (65863/500000)⟩, ⟨379, false, (12489/31250)⟩, ⟨367, true, (25199/200000)⟩, ⟨137, true, (21429/125000)⟩, ⟨237, false, (147611/250000)⟩, ⟨269, false, (369211/1000000)⟩, ⟨256, false, (85011/250000)⟩, ⟨689, true, (58693/200000)⟩, ⟨568, true, (150813/500000)⟩, ⟨468, true, (188979/1000000)⟩, ⟨456, true, (3019/12500)⟩, ⟨356, true, (6937/31250)⟩, ⟨126, false, (396263/1000000)⟩, ⟨146, false, (257951/500000)⟩, ⟨356, false, (42807/125000)⟩, ⟨267, true, (192363/1000000)⟩, ⟨126, true, (31451/125000)⟩, ⟨69, true, (284627/1000000)⟩, ⟨67, true, (241169/1000000)⟩, ⟨16, true, (55329/200000)⟩, ⟨567, true, (245641/1000000)⟩, ⟨56, true, (30799/100000)⟩, ⟨178, false, (275563/1000000)⟩, ⟨578, true, (326709/1000000)⟩, ⟨478, true, (232537/1000000)⟩, ⟨457, true, (225489/1000000)⟩, ⟨357, true, (167159/500000)⟩, ⟨257, true, (232221/1000000)⟩, ⟨78, false, (653117/1000000)⟩, ⟨236, true, (7329/50000)⟩, ⟨134, false, (23951/40000)⟩, ⟨345, true, (30291/200000)⟩, ⟨189, true, (20331/40000)⟩, ⟨149, true, (183221/500000)⟩, ⟨18, false, (183463/250000)⟩, ⟨34, true, (42737/100000)⟩, ⟨379, true, (11959/50000)⟩, ⟨279, true, (57239/500000)⟩, ⟨268, true, (113791/1000000)⟩, ⟨245, true, (74713/200000)⟩, ⟨178, true, (164343/1000000)⟩, ⟨346, true, (80897/500000)⟩, ⟨46, true, (38573/250000)⟩, ⟨269, true, (247987/1000000)⟩, ⟨256, true, (119903/500000)⟩, ⟨59, true, (79031/500000)⟩, ⟨138, true, (35657/200000)⟩, ⟨479, false, (16689/50000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨37, false, (120233/200000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 49, 62, 66, 68, 69, 70, 72, 73, 76, 77, 79, 80, 84, 87, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 69, [98, 29, 19], ⟨89, true, (167773/250000)⟩⟩, ⟨.polynomial 1, [42, 96, 54], ⟨234, true, (200687/500000)⟩⟩, ⟨.polynomial 127, [43, 58, 25], ⟨235, true, (60837/100000)⟩⟩, ⟨.polynomial 70, [44, 31, 94], ⟨123, true, (122797/250000)⟩⟩, ⟨.polynomial 71, [45, 31, 18], ⟨237, true, (232469/500000)⟩⟩, ⟨.polynomial 73, [100, 55, 26], ⟨248, true, (39577/100000)⟩⟩, ⟨.polynomial 74, [45, 15, 92], ⟨125, true, (3037/6250)⟩⟩, ⟨.polynomial 128, [63, 57, 27], ⟨258, true, (655223/1000000)⟩⟩]
def state61 : List Endpoint := [⟨258, true, (655223/1000000)⟩, ⟨125, true, (3037/6250)⟩, ⟨248, true, (39577/100000)⟩, ⟨237, true, (232469/500000)⟩, ⟨123, true, (122797/250000)⟩, ⟨235, true, (60837/100000)⟩, ⟨234, true, (200687/500000)⟩, ⟨89, true, (167773/250000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 75, [17, 57, 91], ⟨129, true, (368177/1000000)⟩⟩, ⟨.polynomial 149, [59, 64, 28], ⟨289, true, (655243/1000000)⟩⟩, ⟨.polynomial 76, [48, 25, 96], ⟨135, true, (479/800)⟩⟩, ⟨.polynomial 115, [26, 59, 94], ⟨139, true, (125903/250000)⟩⟩, ⟨.polynomial 2, [49, 99, 98], ⟨145, true, (411489/1000000)⟩⟩, ⟨.polynomial 77, [99, 45, 25], ⟨156, true, (470367/1000000)⟩⟩, ⟨.polynomial 78, [100, 49, 66], ⟨158, true, (146013/250000)⟩⟩, ⟨.polynomial 129, [115, 70, 114, 6, 39], ⟨29, true, (144609/1000000)⟩⟩]
def state62 : List Endpoint := [⟨29, true, (144609/1000000)⟩, ⟨158, true, (146013/250000)⟩, ⟨156, true, (470367/1000000)⟩, ⟨145, true, (411489/1000000)⟩, ⟨139, true, (125903/250000)⟩, ⟨135, true, (479/800)⟩, ⟨289, true, (655243/1000000)⟩, ⟨129, true, (368177/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 150, [14, 9, 12, 67, 89], ⟨124, true, (519353/1000000)⟩⟩, ⟨.polynomial 82, [60, 75, 110, 6, 59], ⟨358, true, (138091/1000000)⟩⟩, ⟨.polynomial 83, [111, 6, 110, 76, 60], ⟨389, true, (73383/500000)⟩⟩, ⟨.polynomial 84, [8, 109, 1, 110, 45], ⟨138, true, (100051/500000)⟩⟩, ⟨.polynomial 85, [18, 7, 3, 63, 62], ⟨245, true, (407197/1000000)⟩⟩, ⟨.polynomial 132, [24, 109, 78, 110, 101], ⟨589, true, (29001/250000)⟩⟩, ⟨.polynomial 9, [29, 67, 23, 116, 88], ⟨14, true, (235467/500000)⟩⟩, ⟨.polynomial 11, [6, 109, 16, 110, 88], ⟨127, true, (167711/1000000)⟩⟩]
def state63 : List Endpoint := [⟨127, true, (167711/1000000)⟩, ⟨14, true, (235467/500000)⟩, ⟨589, true, (29001/250000)⟩, ⟨245, true, (407197/1000000)⟩, ⟨138, true, (100051/500000)⟩, ⟨389, true, (73383/500000)⟩, ⟨358, true, (138091/1000000)⟩, ⟨124, true, (519353/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 12, [118, 110, 13, 111, 89], ⟨137, true, (86861/500000)⟩⟩, ⟨.polynomial 134, [85, 73, 122, 20, 86], ⟨279, true, (23851/200000)⟩⟩, ⟨.polynomial 89, [32, 110, 123, 64, 39], ⟨57, true, (94567/500000)⟩⟩, ⟨.polynomial 90, [33, 110, 124, 2, 89], ⟨379, true, (249889/1000000)⟩⟩, ⟨.polynomial 151, [1, 80, 28, 114, 90], ⟨578, true, (67123/200000)⟩⟩, ⟨.polynomial 152, [29, 113, 126, 0, 39], ⟨57, true, (193759/1000000)⟩⟩, ⟨.polynomial 14, [30, 113, 127, 82, 40], ⟨17, true, (38983/250000)⟩⟩, ⟨.polynomial 14, [31, 114, 128, 83, 93], ⟨789, true, (270523/1000000)⟩⟩]
def state64 : List Endpoint := [⟨789, true, (270523/1000000)⟩, ⟨17, true, (38983/250000)⟩, ⟨57, true, (193759/1000000)⟩, ⟨578, true, (67123/200000)⟩, ⟨379, true, (249889/1000000)⟩, ⟨57, true, (94567/500000)⟩, ⟨279, true, (23851/200000)⟩, ⟨137, true, (86861/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 117, [37, 17, 34, 121, 109], ⟨148, true, (351569/1000000)⟩⟩, ⟨.polynomial 135, [130, 11, 32, 117, 43], ⟨59, true, (86919/500000)⟩⟩, ⟨.polynomial 153, [8, 12, 24, 118, 44], ⟨259, true, (177571/1000000)⟩⟩, ⟨.polynomial 91, [127, 119, 7, 123, 94], ⟨359, true, (13377/100000)⟩⟩, ⟨.polynomial 136, [33, 134, 18, 135, 132, 69, 105], ⟨36, true, (5957/50000)⟩⟩, ⟨.polynomial 93, [82, 0, 25, 91, 129, 68, 79], ⟨69, true, (309047/1000000)⟩⟩, ⟨.polynomial 154, [25, 38, 5, 8, 127, 7, 102], ⟨47, true, (188261/500000)⟩⟩, ⟨.polynomial 137, [125, 38, 91, 5, 24, 136, 115], ⟨578, true, (169457/500000)⟩⟩]
def state65 : List Endpoint := [⟨578, true, (169457/500000)⟩, ⟨47, true, (188261/500000)⟩, ⟨69, true, (309047/1000000)⟩, ⟨36, true, (5957/50000)⟩, ⟨359, true, (13377/100000)⟩, ⟨259, true, (177571/1000000)⟩, ⟨59, true, (86919/500000)⟩, ⟨148, true, (351569/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨578, true, (169457/500000)⟩, ⟨47, true, (188261/500000)⟩, ⟨69, true, (309047/1000000)⟩, ⟨36, true, (5957/50000)⟩, ⟨359, true, (13377/100000)⟩, ⟨259, true, (177571/1000000)⟩, ⟨59, true, (86919/500000)⟩, ⟨789, true, (270523/1000000)⟩, ⟨17, true, (38983/250000)⟩, ⟨57, true, (193759/1000000)⟩, ⟨379, true, (249889/1000000)⟩, ⟨127, true, (167711/1000000)⟩, ⟨14, true, (235467/500000)⟩, ⟨589, true, (29001/250000)⟩, ⟨245, true, (407197/1000000)⟩, ⟨138, true, (100051/500000)⟩, ⟨389, true, (73383/500000)⟩, ⟨358, true, (138091/1000000)⟩, ⟨29, true, (144609/1000000)⟩, ⟨158, true, (146013/250000)⟩, ⟨156, true, (470367/1000000)⟩, ⟨145, true, (411489/1000000)⟩, ⟨139, true, (125903/250000)⟩, ⟨135, true, (479/800)⟩, ⟨258, true, (655223/1000000)⟩, ⟨125, true, (3037/6250)⟩, ⟨248, true, (39577/100000)⟩, ⟨237, true, (232469/500000)⟩, ⟨123, true, (122797/250000)⟩, ⟨234, true, (200687/500000)⟩, ⟨89, true, (167773/250000)⟩, ⟨78, true, (541679/1000000)⟩, ⟨19, true, (336033/1000000)⟩, ⟨18, true, (69779/125000)⟩, ⟨58, true, (87827/125000)⟩, ⟨15, true, (423191/1000000)⟩, ⟨48, true, (436271/1000000)⟩, ⟨13, true, (480929/1000000)⟩, ⟨35, true, (320629/500000)⟩, ⟨678, true, (20751/100000)⟩, ⟨367, true, (25199/200000)⟩, ⟨237, false, (147611/250000)⟩, ⟨269, false, (369211/1000000)⟩, ⟨256, false, (85011/250000)⟩, ⟨468, true, (188979/1000000)⟩, ⟨456, true, (3019/12500)⟩, ⟨126, false, (396263/1000000)⟩, ⟨146, false, (257951/500000)⟩, ⟨67, true, (241169/1000000)⟩, ⟨16, true, (55329/200000)⟩, ⟨178, false, (275563/1000000)⟩, ⟨478, true, (232537/1000000)⟩, ⟨357, true, (167159/500000)⟩, ⟨78, false, (653117/1000000)⟩, ⟨236, true, (7329/50000)⟩, ⟨134, false, (23951/40000)⟩, ⟨345, true, (30291/200000)⟩, ⟨189, true, (20331/40000)⟩, ⟨149, true, (183221/500000)⟩, ⟨18, false, (183463/250000)⟩, ⟨34, true, (42737/100000)⟩, ⟨268, true, (113791/1000000)⟩, ⟨256, true, (119903/500000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨37, false, (120233/200000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 51, 54, 56, 57, 58, 61, 62, 64, 65, 70, 71, 74, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 90, 96, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 155, [35, 26, 19, 103, 33, 14, 79], ⟨124, true, (140697/250000)⟩⟩, ⟨.polynomial 156, [32, 6, 8, 103, 99, 25, 78], ⟨257, true, (234951/1000000)⟩⟩, ⟨.polynomial 138, [95, 26, 94, 27, 17, 64, 77], ⟨168, true, (211447/1000000)⟩⟩, ⟨.polynomial 99, [26, 103, 38, 57, 40, 65, 87], ⟨126, true, (272983/1000000)⟩⟩, ⟨.polynomial 139, [13, 65, 4, 104, 35, 66, 83], ⟨267, true, (210291/1000000)⟩⟩, ⟨.polynomial 100, [60, 48, 26, 59, 28, 101, 1], ⟨345, false, (40117/125000)⟩⟩, ⟨.polynomial 100, [62, 2, 27, 60, 29, 102, 49], ⟨134, true, (462717/1000000)⟩⟩, ⟨.polynomial 100, [63, 3, 28, 61, 30, 103, 62], ⟨256, true, (262777/1000000)⟩⟩]
def state66 : List Endpoint := [⟨256, true, (262777/1000000)⟩, ⟨134, true, (462717/1000000)⟩, ⟨345, false, (40117/125000)⟩, ⟨267, true, (210291/1000000)⟩, ⟨126, true, (272983/1000000)⟩, ⟨168, true, (211447/1000000)⟩, ⟨257, true, (234951/1000000)⟩, ⟨124, true, (140697/250000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 101, [66, 62, 30, 104, 102, 4, 63], ⟨269, true, (272881/1000000)⟩⟩, ⟨.polynomial 101, [64, 51, 67, 63, 31, 105, 5], ⟨349, false, (441513/1000000)⟩⟩, ⟨.polynomial 140, [31, 71, 29, 106, 101, 6, 53], ⟨148, true, (372093/1000000)⟩⟩, ⟨.polynomial 157, [102, 2, 24, 107, 101, 72, 54], ⟨489, true, (68739/500000)⟩⟩, ⟨.polynomial 27, [115, 105, 108, 49, 112, 5, 86], ⟨46, true, (16211/100000)⟩⟩, ⟨.polynomial 158, [115, 106, 5, 50, 113, 36, 87], ⟨56, true, (78051/250000)⟩⟩, ⟨.polynomial 141, [15, 106, 65, 17, 50, 54, 67], ⟨346, true, (36039/200000)⟩⟩, ⟨.polynomial 142, [50, 107, 34, 18, 49, 108, 74], ⟨356, true, (59373/250000)⟩⟩]
def state67 : List Endpoint := [⟨356, true, (59373/250000)⟩, ⟨346, true, (36039/200000)⟩, ⟨56, true, (78051/250000)⟩, ⟨46, true, (16211/100000)⟩, ⟨489, true, (68739/500000)⟩, ⟨148, true, (372093/1000000)⟩, ⟨349, false, (441513/1000000)⟩, ⟨269, true, (272881/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 159, [73, 19, 46, 109, 48, 108, 75], ⟨369, true, (210149/1000000)⟩⟩, ⟨.polynomial 120, [46, 37, 73, 13, 31, 110, 92], ⟨146, true, (91929/250000)⟩⟩, ⟨.polynomial 102, [78, 106, 74, 26, 56, 107, 100], ⟨137, true, (178259/1000000)⟩⟩, ⟨.polynomial 103, [110, 27, 53, 108, 55, 107, 69], ⟨45, true, (436989/1000000)⟩⟩, ⟨.polynomial 103, [111, 28, 54, 109, 56, 108, 102], ⟨178, true, (174519/1000000)⟩⟩, ⟨.polynomial 37, [112, 32, 45, 110, 47, 109, 71], ⟨245, true, (411301/1000000)⟩⟩, ⟨.polynomial 144, [108, 55, 120, 41, 28, 1, 88], ⟨57, true, (24741/125000)⟩⟩, ⟨.polynomial 104, [127, 62, 50, 122, 86, 115, 87], ⟨268, true, (12243/100000)⟩⟩]
def state68 : List Endpoint := [⟨268, true, (12243/100000)⟩, ⟨57, true, (24741/125000)⟩, ⟨245, true, (411301/1000000)⟩, ⟨178, true, (174519/1000000)⟩, ⟨45, true, (436989/1000000)⟩, ⟨137, true, (178259/1000000)⟩, ⟨146, true, (91929/250000)⟩, ⟨369, true, (210149/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 121, [80, 21, 45, 116, 47, 68, 79], ⟨568, true, (153183/500000)⟩⟩, ⟨.polynomial 105, [83, 117, 47, 69, 119, 22, 80], ⟨689, true, (74289/250000)⟩⟩, ⟨.polynomial 122, [130, 111, 54, 124, 127, 36, 109], ⟨279, true, (12199/100000)⟩⟩, ⟨.polynomial 40, [65, 112, 50, 125, 64, 113, 107], ⟨379, true, (251701/1000000)⟩⟩, ⟨.polynomial 123, [8, 113, 49, 126, 40, 114, 108], ⟨479, true, (96487/500000)⟩⟩, ⟨.polynomial 42, [32, 16, 14], ⟨34, true, (92289/200000)⟩⟩, ⟨.polynomial 106, [33, 16, 14], ⟨35, true, (167209/250000)⟩⟩, ⟨.polynomial 43, [34, 80, 124], ⟨13, true, (97757/200000)⟩⟩]
def state69 : List Endpoint := [⟨13, true, (97757/200000)⟩, ⟨35, true, (167209/250000)⟩, ⟨34, true, (92289/200000)⟩, ⟨479, true, (96487/500000)⟩, ⟨379, true, (251701/1000000)⟩, ⟨279, true, (12199/100000)⟩, ⟨689, true, (74289/250000)⟩, ⟨568, true, (153183/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨13, true, (97757/200000)⟩, ⟨35, true, (167209/250000)⟩, ⟨34, true, (92289/200000)⟩, ⟨479, true, (96487/500000)⟩, ⟨379, true, (251701/1000000)⟩, ⟨279, true, (12199/100000)⟩, ⟨689, true, (74289/250000)⟩, ⟨568, true, (153183/500000)⟩, ⟨268, true, (12243/100000)⟩, ⟨57, true, (24741/125000)⟩, ⟨245, true, (411301/1000000)⟩, ⟨178, true, (174519/1000000)⟩, ⟨45, true, (436989/1000000)⟩, ⟨137, true, (178259/1000000)⟩, ⟨146, true, (91929/250000)⟩, ⟨369, true, (210149/1000000)⟩, ⟨356, true, (59373/250000)⟩, ⟨346, true, (36039/200000)⟩, ⟨56, true, (78051/250000)⟩, ⟨46, true, (16211/100000)⟩, ⟨489, true, (68739/500000)⟩, ⟨148, true, (372093/1000000)⟩, ⟨349, false, (441513/1000000)⟩, ⟨269, true, (272881/1000000)⟩, ⟨256, true, (262777/1000000)⟩, ⟨134, true, (462717/1000000)⟩, ⟨345, false, (40117/125000)⟩, ⟨267, true, (210291/1000000)⟩, ⟨126, true, (272983/1000000)⟩, ⟨168, true, (211447/1000000)⟩, ⟨257, true, (234951/1000000)⟩, ⟨124, true, (140697/250000)⟩, ⟨578, true, (169457/500000)⟩, ⟨69, true, (309047/1000000)⟩, ⟨36, true, (5957/50000)⟩, ⟨359, true, (13377/100000)⟩, ⟨259, true, (177571/1000000)⟩, ⟨59, true, (86919/500000)⟩, ⟨789, true, (270523/1000000)⟩, ⟨17, true, (38983/250000)⟩, ⟨127, true, (167711/1000000)⟩, ⟨589, true, (29001/250000)⟩, ⟨138, true, (100051/500000)⟩, ⟨389, true, (73383/500000)⟩, ⟨358, true, (138091/1000000)⟩, ⟨29, true, (144609/1000000)⟩, ⟨145, true, (411489/1000000)⟩, ⟨234, true, (200687/500000)⟩, ⟨678, true, (20751/100000)⟩, ⟨367, true, (25199/200000)⟩, ⟨237, false, (147611/250000)⟩, ⟨468, true, (188979/1000000)⟩, ⟨456, true, (3019/12500)⟩, ⟨126, false, (396263/1000000)⟩, ⟨146, false, (257951/500000)⟩, ⟨67, true, (241169/1000000)⟩, ⟨16, true, (55329/200000)⟩, ⟨357, true, (167159/500000)⟩, ⟨78, false, (653117/1000000)⟩, ⟨236, true, (7329/50000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 43, 45, 47, 48, 49, 50, 53, 61, 71, 72, 73, 76, 77, 78, 79, 80, 81, 84, 85, 86, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 107, [34, 55, 49], ⟨37, true, (15197/31250)⟩⟩, ⟨.polynomial 44, [35, 34, 16], ⟨39, true, (9974/15625)⟩⟩, ⟨.polynomial 108, [11, 41, 83], ⟨15, true, (22343/50000)⟩⟩, ⟨.polynomial 46, [21, 95, 10], ⟨58, true, (71157/100000)⟩⟩, ⟨.polynomial 109, [60, 96, 33], ⟨18, true, (145273/250000)⟩⟩, ⟨.polynomial 125, [66, 63, 16], ⟨18, false, (721313/1000000)⟩⟩, ⟨.polynomial 47, [45, 97, 84], ⟨19, true, (85483/250000)⟩⟩, ⟨.polynomial 160, [54, 78, 33], ⟨245, false, (162101/250000)⟩⟩]
def state70 : List Endpoint := [⟨245, false, (162101/250000)⟩, ⟨19, true, (85483/250000)⟩, ⟨18, false, (721313/1000000)⟩, ⟨18, true, (145273/250000)⟩, ⟨58, true, (71157/100000)⟩, ⟨15, true, (22343/50000)⟩, ⟨39, true, (9974/15625)⟩, ⟨37, true, (15197/31250)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 48, [67, 97, 25], ⟨234, true, (16791/40000)⟩⟩, ⟨.polynomial 161, [0, 78, 31], ⟨249, false, (37529/50000)⟩⟩, ⟨.polynomial 49, [69, 34, 26], ⟨235, true, (646849/1000000)⟩⟩, ⟨.polynomial 49, [82, 70, 35], ⟨356, false, (63897/200000)⟩⟩, ⟨.polynomial 50, [71, 40, 98], ⟨123, true, (512563/1000000)⟩⟩, ⟨.polynomial 126, [72, 40, 62], ⟨237, true, (241433/500000)⟩⟩, ⟨.polynomial 51, [73, 37, 29], ⟨239, true, (62961/100000)⟩⟩, ⟨.polynomial 145, [104, 68, 69], ⟨124, false, (163833/200000)⟩⟩]
def state71 : List Endpoint := [⟨124, false, (163833/200000)⟩, ⟨239, true, (62961/100000)⟩, ⟨237, true, (241433/500000)⟩, ⟨123, true, (512563/1000000)⟩, ⟨356, false, (63897/200000)⟩, ⟨235, true, (646849/1000000)⟩, ⟨249, false, (37529/50000)⟩, ⟨234, true, (16791/40000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 110, [105, 24, 67], ⟨248, true, (404409/1000000)⟩⟩, ⟨.polynomial 52, [47, 57, 98], ⟨125, true, (247831/500000)⟩⟩, ⟨.polynomial 53, [42, 26, 25], ⟨258, true, (691573/1000000)⟩⟩, ⟨.polynomial 55, [27, 42, 25], ⟨289, true, (692467/1000000)⟩⟩, ⟨.polynomial 111, [77, 33, 101], ⟨135, true, (605577/1000000)⟩⟩, ⟨.polynomial 56, [34, 25, 99], ⟨139, true, (6537/12500)⟩⟩, ⟨.polynomial 58, [104, 25, 100], ⟨149, true, (189487/500000)⟩⟩, ⟨.polynomial 59, [104, 55, 34], ⟨158, true, (606433/1000000)⟩⟩]
def state72 : List Endpoint := [⟨158, true, (606433/1000000)⟩, ⟨149, true, (189487/500000)⟩, ⟨139, true, (6537/12500)⟩, ⟨135, true, (605577/1000000)⟩, ⟨289, true, (692467/1000000)⟩, ⟨258, true, (691573/1000000)⟩, ⟨125, true, (247831/500000)⟩, ⟨248, true, (404409/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 60, [35, 102, 62], ⟨189, true, (269021/500000)⟩⟩, ⟨.polynomial 148, [77, 13], ⟨345, true, (41523/250000)⟩⟩, ⟨.polynomial 61, [72], ⟨134, false, (588511/1000000)⟩⟩, ⟨.polynomial 61, [52], ⟨145, false, (537283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [105, 114, 84, 62, 24, 72, 4], ⟨568, true, (309719/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [104, 0, 121, 47, 126, 18, 119], ⟨236, true, (152039/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,8, true⟩, [104, 108, 121, 69, 24, 103], ⟨78, false, (650397/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [105, 109, 122, 70, 126, 13, 67], ⟨257, true, (123147/500000)⟩⟩]
def state73 : List Endpoint := [⟨257, true, (123147/500000)⟩, ⟨78, false, (650397/1000000)⟩, ⟨236, true, (152039/1000000)⟩, ⟨568, true, (309719/1000000)⟩, ⟨145, false, (537283/1000000)⟩, ⟨134, false, (588511/1000000)⟩, ⟨345, true, (41523/250000)⟩, ⟨189, true, (269021/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [106, 110, 123, 71, 33, 11, 67], ⟨357, true, (88047/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,9, false⟩, [107, 111, 124, 72, 31, 11], ⟨379, true, (251917/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [108, 112, 125, 73, 46, 80, 117], ⟨457, true, (236709/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [109, 113, 126, 74, 31, 11, 76], ⟨578, true, (175793/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 1,8, true⟩, [110, 114, 127, 75, 31, 98], ⟨178, false, (52917/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [6, 85, 129, 92, 46, 112], ⟨56, false, (55129/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [110, 55, 127, 8, 133, 39, 50], ⟨56, true, (66047/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 7,9, true⟩, [111, 56, 128, 9, 44, 5, 42], ⟨679, true, (163113/1000000)⟩⟩]
def state74 : List Endpoint := [⟨679, true, (163113/1000000)⟩, ⟨56, true, (66047/200000)⟩, ⟨56, false, (55129/125000)⟩, ⟨178, false, (52917/200000)⟩, ⟨578, true, (175793/500000)⟩, ⟨457, true, (236709/1000000)⟩, ⟨379, true, (251917/1000000)⟩, ⟨357, true, (88047/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨679, true, (163113/1000000)⟩, ⟨56, true, (66047/200000)⟩, ⟨56, false, (55129/125000)⟩, ⟨178, false, (52917/200000)⟩, ⟨578, true, (175793/500000)⟩, ⟨457, true, (236709/1000000)⟩, ⟨379, true, (251917/1000000)⟩, ⟨357, true, (88047/250000)⟩, ⟨257, true, (123147/500000)⟩, ⟨78, false, (650397/1000000)⟩, ⟨236, true, (152039/1000000)⟩, ⟨145, false, (537283/1000000)⟩, ⟨134, false, (588511/1000000)⟩, ⟨345, true, (41523/250000)⟩, ⟨189, true, (269021/500000)⟩, ⟨158, true, (606433/1000000)⟩, ⟨149, true, (189487/500000)⟩, ⟨139, true, (6537/12500)⟩, ⟨135, true, (605577/1000000)⟩, ⟨289, true, (692467/1000000)⟩, ⟨258, true, (691573/1000000)⟩, ⟨125, true, (247831/500000)⟩, ⟨248, true, (404409/1000000)⟩, ⟨124, false, (163833/200000)⟩, ⟨239, true, (62961/100000)⟩, ⟨237, true, (241433/500000)⟩, ⟨123, true, (512563/1000000)⟩, ⟨235, true, (646849/1000000)⟩, ⟨249, false, (37529/50000)⟩, ⟨245, false, (162101/250000)⟩, ⟨19, true, (85483/250000)⟩, ⟨18, false, (721313/1000000)⟩, ⟨18, true, (145273/250000)⟩, ⟨15, true, (22343/50000)⟩, ⟨39, true, (9974/15625)⟩, ⟨37, true, (15197/31250)⟩, ⟨13, true, (97757/200000)⟩, ⟨34, true, (92289/200000)⟩, ⟨279, true, (12199/100000)⟩, ⟨268, true, (12243/100000)⟩, ⟨57, true, (24741/125000)⟩, ⟨245, true, (411301/1000000)⟩, ⟨178, true, (174519/1000000)⟩, ⟨45, true, (436989/1000000)⟩, ⟨146, true, (91929/250000)⟩, ⟨356, true, (59373/250000)⟩, ⟨346, true, (36039/200000)⟩, ⟨46, true, (16211/100000)⟩, ⟨489, true, (68739/500000)⟩, ⟨148, true, (372093/1000000)⟩, ⟨269, true, (272881/1000000)⟩, ⟨256, true, (262777/1000000)⟩, ⟨134, true, (462717/1000000)⟩, ⟨168, true, (211447/1000000)⟩, ⟨124, true, (140697/250000)⟩, ⟨36, true, (5957/50000)⟩, ⟨359, true, (13377/100000)⟩, ⟨59, true, (86919/500000)⟩, ⟨789, true, (270523/1000000)⟩, ⟨127, true, (167711/1000000)⟩, ⟨589, true, (29001/250000)⟩, ⟨138, true, (100051/500000)⟩, ⟨389, true, (73383/500000)⟩, ⟨358, true, (138091/1000000)⟩, ⟨29, true, (144609/1000000)⟩, ⟨145, true, (411489/1000000)⟩, ⟨367, true, (25199/200000)⟩, ⟨237, false, (147611/250000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (101427016373/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨248, false, (34768098531/62500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 37, 38, 39, 40, 42, 45, 48, 49, 50, 51, 52, 54, 56, 57, 59, 60, 61, 63, 64, 65, 69, 71, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 89, 90, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [79, 45, 51, 10, 101, 36, 33], ⟨16, true, (38689/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [80, 46, 52, 11, 69, 36, 41], ⟨67, true, (2143/8000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [81, 47, 53, 12, 66, 36, 59], ⟨69, true, (164357/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,1, true⟩, [82, 48, 54, 13, 29, 24], ⟨126, true, (72049/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,7, true⟩, [83, 49, 55, 14, 29, 12], ⟨267, true, (22547/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [84, 50, 56, 15, 84], ⟨356, false, (157013/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,9, true⟩, [85, 51, 57, 16, 83, 62], ⟨369, false, (143061/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,1, true⟩, [86, 52, 58, 17, 30, 19, 72], ⟨146, false, (479287/1000000)⟩⟩]
def state75 : List Endpoint := [⟨146, false, (479287/1000000)⟩, ⟨369, false, (143061/500000)⟩, ⟨356, false, (157013/500000)⟩, ⟨267, true, (22547/100000)⟩, ⟨126, true, (72049/250000)⟩, ⟨69, true, (164357/500000)⟩, ⟨67, true, (2143/8000)⟩, ⟨16, true, (38689/125000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 2,1, false⟩, [86, 101, 4, 18, 86], ⟨126, false, (97701/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [87, 102, 5, 19, 36, 27], ⟨356, true, (239411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,9, false⟩, [88, 103, 6, 20, 34, 27], ⟨369, true, (43427/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [89, 104, 7, 21, 52, 24, 76], ⟨456, true, (130317/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [90, 105, 8, 22, 34, 107, 61], ⟨468, true, (102641/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [91, 106, 9, 23, 33, 76, 28], ⟨568, true, (331031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, false⟩, [92, 107, 10, 24, 88, 86], ⟨169, false, (15843/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [93, 108, 11, 25, 34, 77, 29], ⟨689, true, (320141/1000000)⟩⟩]
def state76 : List Endpoint := [⟨689, true, (320141/1000000)⟩, ⟨169, false, (15843/31250)⟩, ⟨568, true, (331031/1000000)⟩, ⟨468, true, (102641/500000)⟩, ⟨456, true, (130317/500000)⟩, ⟨369, true, (43427/200000)⟩, ⟨356, true, (239411/1000000)⟩, ⟨126, false, (97701/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 2,5, false⟩, [83, 82, 11, 26, 95, 24], ⟨256, false, (161109/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,1, false⟩, [93, 4, 56, 113, 38, 82, 32], ⟨156, true, (475141/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [94, 5, 57, 114, 26, 23, 22], ⟨567, true, (259451/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,3, true⟩, [93, 104, 57, 78, 97, 96], ⟨237, false, (589211/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [31, 108, 109, 25, 123, 122, 121], ⟨27, true, (23987/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [32, 109, 110, 26, 75, 42], ⟨127, true, (18321/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [33, 110, 111, 27, 74, 40], ⟨137, true, (92457/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [34, 111, 112, 28, 69, 13, 116], ⟨367, true, (26687/200000)⟩⟩]
def state77 : List Endpoint := [⟨367, true, (26687/200000)⟩, ⟨137, true, (92457/500000)⟩, ⟨127, true, (18321/100000)⟩, ⟨27, true, (23987/200000)⟩, ⟨237, false, (589211/1000000)⟩, ⟨567, true, (259451/1000000)⟩, ⟨156, true, (475141/1000000)⟩, ⟨256, false, (161109/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [35, 112, 113, 29, 118, 80, 96], ⟨379, false, (12129/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [36, 113, 114, 30, 36], ⟨457, false, (351283/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [37, 114, 115, 31, 117, 97], ⟨578, false, (257209/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [38, 115, 116, 32, 71, 9], ⟨167, true, (36473/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [39, 116, 117, 33, 15, 14, 81], ⟨678, true, (57441/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [40, 117, 118, 34, 77, 89, 99], ⟨789, false, (50907/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,4, true⟩, [15, 30, 115, 2, 53, 126, 58], ⟨247, false, (632101/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,1, true⟩, [101, 89, 116, 73, 63, 61], ⟨17, true, (41201/250000)⟩⟩]
def state78 : List Endpoint := [⟨17, true, (41201/250000)⟩, ⟨247, false, (632101/1000000)⟩, ⟨789, false, (50907/125000)⟩, ⟨678, true, (57441/250000)⟩, ⟨167, true, (36473/250000)⟩, ⟨578, false, (257209/500000)⟩, ⟨457, false, (351283/1000000)⟩, ⟨379, false, (12129/31250)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨17, true, (41201/250000)⟩, ⟨247, false, (632101/1000000)⟩, ⟨789, false, (50907/125000)⟩, ⟨678, true, (57441/250000)⟩, ⟨167, true, (36473/250000)⟩, ⟨578, false, (257209/500000)⟩, ⟨457, false, (351283/1000000)⟩, ⟨379, false, (12129/31250)⟩, ⟨367, true, (26687/200000)⟩, ⟨137, true, (92457/500000)⟩, ⟨127, true, (18321/100000)⟩, ⟨27, true, (23987/200000)⟩, ⟨237, false, (589211/1000000)⟩, ⟨567, true, (259451/1000000)⟩, ⟨256, false, (161109/500000)⟩, ⟨689, true, (320141/1000000)⟩, ⟨568, true, (331031/1000000)⟩, ⟨468, true, (102641/500000)⟩, ⟨456, true, (130317/500000)⟩, ⟨369, true, (43427/200000)⟩, ⟨356, true, (239411/1000000)⟩, ⟨126, false, (97701/250000)⟩, ⟨146, false, (479287/1000000)⟩, ⟨369, false, (143061/500000)⟩, ⟨356, false, (157013/500000)⟩, ⟨267, true, (22547/100000)⟩, ⟨126, true, (72049/250000)⟩, ⟨69, true, (164357/500000)⟩, ⟨67, true, (2143/8000)⟩, ⟨16, true, (38689/125000)⟩, ⟨56, true, (66047/200000)⟩, ⟨56, false, (55129/125000)⟩, ⟨178, false, (52917/200000)⟩, ⟨578, true, (175793/500000)⟩, ⟨457, true, (236709/1000000)⟩, ⟨379, true, (251917/1000000)⟩, ⟨357, true, (88047/250000)⟩, ⟨257, true, (123147/500000)⟩, ⟨78, false, (650397/1000000)⟩, ⟨236, true, (152039/1000000)⟩, ⟨145, false, (537283/1000000)⟩, ⟨134, false, (588511/1000000)⟩, ⟨345, true, (41523/250000)⟩, ⟨189, true, (269021/500000)⟩, ⟨149, true, (189487/500000)⟩, ⟨124, false, (163833/200000)⟩, ⟨245, false, (162101/250000)⟩, ⟨18, false, (721313/1000000)⟩, ⟨34, true, (92289/200000)⟩, ⟨279, true, (12199/100000)⟩, ⟨268, true, (12243/100000)⟩, ⟨57, true, (24741/125000)⟩, ⟨245, true, (411301/1000000)⟩, ⟨178, true, (174519/1000000)⟩, ⟨45, true, (436989/1000000)⟩, ⟨346, true, (36039/200000)⟩, ⟨46, true, (16211/100000)⟩, ⟨269, true, (272881/1000000)⟩, ⟨256, true, (262777/1000000)⟩, ⟨168, true, (211447/1000000)⟩, ⟨36, true, (5957/50000)⟩, ⟨59, true, (86919/500000)⟩, ⟨789, true, (270523/1000000)⟩, ⟨138, true, (100051/500000)⟩, ⟨17, false, (48543/200000)⟩, ⟨289, false, (218787/250000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 55, 61, 63, 69, 70, 71, 72, 73, 74, 75, 78, 79, 82, 83, 85, 87, 89, 90, 93, 101, 105, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 136] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 63, [60, 29, 83], ⟨13, true, (130413/250000)⟩⟩, ⟨.polynomial 114, [61, 29, 9], ⟨37, true, (10409/20000)⟩⟩, ⟨.polynomial 162, [62, 29, 21], ⟨39, true, (664989/1000000)⟩⟩, ⟨.polynomial 64, [59, 92, 20], ⟨48, true, (57549/125000)⟩⟩, ⟨.polynomial 65, [55, 4, 82], ⟨15, true, (113933/250000)⟩⟩, ⟨.polynomial 66, [35, 94, 21], ⟨58, true, (377133/500000)⟩⟩, ⟨.polynomial 67, [35, 95, 65], ⟨18, true, (613959/1000000)⟩⟩, ⟨.polynomial 0, [7, 95, 82], ⟨19, true, (87701/250000)⟩⟩]
def state79 : List Endpoint := [⟨19, true, (87701/250000)⟩, ⟨18, true, (613959/1000000)⟩, ⟨58, true, (377133/500000)⟩, ⟨15, true, (113933/250000)⟩, ⟨48, true, (57549/125000)⟩, ⟨39, true, (664989/1000000)⟩, ⟨37, true, (10409/20000)⟩, ⟨13, true, (130413/250000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 68, [36, 97, 11], ⟨78, true, (590639/1000000)⟩⟩, ⟨.polynomial 68, [47, 98, 12], ⟨67, false, (327633/1000000)⟩⟩, ⟨.polynomial 69, [99, 37, 25], ⟨89, true, (148371/200000)⟩⟩, ⟨.polynomial 1, [50, 97, 66], ⟨234, true, (212617/500000)⟩⟩, ⟨.polynomial 127, [51, 70, 32], ⟨235, true, (654227/1000000)⟩⟩, ⟨.polynomial 70, [52, 39, 96], ⟨123, true, (106647/200000)⟩⟩, ⟨.polynomial 71, [53, 39, 22], ⟨237, true, (15967/31250)⟩⟩, ⟨.polynomial 71, [27, 54, 23], ⟨267, false, (303737/1000000)⟩⟩]
def state80 : List Endpoint := [⟨267, false, (303737/1000000)⟩, ⟨237, true, (15967/31250)⟩, ⟨123, true, (106647/200000)⟩, ⟨235, true, (654227/1000000)⟩, ⟨234, true, (212617/500000)⟩, ⟨89, true, (148371/200000)⟩, ⟨67, false, (327633/1000000)⟩, ⟨78, true, (590639/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 72, [55, 73, 35], ⟨239, true, (128411/200000)⟩⟩, ⟨.polynomial 73, [103, 67, 34], ⟨248, true, (52589/125000)⟩⟩, ⟨.polynomial 74, [55, 28, 96], ⟨125, true, (65313/125000)⟩⟩, ⟨.polynomial 128, [77, 69, 35], ⟨258, true, (358119/500000)⟩⟩, ⟨.polynomial 75, [30, 69, 95], ⟨129, true, (1991/5000)⟩⟩, ⟨.polynomial 163, [46, 71, 24], ⟨278, true, (9026/15625)⟩⟩, ⟨.polynomial 149, [72, 79, 37], ⟨289, true, (178863/250000)⟩⟩, ⟨.polynomial 76, [59, 32, 101], ⟨135, true, (315051/500000)⟩⟩]
def state81 : List Endpoint := [⟨135, true, (315051/500000)⟩, ⟨289, true, (178863/250000)⟩, ⟨278, true, (9026/15625)⟩, ⟨129, true, (1991/5000)⟩, ⟨258, true, (358119/500000)⟩, ⟨125, true, (65313/125000)⟩, ⟨248, true, (52589/125000)⟩, ⟨239, true, (128411/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 115, [33, 59, 99], ⟨139, true, (529831/1000000)⟩⟩, ⟨.polynomial 2, [59, 104, 103], ⟨145, true, (422709/1000000)⟩⟩, ⟨.polynomial 77, [104, 39, 30], ⟨156, true, (498343/1000000)⟩⟩, ⟨.polynomial 78, [105, 60, 80], ⟨158, true, (123821/200000)⟩⟩, ⟨.polynomial 164, [118, 79, 39, 58, 18], ⟨25, true, (17707/100000)⟩⟩, ⟨.polynomial 165, [83, 22, 25, 24, 101], ⟨14, true, (548017/1000000)⟩⟩, ⟨.polynomial 166, [24, 118, 91, 21, 100], ⟨57, true, (198091/1000000)⟩⟩, ⟨.polynomial 167, [123, 11, 2, 118, 100], ⟨28, true, (22797/200000)⟩⟩]
def state82 : List Endpoint := [⟨28, true, (22797/200000)⟩, ⟨57, true, (198091/1000000)⟩, ⟨14, true, (548017/1000000)⟩, ⟨25, true, (17707/100000)⟩, ⟨158, true, (123821/200000)⟩, ⟨156, true, (498343/1000000)⟩, ⟨145, true, (422709/1000000)⟩, ⟨139, true, (529831/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 168, [3, 118, 122, 84, 46], ⟨24, true, (84909/500000)⟩⟩, ⟨.polynomial 169, [124, 91, 123, 14, 54], ⟨25, true, (93437/500000)⟩⟩, ⟨.polynomial 150, [22, 15, 20, 86, 103], ⟨124, true, (151441/250000)⟩⟩, ⟨.polynomial 170, [74, 72, 20, 93, 104], ⟨267, true, (235593/1000000)⟩⟩, ⟨.polynomial 171, [24, 12, 22, 78, 105], ⟨134, true, (489141/1000000)⟩⟩, ⟨.polynomial 171, [106, 78, 23, 79, 25], ⟨135, false, (40021/50000)⟩⟩, ⟨.polynomial 172, [25, 121, 77, 14, 106], ⟨356, true, (49271/200000)⟩⟩, ⟨.polynomial 173, [80, 63, 81, 122, 15], ⟨346, false, (16799/62500)⟩⟩]
def state83 : List Endpoint := [⟨346, false, (16799/62500)⟩, ⟨356, true, (49271/200000)⟩, ⟨135, false, (40021/50000)⟩, ⟨134, true, (489141/1000000)⟩, ⟨267, true, (235593/1000000)⟩, ⟨124, true, (151441/250000)⟩, ⟨25, true, (93437/500000)⟩, ⟨24, true, (84909/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 82, [82, 103, 125, 16, 81], ⟨358, true, (78023/500000)⟩⟩, ⟨.polynomial 5, [4, 123, 126, 124, 1], ⟨138, true, (100711/500000)⟩⟩, ⟨.polynomial 83, [127, 17, 126, 0, 83], ⟨389, true, (4063/25000)⟩⟩, ⟨.polynomial 84, [19, 125, 2, 126, 67], ⟨138, true, (11641/50000)⟩⟩, ⟨.polynomial 174, [80, 126, 3, 52, 68], ⟨378, true, (10663/62500)⟩⟩, ⟨.polynomial 175, [93, 19, 15, 87, 86], ⟨45, true, (97221/200000)⟩⟩, ⟨.polynomial 85, [34, 20, 11, 88, 87], ⟨245, true, (476393/1000000)⟩⟩, ⟨.polynomial 86, [0, 123, 84, 127, 53], ⟨259, true, (95663/500000)⟩⟩]
def state84 : List Endpoint := [⟨259, true, (95663/500000)⟩, ⟨245, true, (476393/1000000)⟩, ⟨45, true, (97221/200000)⟩, ⟨378, true, (10663/62500)⟩, ⟨138, true, (11641/50000)⟩, ⟨389, true, (4063/25000)⟩, ⟨138, true, (100711/500000)⟩, ⟨358, true, (78023/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨259, true, (95663/500000)⟩, ⟨245, true, (476393/1000000)⟩, ⟨45, true, (97221/200000)⟩, ⟨378, true, (10663/62500)⟩, ⟨138, true, (11641/50000)⟩, ⟨389, true, (4063/25000)⟩, ⟨358, true, (78023/500000)⟩, ⟨356, true, (49271/200000)⟩, ⟨135, false, (40021/50000)⟩, ⟨134, true, (489141/1000000)⟩, ⟨267, true, (235593/1000000)⟩, ⟨124, true, (151441/250000)⟩, ⟨25, true, (93437/500000)⟩, ⟨24, true, (84909/500000)⟩, ⟨28, true, (22797/200000)⟩, ⟨57, true, (198091/1000000)⟩, ⟨158, true, (123821/200000)⟩, ⟨156, true, (498343/1000000)⟩, ⟨145, true, (422709/1000000)⟩, ⟨139, true, (529831/1000000)⟩, ⟨135, true, (315051/500000)⟩, ⟨289, true, (178863/250000)⟩, ⟨278, true, (9026/15625)⟩, ⟨129, true, (1991/5000)⟩, ⟨258, true, (358119/500000)⟩, ⟨125, true, (65313/125000)⟩, ⟨248, true, (52589/125000)⟩, ⟨239, true, (128411/200000)⟩, ⟨267, false, (303737/1000000)⟩, ⟨237, true, (15967/31250)⟩, ⟨123, true, (106647/200000)⟩, ⟨235, true, (654227/1000000)⟩, ⟨234, true, (212617/500000)⟩, ⟨89, true, (148371/200000)⟩, ⟨67, false, (327633/1000000)⟩, ⟨78, true, (590639/1000000)⟩, ⟨19, true, (87701/250000)⟩, ⟨18, true, (613959/1000000)⟩, ⟨58, true, (377133/500000)⟩, ⟨15, true, (113933/250000)⟩, ⟨48, true, (57549/125000)⟩, ⟨39, true, (664989/1000000)⟩, ⟨37, true, (10409/20000)⟩, ⟨13, true, (130413/250000)⟩, ⟨247, false, (632101/1000000)⟩, ⟨789, false, (50907/125000)⟩, ⟨678, true, (57441/250000)⟩, ⟨578, false, (257209/500000)⟩, ⟨379, false, (12129/31250)⟩, ⟨27, true, (23987/200000)⟩, ⟨256, false, (161109/500000)⟩, ⟨568, true, (331031/1000000)⟩, ⟨456, true, (130317/500000)⟩, ⟨126, false, (97701/250000)⟩, ⟨146, false, (479287/1000000)⟩, ⟨369, false, (143061/500000)⟩, ⟨356, false, (157013/500000)⟩, ⟨16, true, (38689/125000)⟩, ⟨56, true, (66047/200000)⟩, ⟨56, false, (55129/125000)⟩, ⟨178, false, (52917/200000)⟩, ⟨78, false, (650397/1000000)⟩, ⟨236, true, (152039/1000000)⟩, ⟨145, false, (537283/1000000)⟩, ⟨134, false, (588511/1000000)⟩, ⟨345, true, (41523/250000)⟩, ⟨189, true, (269021/500000)⟩, ⟨149, true, (189487/500000)⟩, ⟨124, false, (163833/200000)⟩, ⟨245, false, (162101/250000)⟩, ⟨18, false, (721313/1000000)⟩, ⟨178, true, (174519/1000000)⟩, ⟨256, true, (262777/1000000)⟩, ⟨789, true, (270523/1000000)⟩, ⟨17, false, (48543/200000)⟩, ⟨289, false, (218787/250000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 55, 59, 62, 64, 66, 69, 70, 71, 72, 77, 78, 79, 80, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 101, 106, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 176, [24, 90, 0, 91, 69], ⟨589, true, (130171/1000000)⟩⟩, ⟨.polynomial 11, [12, 89, 26, 90, 64], ⟨127, true, (39059/200000)⟩⟩, ⟨.polynomial 12, [11, 90, 22, 91, 65], ⟨137, true, (193733/1000000)⟩⟩, ⟨.polynomial 177, [102, 55, 61, 98, 53], ⟨46, true, (170539/1000000)⟩⟩, ⟨.polynomial 178, [103, 50, 102, 14, 38], ⟨268, true, (132093/1000000)⟩⟩, ⟨.polynomial 179, [1, 22, 62, 57, 59], ⟨56, true, (34563/100000)⟩⟩, ⟨.polynomial 180, [68, 58, 101, 13, 56], ⟨346, true, (48521/250000)⟩⟩, ⟨.polynomial 181, [69, 24, 79, 100, 63], ⟨126, true, (3191/10000)⟩⟩]
def state85 : List Endpoint := [⟨126, true, (3191/10000)⟩, ⟨346, true, (48521/250000)⟩, ⟨56, true, (34563/100000)⟩, ⟨268, true, (132093/1000000)⟩, ⟨46, true, (170539/1000000)⟩, ⟨137, true, (193733/1000000)⟩, ⟨127, true, (39059/200000)⟩, ⟨589, true, (130171/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 181, [70, 25, 80, 101, 61], ⟨356, true, (256409/1000000)⟩⟩, ⟨.polynomial 182, [104, 26, 1, 61, 63], ⟨256, true, (135111/500000)⟩⟩, ⟨.polynomial 183, [103, 61, 102, 27, 66], ⟨168, true, (122811/500000)⟩⟩, ⟨.polynomial 184, [60, 84, 108, 33, 72], ⟨279, true, (26497/200000)⟩⟩, ⟨.polynomial 185, [54, 100, 27, 9, 86], ⟨357, true, (89383/250000)⟩⟩, ⟨.polynomial 89, [55, 99, 110, 0, 61], ⟨57, true, (105187/500000)⟩⟩, ⟨.polynomial 151, [0, 85, 49, 102, 61], ⟨17, true, (3563/20000)⟩⟩, ⟨.polynomial 151, [1, 86, 50, 103, 89], ⟨578, true, (377577/1000000)⟩⟩]
def state86 : List Endpoint := [⟨578, true, (377577/1000000)⟩, ⟨17, true, (3563/20000)⟩, ⟨57, true, (105187/500000)⟩, ⟨357, true, (89383/250000)⟩, ⟨279, true, (26497/200000)⟩, ⟨168, true, (122811/500000)⟩, ⟨256, true, (135111/500000)⟩, ⟨356, true, (256409/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 152, [51, 102, 113, 0, 61], ⟨57, true, (221099/1000000)⟩⟩, ⟨.polynomial 14, [52, 102, 114, 88, 91], ⟨789, true, (146591/500000)⟩⟩, ⟨.polynomial 186, [32, 24, 56, 114, 94], ⟨38, true, (106833/1000000)⟩⟩, ⟨.polynomial 117, [59, 35, 56, 110, 101], ⟨148, true, (78431/200000)⟩⟩, ⟨.polynomial 187, [60, 4, 55, 111, 102], ⟨478, true, (65553/250000)⟩⟩, ⟨.polynomial 188, [61, 20, 54, 112, 103], ⟨489, true, (147773/1000000)⟩⟩, ⟨.polynomial 189, [62, 11, 120, 2, 92], ⟨468, true, (103667/500000)⟩⟩, ⟨.polynomial 135, [120, 22, 56, 109, 68], ⟨59, true, (199133/1000000)⟩⟩]
def state87 : List Endpoint := [⟨59, true, (199133/1000000)⟩, ⟨468, true, (103667/500000)⟩, ⟨489, true, (147773/1000000)⟩, ⟨478, true, (65553/250000)⟩, ⟨148, true, (78431/200000)⟩, ⟨38, true, (106833/1000000)⟩, ⟨789, true, (146591/500000)⟩, ⟨57, true, (221099/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 153, [12, 23, 45, 110, 69], ⟨259, true, (8229/40000)⟩⟩, ⟨.polynomial 190, [16, 125, 15, 68, 87, 64, 104], ⟨16, true, (32119/100000)⟩⟩, ⟨.polynomial 136, [57, 124, 32, 125, 122, 20, 102], ⟨36, true, (130603/1000000)⟩⟩, ⟨.polynomial 191, [92, 1, 45, 0, 47, 23, 86], ⟨134, true, (97957/200000)⟩⟩, ⟨.polynomial 192, [46, 126, 44, 24, 119, 2, 87], ⟨148, true, (396261/1000000)⟩⟩, ⟨.polynomial 193, [94, 14, 47, 71, 1, 12, 37], ⟨47, true, (223557/500000)⟩⟩, ⟨.polynomial 194, [1, 72, 34, 0, 124, 15, 91], ⟨134, true, (251307/500000)⟩⟩, ⟨.polynomial 195, [95, 113, 96, 68, 49, 12, 71], ⟨135, false, (397817/500000)⟩⟩]
def state88 : List Endpoint := [⟨135, false, (397817/500000)⟩, ⟨134, true, (251307/500000)⟩, ⟨47, true, (223557/500000)⟩, ⟨148, true, (396261/1000000)⟩, ⟨134, true, (97957/200000)⟩, ⟨36, true, (130603/1000000)⟩, ⟨16, true, (32119/100000)⟩, ⟨259, true, (8229/40000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨135, false, (397817/500000)⟩, ⟨134, true, (251307/500000)⟩, ⟨47, true, (223557/500000)⟩, ⟨36, true, (130603/1000000)⟩, ⟨16, true, (32119/100000)⟩, ⟨259, true, (8229/40000)⟩, ⟨59, true, (199133/1000000)⟩, ⟨468, true, (103667/500000)⟩, ⟨489, true, (147773/1000000)⟩, ⟨478, true, (65553/250000)⟩, ⟨38, true, (106833/1000000)⟩, ⟨789, true, (146591/500000)⟩, ⟨57, true, (221099/1000000)⟩, ⟨578, true, (377577/1000000)⟩, ⟨17, true, (3563/20000)⟩, ⟨256, true, (135111/500000)⟩, ⟨346, true, (48521/250000)⟩, ⟨268, true, (132093/1000000)⟩, ⟨137, true, (193733/1000000)⟩, ⟨127, true, (39059/200000)⟩, ⟨589, true, (130171/1000000)⟩, ⟨245, true, (476393/1000000)⟩, ⟨45, true, (97221/200000)⟩, ⟨378, true, (10663/62500)⟩, ⟨138, true, (11641/50000)⟩, ⟨389, true, (4063/25000)⟩, ⟨358, true, (78023/500000)⟩, ⟨25, true, (93437/500000)⟩, ⟨24, true, (84909/500000)⟩, ⟨28, true, (22797/200000)⟩, ⟨158, true, (123821/200000)⟩, ⟨156, true, (498343/1000000)⟩, ⟨145, true, (422709/1000000)⟩, ⟨139, true, (529831/1000000)⟩, ⟨135, true, (315051/500000)⟩, ⟨129, true, (1991/5000)⟩, ⟨258, true, (358119/500000)⟩, ⟨248, true, (52589/125000)⟩, ⟨239, true, (128411/200000)⟩, ⟨267, false, (303737/1000000)⟩, ⟨237, true, (15967/31250)⟩, ⟨123, true, (106647/200000)⟩, ⟨235, true, (654227/1000000)⟩, ⟨234, true, (212617/500000)⟩, ⟨67, false, (327633/1000000)⟩, ⟨78, true, (590639/1000000)⟩, ⟨19, true, (87701/250000)⟩, ⟨18, true, (613959/1000000)⟩, ⟨15, true, (113933/250000)⟩, ⟨48, true, (57549/125000)⟩, ⟨39, true, (664989/1000000)⟩, ⟨37, true, (10409/20000)⟩, ⟨13, true, (130413/250000)⟩, ⟨247, false, (632101/1000000)⟩, ⟨789, false, (50907/125000)⟩, ⟨678, true, (57441/250000)⟩, ⟨256, false, (161109/500000)⟩, ⟨146, false, (479287/1000000)⟩, ⟨369, false, (143061/500000)⟩, ⟨356, false, (157013/500000)⟩, ⟨178, false, (52917/200000)⟩, ⟨78, false, (650397/1000000)⟩, ⟨236, true, (152039/1000000)⟩, ⟨134, false, (588511/1000000)⟩, ⟨345, true, (41523/250000)⟩, ⟨189, true, (269021/500000)⟩, ⟨149, true, (189487/500000)⟩, ⟨124, false, (163833/200000)⟩, ⟨18, false, (721313/1000000)⟩, ⟨178, true, (174519/1000000)⟩, ⟨289, false, (218787/250000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 22, 25, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 44, 45, 46, 48, 49, 50, 51, 52, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 82, 86, 87, 88, 92, 93, 94, 96, 97, 98, 99, 100, 102, 103, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 196, [64, 46, 32, 50, 1, 6, 0], ⟨49, true, (276163/500000)⟩⟩, ⟨.polynomial 197, [35, 91, 83, 51, 19, 7, 77], ⟨357, true, (23183/62500)⟩⟩, ⟨.polynomial 198, [34, 92, 84, 1, 85, 8, 78], ⟨457, true, (254709/1000000)⟩⟩, ⟨.polynomial 199, [15, 40, 16, 31, 48, 24, 80], ⟨247, true, (251317/500000)⟩⟩, ⟨.polynomial 200, [59, 32, 49, 93, 95, 0, 48], ⟨248, true, (21471/50000)⟩⟩, ⟨.polynomial 201, [52, 10, 70, 32, 51, 41, 80], ⟨125, true, (27401/50000)⟩⟩, ⟨.polynomial 156, [51, 11, 17, 33, 96, 42, 81], ⟨257, true, (34803/125000)⟩⟩, ⟨.polynomial 202, [70, 78, 31, 28, 95, 1, 49], ⟨148, false, (246489/500000)⟩⟩]
def state89 : List Endpoint := [⟨148, false, (246489/500000)⟩, ⟨257, true, (34803/125000)⟩, ⟨125, true, (27401/50000)⟩, ⟨248, true, (21471/50000)⟩, ⟨247, true, (251317/500000)⟩, ⟨457, true, (254709/1000000)⟩, ⟨357, true, (23183/62500)⟩, ⟨49, true, (276163/500000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 203, [17, 50, 31, 29, 96, 1, 79], ⟨347, true, (16931/50000)⟩⟩, ⟨.polynomial 204, [97, 14, 17, 51, 34, 30, 80], ⟨349, true, (58691/250000)⟩⟩, ⟨.polynomial 119, [1, 102, 12, 72, 61, 99, 49], ⟨34, true, (486843/1000000)⟩⟩, ⟨.polynomial 205, [59, 28, 41, 103, 58, 26, 88], ⟨126, true, (8129/25000)⟩⟩, ⟨.polynomial 139, [24, 29, 25, 104, 57, 27, 89], ⟨267, true, (128333/500000)⟩⟩, ⟨.polynomial 100, [76, 69, 77, 1, 45, 75, 102], ⟨135, false, (767249/1000000)⟩⟩, ⟨.polynomial 100, [78, 2, 46, 76, 48, 103, 70], ⟨134, true, (548927/1000000)⟩⟩, ⟨.polynomial 100, [79, 3, 47, 77, 49, 104, 78], ⟨256, true, (60109/200000)⟩⟩]
def state90 : List Endpoint := [⟨256, true, (60109/200000)⟩, ⟨134, true, (548927/1000000)⟩, ⟨135, false, (767249/1000000)⟩, ⟨267, true, (128333/500000)⟩, ⟨126, true, (8129/25000)⟩, ⟨34, true, (486843/1000000)⟩, ⟨349, true, (58691/250000)⟩, ⟨347, true, (16931/50000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 206, [80, 3, 13, 78, 14, 105, 72], ⟨347, true, (71909/200000)⟩⟩, ⟨.polynomial 101, [83, 79, 50, 106, 7, 5, 80], ⟨269, true, (311343/1000000)⟩⟩, ⟨.polynomial 140, [50, 35, 48, 107, 103, 6, 74], ⟨148, true, (445827/1000000)⟩⟩, ⟨.polynomial 207, [16, 36, 32, 108, 104, 6, 75], ⟨478, true, (11499/40000)⟩⟩, ⟨.polynomial 157, [105, 2, 40, 109, 104, 37, 76], ⟨489, true, (165557/1000000)⟩⟩, ⟨.polynomial 208, [86, 110, 0, 9, 87, 38, 13], ⟨269, true, (62449/200000)⟩⟩, ⟨.polynomial 209, [86, 41, 54, 62, 7, 15, 75], ⟨135, true, (63479/100000)⟩⟩, ⟨.polynomial 209, [87, 42, 55, 63, 8, 16, 9], ⟨247, true, (261487/500000)⟩⟩]
def state91 : List Endpoint := [⟨247, true, (261487/500000)⟩, ⟨135, true, (63479/100000)⟩, ⟨269, true, (62449/200000)⟩, ⟨489, true, (165557/1000000)⟩, ⟨478, true, (11499/40000)⟩, ⟨148, true, (445827/1000000)⟩, ⟨269, true, (311343/1000000)⟩, ⟨347, true, (71909/200000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 210, [5, 64, 48, 0, 112, 43, 87], ⟨278, true, (31241/50000)⟩⟩, ⟨.polynomial 211, [57, 0, 6, 18, 110, 44, 78], ⟨158, true, (160737/250000)⟩⟩, ⟨.polynomial 212, [90, 61, 58, 64, 11, 31, 12], ⟨249, true, (587121/1000000)⟩⟩, ⟨.polynomial 213, [8, 65, 51, 0, 115, 62, 90], ⟨289, true, (156317/200000)⟩⟩, ⟨.polynomial 214, [115, 0, 114, 63, 52, 6, 100], ⟨168, true, (250283/1000000)⟩⟩, ⟨.polynomial 215, [0, 2, 36, 64, 10, 7, 99], ⟨146, true, (105329/250000)⟩⟩, ⟨.polynomial 216, [107, 93, 78, 118, 77, 94, 4], ⟨34, false, (574043/1000000)⟩⟩, ⟨.polynomial 216, [79, 119, 5, 20, 78, 95, 94], ⟨58, true, (777167/1000000)⟩⟩]
def state92 : List Endpoint := [⟨58, true, (777167/1000000)⟩, ⟨34, false, (574043/1000000)⟩, ⟨146, true, (105329/250000)⟩, ⟨168, true, (250283/1000000)⟩, ⟨289, true, (156317/200000)⟩, ⟨249, true, (587121/1000000)⟩, ⟨158, true, (160737/250000)⟩, ⟨278, true, (31241/50000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨58, true, (777167/1000000)⟩, ⟨34, false, (574043/1000000)⟩, ⟨146, true, (105329/250000)⟩, ⟨168, true, (250283/1000000)⟩, ⟨158, true, (160737/250000)⟩, ⟨278, true, (31241/50000)⟩, ⟨135, true, (63479/100000)⟩, ⟨489, true, (165557/1000000)⟩, ⟨478, true, (11499/40000)⟩, ⟨148, true, (445827/1000000)⟩, ⟨347, true, (71909/200000)⟩, ⟨256, true, (60109/200000)⟩, ⟨134, true, (548927/1000000)⟩, ⟨135, false, (767249/1000000)⟩, ⟨126, true, (8129/25000)⟩, ⟨34, true, (486843/1000000)⟩, ⟨125, true, (27401/50000)⟩, ⟨248, true, (21471/50000)⟩, ⟨457, true, (254709/1000000)⟩, ⟨49, true, (276163/500000)⟩, ⟨36, true, (130603/1000000)⟩, ⟨16, true, (32119/100000)⟩, ⟨59, true, (199133/1000000)⟩, ⟨38, true, (106833/1000000)⟩, ⟨57, true, (221099/1000000)⟩, ⟨17, true, (3563/20000)⟩, ⟨346, true, (48521/250000)⟩, ⟨137, true, (193733/1000000)⟩, ⟨245, true, (476393/1000000)⟩, ⟨45, true, (97221/200000)⟩, ⟨378, true, (10663/62500)⟩, ⟨138, true, (11641/50000)⟩, ⟨389, true, (4063/25000)⟩, ⟨358, true, (78023/500000)⟩, ⟨25, true, (93437/500000)⟩, ⟨24, true, (84909/500000)⟩, ⟨28, true, (22797/200000)⟩, ⟨156, true, (498343/1000000)⟩, ⟨145, true, (422709/1000000)⟩, ⟨139, true, (529831/1000000)⟩, ⟨123, true, (106647/200000)⟩, ⟨234, true, (212617/500000)⟩, ⟨19, true, (87701/250000)⟩, ⟨15, true, (113933/250000)⟩, ⟨48, true, (57549/125000)⟩, ⟨37, true, (10409/20000)⟩, ⟨13, true, (130413/250000)⟩, ⟨789, false, (50907/125000)⟩, ⟨146, false, (479287/1000000)⟩, ⟨369, false, (143061/500000)⟩, ⟨356, false, (157013/500000)⟩, ⟨178, false, (52917/200000)⟩, ⟨78, false, (650397/1000000)⟩, ⟨236, true, (152039/1000000)⟩, ⟨134, false, (588511/1000000)⟩, ⟨345, true, (41523/250000)⟩, ⟨189, true, (269021/500000)⟩, ⟨149, true, (189487/500000)⟩, ⟨124, false, (163833/200000)⟩, ⟨18, false, (721313/1000000)⟩, ⟨178, true, (174519/1000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 6, 7, 9, 11, 12, 13, 15, 16, 17, 18, 20, 21, 26, 27, 29, 31, 35, 36, 38, 42, 44, 46, 48, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 73, 75, 78, 80, 81, 83, 84, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 27, [35, 75, 77, 46, 80, 12, 62], ⟨46, true, (181423/1000000)⟩⟩, ⟨.polynomial 217, [30, 28, 19, 47, 25, 13, 14], ⟨47, true, (56763/125000)⟩⟩, ⟨.polynomial 28, [1, 33, 81, 14, 46, 77, 69], ⟨468, true, (6689/31250)⟩⟩, ⟨.polynomial 218, [55, 57, 1, 34, 11, 49, 47], ⟨137, false, (11041/40000)⟩⟩, ⟨.polynomial 219, [68, 58, 11, 50, 23, 35, 48], ⟨139, false, (648321/1000000)⟩⟩, ⟨.polynomial 219, [49, 44, 12, 51, 24, 36, 59], ⟨89, true, (38987/50000)⟩⟩, ⟨.polynomial 30, [74, 52, 84, 12, 28, 33, 1], ⟨57, true, (112697/500000)⟩⟩, ⟨.polynomial 220, [35, 38, 80, 47, 24, 13, 61], ⟨258, true, (367959/500000)⟩⟩]
def state93 : List Endpoint := [⟨258, true, (367959/500000)⟩, ⟨57, true, (112697/500000)⟩, ⟨89, true, (38987/50000)⟩, ⟨139, false, (648321/1000000)⟩, ⟨137, false, (11041/40000)⟩, ⟨468, true, (6689/31250)⟩, ⟨47, true, (56763/125000)⟩, ⟨46, true, (181423/1000000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 220, [69, 62, 36, 39, 81, 48, 25], ⟨135, false, (37713/50000)⟩⟩, ⟨.polynomial 221, [38, 84, 47, 29, 52, 35, 59], ⟨14, true, (601431/1000000)⟩⟩, ⟨.polynomial 222, [0, 84, 19, 30, 54, 85, 69], ⟨346, true, (1741/8000)⟩⟩, ⟨.polynomial 31, [68, 31, 53, 0, 30, 86, 60], ⟨14, true, (309667/500000)⟩⟩, ⟨.polynomial 142, [55, 86, 16, 32, 12, 87, 62], ⟨18, true, (39533/62500)⟩⟩, ⟨.polynomial 159, [69, 33, 7, 88, 55, 87, 72], ⟨369, true, (121591/500000)⟩⟩, ⟨.polynomial 223, [42, 89, 52, 67, 30, 3, 64], ⟨124, true, (725531/1000000)⟩⟩, ⟨.polynomial 223, [43, 90, 53, 68, 31, 4, 73], ⟨356, true, (278131/1000000)⟩⟩]
def state94 : List Endpoint := [⟨356, true, (278131/1000000)⟩, ⟨124, true, (725531/1000000)⟩, ⟨369, true, (121591/500000)⟩, ⟨18, true, (39533/62500)⟩, ⟨14, true, (309667/500000)⟩, ⟨346, true, (1741/8000)⟩, ⟨14, true, (601431/1000000)⟩, ⟨135, false, (37713/50000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 224, [32, 90, 20, 69, 8, 91, 66], ⟨128, true, (691533/1000000)⟩⟩, ⟨.polynomial 225, [38, 90, 20, 46, 96, 55, 76], ⟨456, true, (264581/1000000)⟩⟩, ⟨.polynomial 226, [63, 27, 48, 6, 41, 89, 72], ⟨78, true, (590693/1000000)⟩⟩, ⟨.polynomial 227, [3, 28, 93, 57, 52, 21, 73], ⟨568, true, (38921/100000)⟩⟩, ⟨.polynomial 228, [94, 77, 52, 22, 6, 29, 74], ⟨689, true, (180229/500000)⟩⟩, ⟨.polynomial 229, [27, 20, 64, 10, 67, 3, 69], ⟨35, true, (367591/500000)⟩⟩, ⟨.polynomial 230, [86, 70, 78, 21, 64, 19, 9], ⟨469, false, (194019/500000)⟩⟩, ⟨.polynomial 231, [29, 100, 39, 12, 63, 5, 71], ⟨235, true, (666369/1000000)⟩⟩]
def state95 : List Endpoint := [⟨235, true, (666369/1000000)⟩, ⟨469, false, (194019/500000)⟩, ⟨35, true, (367591/500000)⟩, ⟨689, true, (180229/500000)⟩, ⟨568, true, (38921/100000)⟩, ⟨78, true, (590693/1000000)⟩, ⟨456, true, (264581/1000000)⟩, ⟨128, true, (691533/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨235, true, (666369/1000000)⟩, ⟨469, false, (194019/500000)⟩, ⟨35, true, (367591/500000)⟩, ⟨689, true, (180229/500000)⟩, ⟨568, true, (38921/100000)⟩, ⟨78, true, (590693/1000000)⟩, ⟨456, true, (264581/1000000)⟩, ⟨128, true, (691533/1000000)⟩, ⟨356, true, (278131/1000000)⟩, ⟨124, true, (725531/1000000)⟩, ⟨346, true, (1741/8000)⟩, ⟨135, false, (37713/50000)⟩, ⟨57, true, (112697/500000)⟩, ⟨89, true, (38987/50000)⟩, ⟨137, false, (11041/40000)⟩, ⟨468, true, (6689/31250)⟩, ⟨46, true, (181423/1000000)⟩, ⟨34, false, (574043/1000000)⟩, ⟨168, true, (250283/1000000)⟩, ⟨158, true, (160737/250000)⟩, ⟨278, true, (31241/50000)⟩, ⟨489, true, (165557/1000000)⟩, ⟨478, true, (11499/40000)⟩, ⟨148, true, (445827/1000000)⟩, ⟨347, true, (71909/200000)⟩, ⟨256, true, (60109/200000)⟩, ⟨134, true, (548927/1000000)⟩, ⟨126, true, (8129/25000)⟩, ⟨34, true, (486843/1000000)⟩, ⟨125, true, (27401/50000)⟩, ⟨248, true, (21471/50000)⟩, ⟨457, true, (254709/1000000)⟩, ⟨36, true, (130603/1000000)⟩, ⟨16, true, (32119/100000)⟩, ⟨17, true, (3563/20000)⟩, ⟨378, true, (10663/62500)⟩, ⟨138, true, (11641/50000)⟩, ⟨358, true, (78023/500000)⟩, ⟨25, true, (93437/500000)⟩, ⟨24, true, (84909/500000)⟩, ⟨28, true, (22797/200000)⟩, ⟨156, true, (498343/1000000)⟩, ⟨145, true, (422709/1000000)⟩, ⟨123, true, (106647/200000)⟩, ⟨234, true, (212617/500000)⟩, ⟨15, true, (113933/250000)⟩, ⟨37, true, (10409/20000)⟩, ⟨13, true, (130413/250000)⟩, ⟨789, false, (50907/125000)⟩, ⟨146, false, (479287/1000000)⟩, ⟨178, false, (52917/200000)⟩, ⟨78, false, (650397/1000000)⟩, ⟨236, true, (152039/1000000)⟩, ⟨134, false, (588511/1000000)⟩, ⟨345, true, (41523/250000)⟩, ⟨149, true, (189487/500000)⟩, ⟨178, true, (174519/1000000)⟩, ⟨258, false, (823092321429/1000000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 17, 18, 20, 21, 23, 25, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 44, 45, 49, 54, 55, 57, 58, 59, 60, 61, 62, 64, 65, 67, 69, 70, 71, 72, 75, 76, 77, 78, 79, 81, 84, 85, 87, 89, 90, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 232, [57, 49, 29, 15, 19, 69, 7], ⟨456, false, (39297/125000)⟩⟩, ⟨.polynomial 233, [3, 64, 46, 25, 48, 32, 12], ⟨47, true, (484047/1000000)⟩⟩, ⟨.polynomial 234, [10, 32, 27, 70, 54, 67, 60], ⟨468, true, (221619/1000000)⟩⟩, ⟨.polynomial 235, [44, 24, 21, 67, 7, 58, 4], ⟨158, true, (326361/500000)⟩⟩, ⟨.polynomial 236, [9, 65, 17, 66, 74, 0, 52], ⟨15, true, (231001/500000)⟩⟩, ⟨.polynomial 237, [2, 66, 8, 47, 26, 46, 6], ⟨158, true, (329199/500000)⟩⟩, ⟨.polynomial 238, [29, 14, 42, 12, 74, 47, 59], ⟨568, true, (9853/25000)⟩⟩, ⟨.polynomial 239, [35, 69, 33, 19, 54, 38, 67], ⟨357, true, (101321/250000)⟩⟩]
def state96 : List Endpoint := [⟨357, true, (101321/250000)⟩, ⟨568, true, (9853/25000)⟩, ⟨158, true, (329199/500000)⟩, ⟨15, true, (231001/500000)⟩, ⟨158, true, (326361/500000)⟩, ⟨468, true, (221619/1000000)⟩, ⟨47, true, (484047/1000000)⟩, ⟨456, false, (39297/125000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 240, [18, 20, 24, 0, 40, 39, 25], ⟨567, true, (135743/500000)⟩⟩, ⟨.polynomial 241, [27, 40, 6, 71, 32, 0, 58], ⟨578, true, (6696/15625)⟩⟩, ⟨.polynomial 242, [38, 0, 8, 47, 56, 75, 69], ⟨347, true, (381197/1000000)⟩⟩, ⟨.polynomial 243, [64, 68, 20, 48, 54, 76, 5], ⟨234, false, (244223/500000)⟩⟩, ⟨.polynomial 244, [61, 69, 39, 77, 81, 6, 5], ⟨124, false, (768869/1000000)⟩⟩, ⟨.polynomial 244, [62, 70, 40, 78, 82, 7, 22], ⟨568, false, (208831/500000)⟩⟩, ⟨.polynomial 244, [23, 7, 41, 79, 83, 8, 63], ⟨258, true, (157491/200000)⟩⟩, ⟨.polynomial 245, [72, 64, 80, 42, 45, 56, 33], ⟨245, false, (600357/1000000)⟩⟩]
def state97 : List Endpoint := [⟨245, false, (600357/1000000)⟩, ⟨258, true, (157491/200000)⟩, ⟨568, false, (208831/500000)⟩, ⟨124, false, (768869/1000000)⟩, ⟨234, false, (244223/500000)⟩, ⟨347, true, (381197/1000000)⟩, ⟨578, true, (6696/15625)⟩, ⟨567, true, (135743/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨245, false, (600357/1000000)⟩, ⟨258, true, (157491/200000)⟩, ⟨568, false, (208831/500000)⟩, ⟨124, false, (768869/1000000)⟩, ⟨234, false, (244223/500000)⟩, ⟨347, true, (381197/1000000)⟩, ⟨578, true, (6696/15625)⟩, ⟨568, true, (9853/25000)⟩, ⟨15, true, (231001/500000)⟩, ⟨468, true, (221619/1000000)⟩, ⟨456, false, (39297/125000)⟩, ⟨235, true, (666369/1000000)⟩, ⟨35, true, (367591/500000)⟩, ⟨356, true, (278131/1000000)⟩, ⟨346, true, (1741/8000)⟩, ⟨137, false, (11041/40000)⟩, ⟨168, true, (250283/1000000)⟩, ⟨278, true, (31241/50000)⟩, ⟨478, true, (11499/40000)⟩, ⟨34, true, (486843/1000000)⟩, ⟨36, true, (130603/1000000)⟩, ⟨16, true, (32119/100000)⟩, ⟨17, true, (3563/20000)⟩, ⟨378, true, (10663/62500)⟩, ⟨358, true, (78023/500000)⟩, ⟨25, true, (93437/500000)⟩, ⟨24, true, (84909/500000)⟩, ⟨28, true, (22797/200000)⟩, ⟨145, true, (422709/1000000)⟩, ⟨234, true, (212617/500000)⟩, ⟨13, true, (130413/250000)⟩, ⟨146, false, (479287/1000000)⟩, ⟨178, false, (52917/200000)⟩, ⟨78, false, (650397/1000000)⟩, ⟨236, true, (152039/1000000)⟩, ⟨134, false, (588511/1000000)⟩, ⟨345, true, (41523/250000)⟩, ⟨178, true, (174519/1000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 9, 11, 13, 15, 16, 18, 24, 26, 30, 34, 36, 38, 44, 48, 49, 50, 51, 53, 54, 55, 56, 58, 60, 63, 65, 66, 67, 68, 69, 70, 72, 75, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 246, [25, 37, 1, 22, 27, 39, 38], ⟨127, true, (210329/1000000)⟩⟩, ⟨.polynomial 102, [20, 40, 37, 23, 13, 41, 16], ⟨45, true, (518929/1000000)⟩⟩, ⟨.polynomial 143, [31, 41, 38, 1, 13, 42, 2], ⟨137, true, (113643/500000)⟩⟩, ⟨.polynomial 247, [17, 2, 48, 0, 37, 43, 7], ⟨167, true, (82967/500000)⟩⟩, ⟨.polynomial 248, [40, 0, 17, 44, 18, 43, 14], ⟨137, true, (234323/1000000)⟩⟩, ⟨.polynomial 249, [46, 0, 29, 45, 49, 44, 37], ⟨345, true, (169901/1000000)⟩⟩, ⟨.polynomial 250, [13, 46, 15, 45, 47, 2, 16], ⟨178, true, (231237/1000000)⟩⟩, ⟨.polynomial 251, [5, 23, 35, 53, 15, 16, 9], ⟨14, true, (650237/1000000)⟩⟩]
def state98 : List Endpoint := [⟨14, true, (650237/1000000)⟩, ⟨178, true, (231237/1000000)⟩, ⟨345, true, (169901/1000000)⟩, ⟨137, true, (234323/1000000)⟩, ⟨167, true, (82967/500000)⟩, ⟨137, true, (113643/500000)⟩, ⟨45, true, (518929/1000000)⟩, ⟨127, true, (210329/1000000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 121, [43, 10, 2, 24, 36, 50, 17], ⟨135, false, (184961/250000)⟩⟩, ⟨.polynomial 252, [49, 51, 4, 18, 14, 25, 44], ⟨678, true, (66263/250000)⟩⟩, ⟨.polynomial 253, [36, 3, 2, 27, 58, 28, 13], ⟨78, true, (307129/500000)⟩⟩, ⟨.polynomial 253, [14, 44, 37, 4, 59, 29, 3], ⟨278, false, (20861/31250)⟩⟩, ⟨.polynomial 254, [38, 2, 57, 1, 59, 30, 0], ⟨46, true, (193051/1000000)⟩⟩, ⟨.polynomial 255, [25, 6, 21, 36, 43, 19, 4], ⟨78, true, (159619/250000)⟩⟩, ⟨.polynomial 255, [5, 47, 26, 7, 22, 37, 20], ⟨13, false, (542231/1000000)⟩⟩, ⟨.polynomial 256, [58, 1, 36, 38, 35, 8, 0], ⟨678, true, (266263/1000000)⟩⟩]
def state99 : List Endpoint := [⟨678, true, (266263/1000000)⟩, ⟨13, false, (542231/1000000)⟩, ⟨78, true, (159619/250000)⟩, ⟨46, true, (193051/1000000)⟩, ⟨278, false, (20861/31250)⟩, ⟨78, true, (307129/500000)⟩, ⟨678, true, (66263/250000)⟩, ⟨135, false, (184961/250000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨678, true, (266263/1000000)⟩, ⟨46, true, (193051/1000000)⟩, ⟨14, true, (650237/1000000)⟩, ⟨178, true, (231237/1000000)⟩, ⟨346, true, (1741/8000)⟩, ⟨478, true, (11499/40000)⟩, ⟨16, true, (32119/100000)⟩, ⟨378, true, (10663/62500)⟩, ⟨146, false, (479287/1000000)⟩, ⟨78, false, (650397/1000000)⟩, ⟨134, false, (588511/1000000)⟩, ⟨136, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 3, 8, 9, 30, 34, 37, 39, 47, 49, 51, 59] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 257, [8, 9, 6, 5, 1, 3, 2], ⟨678, false, (16797/62500)⟩⟩, ⟨.polynomial 257, [3, 1, 7, 6, 2, 4, 10], ⟨146, true, (476799/1000000)⟩⟩, ⟨.polynomial 258, [0, 9, 13, 7, 6, 5, 1], ⟨134, true, (117881/200000)⟩⟩]
def state100 : List Endpoint := [⟨134, true, (117881/200000)⟩, ⟨146, true, (476799/1000000)⟩, ⟨678, false, (16797/62500)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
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
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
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
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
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
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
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
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  exact false_of_endpoints (index := areaIndex (3,4,1))
    (l := 0) (u := 13) (low := (117881/200000)) (high := (588511/1000000))
    hstate100 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmmmm
