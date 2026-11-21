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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpmpmpmpm

/-! The scalar contradiction of the HA/RE route BoundsRmpmpmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpmpmpmpmm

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-14769574059/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-4705166951/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-31691559901/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((13743276737/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-20743472139/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-29851457223/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-30904298903/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-34267/500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5080001261/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((7462235929/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-81662787111/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((21604665753/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: tb12
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨234, false, (326384895403/500000000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨18, false, (375741/500000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨48, false, (747923/1000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨34, false, (204189837073/250000000000)⟩, ⟨25, false, (2518349557/3906250000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (9975411033/50000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (10975667751/100000000000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨34, true, (42474466371/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (43633812181/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (27655694959/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((27655694959/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (20539229381/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((20539229381/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (679720162033/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((679720162033/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (748433/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((748433/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (234741/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((234741/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (412129299979/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((412129299979/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (436926443219/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((436926443219/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (234741/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((234741/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (876251/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((876251/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (822120187053/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((822120187053/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (825706290829/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((825706290829/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (102729155909/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((102729155909/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (655368276673/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((655368276673/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (875300577309/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((875300577309/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (748433/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((748433/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (655433463853/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((655433463853/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (748433/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((748433/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (326384895403/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((326384895403/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (875741/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((875741/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (375741/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((375741/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (875741/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((875741/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (163857268431/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((163857268431/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (747923/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((747923/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (375741/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((375741/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (82525533629/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((82525533629/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (163857268431/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((163857268431/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (436091/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((436091/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (204189837073/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((204189837073/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (2518349557/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((2518349557/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (9975411033/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-9975411033/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (10975667751/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-10975667751/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (63073556781/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-63073556781/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (265259/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-265259/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (33298589937/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-33298589937/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (346690546751/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-346690546751/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (6748576593/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-6748576593/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (265259/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-265259/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (42474466371/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-42474466371/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (43633812181/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-43633812181/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,5,7,9⟩
def clause : Clause := [[(-1,[58, 789]), (1,[78, 589]), (-1,[89, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,3,5,9⟩
def clause : Clause := [[(-1,[238, 589]), (1,[258, 389]), (-1,[289, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 2 3 4 5 7
def clause : Clause := [[(1,[345, 27]), (-1,[457, 23]), (-1,[357, 24]), (-1,[347, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 5 7 8 9
def clause : Clause := [[(-1,[578, 249]), (-1,[789, 245]), (-1,[589, 247]), (1,[579, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 4 0 2 5 8
def clause : Clause := [[(-1,[25, 348]), (1,[258, 34]), (-1,[58, 234]), (-1,[28, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (-1,[258, 46]), (1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 8 0 4 7 9
def clause : Clause := [[(-1,[47, 589]), (1,[479, 58]), (-1,[79, 458]), (-1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := earSupportTerms (0,2,3,4,5) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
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
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 1 5 6 8 9
def clause : Clause := [[(-1,[568, 139]), (1,[689, 135]), (-1,[589, 136]), (-1,[569, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 5 8 2 4 7 9
def clause : Clause := [[(-1,[247, 589]), (1,[479, 258]), (-1,[279, 458]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (-1,[235, 46]), (1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 4 2 7 8 9
def clause : Clause := [[(1,[278, 349]), (-1,[789, 234]), (-1,[289, 347]), (-1,[279, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by simpa [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.2
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 2 3 4 5 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [77, 74, 41], ⟨45, true, (73939/250000)⟩⟩, ⟨.polynomial 1, [35, 33, 31], ⟨158, true, (96377/250000)⟩⟩, ⟨.polynomial 2, [88, 75, 86, 80, 28], ⟨28, true, (83/800)⟩⟩, ⟨.polynomial 3, [84, 77, 83, 80, 27], ⟨36, true, (122597/1000000)⟩⟩, ⟨.polynomial 4, [81, 77, 80, 78, 28], ⟨68, true, (68531/500000)⟩⟩, ⟨.polynomial 5, [86, 52, 85, 55, 12], ⟨37, true, (172401/1000000)⟩⟩, ⟨.polynomial 6, [72, 54, 71, 58, 12], ⟨235, true, (258459/1000000)⟩⟩, ⟨.polynomial 7, [73, 54, 0, 57, 14], ⟨237, true, (21293/200000)⟩⟩]
def state0 : List Endpoint := [⟨237, true, (21293/200000)⟩, ⟨235, true, (258459/1000000)⟩, ⟨37, true, (172401/1000000)⟩, ⟨68, true, (68531/500000)⟩, ⟨36, true, (122597/1000000)⟩, ⟨28, true, (83/800)⟩, ⟨158, true, (96377/250000)⟩, ⟨45, true, (73939/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 55, 58, 56, 15], ⟨137, true, (52657/250000)⟩⟩, ⟨.polynomial 9, [75, 51, 72, 61, 15], ⟨245, true, (26581/125000)⟩⟩, ⟨.polynomial 10, [73, 60, 72, 61, 27], ⟨147, true, (76411/500000)⟩⟩, ⟨.polynomial 11, [90, 44, 81, 59, 32], ⟨139, true, (114863/1000000)⟩⟩, ⟨.polynomial 12, [83, 45, 82, 10, 33], ⟨189, true, (5893/62500)⟩⟩, ⟨.polynomial 13, [76, 58, 70, 64, 28], ⟨146, true, (152201/1000000)⟩⟩, ⟨.polynomial 14, [74, 59, 71, 62, 29], ⟨156, true, (124467/1000000)⟩⟩, ⟨.polynomial 15, [12, 61, 88, 79, 25], ⟨38, true, (56611/500000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (56611/500000)⟩, ⟨156, true, (124467/1000000)⟩, ⟨146, true, (152201/1000000)⟩, ⟨189, true, (5893/62500)⟩, ⟨139, true, (114863/1000000)⟩, ⟨147, true, (76411/500000)⟩, ⟨245, true, (26581/125000)⟩, ⟨137, true, (52657/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [89, 45, 83, 48, 16], ⟨78, true, (130879/1000000)⟩⟩, ⟨.polynomial 17, [81, 48, 70, 63, 27], ⟨389, true, (1964/15625)⟩⟩, ⟨.polynomial 18, [58, 104, 65, 103, 68, 102, 25], ⟨27, true, (108263/1000000)⟩⟩, ⟨.polynomial 19, [84, 96, 64, 104, 76, 100, 42], ⟨236, true, (98179/1000000)⟩⟩, ⟨.polynomial 20, [68, 15, 5, 4, 65, 93, 39], ⟨356, true, (201399/1000000)⟩⟩, ⟨.polynomial 21, [53, 82, 50, 11, 52, 83, 33], ⟨579, true, (54679/500000)⟩⟩, ⟨.polynomial 22, [74, 78, 64, 14, 70, 84, 28], ⟨257, true, (160907/1000000)⟩⟩, ⟨.polynomial 23, [71, 77, 68, 81, 2, 78, 37], ⟨156, true, (7851/62500)⟩⟩]
def state2 : List Endpoint := [⟨156, true, (7851/62500)⟩, ⟨257, true, (160907/1000000)⟩, ⟨579, true, (54679/500000)⟩, ⟨356, true, (201399/1000000)⟩, ⟨236, true, (98179/1000000)⟩, ⟨27, true, (108263/1000000)⟩, ⟨389, true, (1964/15625)⟩, ⟨78, true, (130879/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [108, 73, 97, 90, 21, 76, 51], ⟨258, true, (152137/500000)⟩⟩, ⟨.polynomial 25, [110, 70, 102, 90, 107, 76, 50], ⟨246, true, (139949/1000000)⟩⟩, ⟨.polynomial 26, [25, 71, 100, 77, 103, 74, 51], ⟨456, true, (96419/500000)⟩⟩, ⟨.polynomial 27, [1, 15, 81, 78, 88, 72, 42], ⟨469, true, (139709/1000000)⟩⟩, ⟨.polynomial 28, [87, 16, 82, 76, 86, 73, 43], ⟨569, true, (131161/1000000)⟩⟩, ⟨.polynomial 29, [113, 65, 4, 106, 26, 2, 49], ⟨246, true, (36011/250000)⟩⟩, ⟨.polynomial 30, [114, 65, 103, 92, 27, 70, 40], ⟨47, true, (4851/40000)⟩⟩, ⟨.polynomial 31, [0, 62, 99, 70, 106, 63, 51], ⟨479, true, (97893/1000000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (97893/1000000)⟩, ⟨47, true, (4851/40000)⟩, ⟨246, true, (36011/250000)⟩, ⟨569, true, (131161/1000000)⟩, ⟨469, true, (139709/1000000)⟩, ⟨456, true, (96419/500000)⟩, ⟨246, true, (139949/1000000)⟩, ⟨258, true, (152137/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [78, 104, 105, 77, 16, 8, 58], ⟨168, true, (15007/125000)⟩⟩, ⟨.polynomial 33, [79, 102, 106, 77, 17, 4, 59], ⟨689, true, (15097/125000)⟩⟩, ⟨.polynomial 34, [100, 64, 97, 77, 99, 69, 40], ⟨278, true, (58421/500000)⟩⟩, ⟨.polynomial 35, [115, 64, 81, 103, 19, 13, 55], ⟨379, true, (159363/1000000)⟩⟩, ⟨.polynomial 36, [30, 5, 86], ⟨34, true, (96669/250000)⟩⟩, ⟨.polynomial 37, [33, 106, 81], ⟨39, true, (308597/1000000)⟩⟩, ⟨.polynomial 38, [115, 112, 11], ⟨45, true, (189419/500000)⟩⟩, ⟨.polynomial 39, [8, 22, 74], ⟨48, true, (172577/500000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (172577/500000)⟩, ⟨45, true, (189419/500000)⟩, ⟨39, true, (308597/1000000)⟩, ⟨34, true, (96669/250000)⟩, ⟨379, true, (159363/1000000)⟩, ⟨278, true, (58421/500000)⟩, ⟨689, true, (15097/125000)⟩, ⟨168, true, (15007/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [112, 35, 7], ⟨18, true, (175059/500000)⟩⟩, ⟨.polynomial 41, [36, 110, 7], ⟨89, true, (175419/500000)⟩⟩, ⟨.polynomial 42, [34, 104, 92], ⟨234, true, (58493/200000)⟩⟩, ⟨.polynomial 43, [23, 97, 87], ⟨239, true, (284179/1000000)⟩⟩, ⟨.polynomial 44, [14, 98, 16], ⟨249, true, (376753/1000000)⟩⟩, ⟨.polynomial 45, [107, 10, 80], ⟨248, true, (151421/500000)⟩⟩, ⟨.polynomial 46, [105, 100, 17], ⟨259, true, (317161/1000000)⟩⟩, ⟨.polynomial 47, [24, 12, 79], ⟨258, true, (370749/1000000)⟩⟩]
def state5 : List Endpoint := [⟨258, true, (370749/1000000)⟩, ⟨259, true, (317161/1000000)⟩, ⟨248, true, (151421/500000)⟩, ⟨249, true, (376753/1000000)⟩, ⟨239, true, (284179/1000000)⟩, ⟨234, true, (58493/200000)⟩, ⟨89, true, (175419/500000)⟩, ⟨18, true, (175059/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [98, 12, 16], ⟨349, true, (21891/62500)⟩⟩, ⟨.polynomial 49, [81, 27, 78], ⟨589, true, (147679/500000)⟩⟩, ⟨.polynomial 50, [3, 78], ⟨59, true, (23457/200000)⟩⟩, ⟨.polynomial 51, [8], ⟨123, true, (58493/200000)⟩⟩, ⟨.polynomial 52, [104], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [80, 103, 22, 47, 123, 41, 90], ⟨179, true, (48123/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 33, 128, 50, 124, 42, 87], ⟨169, true, (95331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [80, 100, 127, 51, 128, 101, 53], ⟨568, true, (357807/1000000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (357807/1000000)⟩, ⟨169, true, (95331/1000000)⟩, ⟨179, true, (48123/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (58493/200000)⟩, ⟨59, true, (23457/200000)⟩, ⟨589, true, (147679/500000)⟩, ⟨349, true, (21891/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨568, true, (357807/1000000)⟩, ⟨169, true, (95331/1000000)⟩, ⟨179, true, (48123/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (58493/200000)⟩, ⟨59, true, (23457/200000)⟩, ⟨589, true, (147679/500000)⟩, ⟨349, true, (21891/62500)⟩, ⟨258, true, (370749/1000000)⟩, ⟨259, true, (317161/1000000)⟩, ⟨248, true, (151421/500000)⟩, ⟨249, true, (376753/1000000)⟩, ⟨239, true, (284179/1000000)⟩, ⟨234, true, (58493/200000)⟩, ⟨89, true, (175419/500000)⟩, ⟨18, true, (175059/500000)⟩, ⟨48, true, (172577/500000)⟩, ⟨45, true, (189419/500000)⟩, ⟨39, true, (308597/1000000)⟩, ⟨34, true, (96669/250000)⟩, ⟨379, true, (159363/1000000)⟩, ⟨278, true, (58421/500000)⟩, ⟨168, true, (15007/125000)⟩, ⟨47, true, (4851/40000)⟩, ⟨246, true, (36011/250000)⟩, ⟨456, true, (96419/500000)⟩, ⟨156, true, (7851/62500)⟩, ⟨27, true, (108263/1000000)⟩, ⟨389, true, (1964/15625)⟩, ⟨78, true, (130879/1000000)⟩, ⟨38, true, (56611/500000)⟩, ⟨146, true, (152201/1000000)⟩, ⟨189, true, (5893/62500)⟩, ⟨147, true, (76411/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨235, true, (258459/1000000)⟩, ⟨36, true, (122597/1000000)⟩, ⟨28, true, (83/800)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨234, false, (326384895403/500000000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨48, false, (747923/1000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (43633812181/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 29, 32, 37, 38, 39, 40, 42, 43, 45, 47, 49, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 85, 86, 88, 89, 91, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 115, 116, 118, 119, 120, 124, 125, 126, 128, 129, 130, 133, 136, 138, 139, 140, 141, 142] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [62, 76, 96, 36, 29, 74, 65], ⟨678, true, (49187/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [63, 77, 97, 37, 94, 21, 3], ⟨679, true, (131133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [64, 78, 98, 38, 16, 30, 34], ⟨689, true, (67573/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [64, 28, 101, 102, 22, 103], ⟨36, true, (323/2500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [65, 29, 102, 103, 20, 101], ⟨68, true, (7319/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [66, 30, 103, 104, 110, 18, 40], ⟨236, true, (28881/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [67, 31, 104, 105, 43, 16, 14], ⟨268, true, (84703/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,8, false⟩, [68, 32, 105, 106, 37, 87, 84], ⟨368, true, (125107/1000000)⟩⟩]
def state7 : List Endpoint := [⟨368, true, (125107/1000000)⟩, ⟨268, true, (84703/500000)⟩, ⟨236, true, (28881/200000)⟩, ⟨68, true, (7319/50000)⟩, ⟨36, true, (323/2500)⟩, ⟨689, true, (67573/500000)⟩, ⟨679, true, (131133/1000000)⟩, ⟨678, true, (49187/500000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [68, 39, 104, 107, 35, 98, 94], ⟨267, true, (119109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [68, 77, 38, 32, 114, 22, 101], ⟨237, true, (3997/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [65, 91, 100, 0, 21, 17], ⟨479, true, (12947/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [66, 92, 101, 1, 100, 90, 84], ⟨157, true, (107589/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 88, 99, 6, 23, 19, 81], ⟨469, true, (42441/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [63, 81, 34, 103, 116, 30, 110], ⟨57, true, (35569/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [64, 82, 35, 104, 115, 113, 9], ⟨67, true, (50287/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [65, 83, 36, 105, 24, 85, 21], ⟨579, true, (6141/40000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (6141/40000)⟩, ⟨67, true, (50287/500000)⟩, ⟨57, true, (35569/100000)⟩, ⟨469, true, (42441/250000)⟩, ⟨157, true, (107589/500000)⟩, ⟨479, true, (12947/125000)⟩, ⟨237, true, (3997/31250)⟩, ⟨267, true, (119109/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [65, 42, 103, 104, 29, 99, 98], ⟨346, true, (12391/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [66, 43, 104, 105, 107, 89, 50], ⟨467, true, (99769/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [65, 40, 11, 105, 27, 85, 24], ⟨569, true, (1189/8000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [65, 16, 103, 12, 121, 34, 114], ⟨16, true, (3759/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [65, 92, 98, 101, 125, 124, 123], ⟨27, true, (36499/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [66, 93, 99, 102, 25, 112, 110], ⟨127, true, (176109/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [62, 86, 11, 90, 35, 114, 34], ⟨237, true, (9153/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [63, 87, 12, 91, 6, 15, 98], ⟨367, true, (127551/1000000)⟩⟩]
def state9 : List Endpoint := [⟨367, true, (127551/1000000)⟩, ⟨237, true, (9153/62500)⟩, ⟨127, true, (176109/500000)⟩, ⟨27, true, (36499/250000)⟩, ⟨16, true, (3759/31250)⟩, ⟨569, true, (1189/8000)⟩, ⟨467, true, (99769/1000000)⟩, ⟨346, true, (12391/40000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨367, true, (127551/1000000)⟩, ⟨237, true, (9153/62500)⟩, ⟨127, true, (176109/500000)⟩, ⟨27, true, (36499/250000)⟩, ⟨16, true, (3759/31250)⟩, ⟨569, true, (1189/8000)⟩, ⟨467, true, (99769/1000000)⟩, ⟨579, true, (6141/40000)⟩, ⟨67, true, (50287/500000)⟩, ⟨57, true, (35569/100000)⟩, ⟨469, true, (42441/250000)⟩, ⟨157, true, (107589/500000)⟩, ⟨267, true, (119109/1000000)⟩, ⟨268, true, (84703/500000)⟩, ⟨236, true, (28881/200000)⟩, ⟨68, true, (7319/50000)⟩, ⟨36, true, (323/2500)⟩, ⟨689, true, (67573/500000)⟩, ⟨679, true, (131133/1000000)⟩, ⟨678, true, (49187/500000)⟩, ⟨568, true, (357807/1000000)⟩, ⟨169, true, (95331/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨59, true, (23457/200000)⟩, ⟨258, true, (370749/1000000)⟩, ⟨89, true, (175419/500000)⟩, ⟨45, true, (189419/500000)⟩, ⟨39, true, (308597/1000000)⟩, ⟨168, true, (15007/125000)⟩, ⟨47, true, (4851/40000)⟩, ⟨246, true, (36011/250000)⟩, ⟨38, true, (56611/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 32, 38, 41, 42, 46, 47, 48, 54, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 125, 126, 127, 129] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [33, 57, 7, 59, 89, 31, 27], ⟨37, true, (195633/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [34, 58, 8, 60, 52, 24], ⟨57, false, (624371/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [35, 59, 9, 61, 88, 27], ⟨78, true, (70271/500000)⟩⟩, ⟨.polynomial 53, [95, 57], ⟨24, true, (44853/250000)⟩⟩, ⟨.polynomial 54, [12, 23], ⟨58, true, (352899/500000)⟩⟩, ⟨.polynomial 55, [4, 34, 78], ⟨34, true, (102477/250000)⟩⟩, ⟨.polynomial 56, [22, 10, 74], ⟨13, true, (42811/125000)⟩⟩, ⟨.polynomial 57, [36, 4, 68], ⟨48, true, (354817/1000000)⟩⟩]
def state10 : List Endpoint := [⟨48, true, (354817/1000000)⟩, ⟨13, true, (42811/125000)⟩, ⟨34, true, (102477/250000)⟩, ⟨58, true, (352899/500000)⟩, ⟨24, true, (44853/250000)⟩, ⟨78, true, (70271/500000)⟩, ⟨57, false, (624371/1000000)⟩, ⟨37, true, (195633/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [96, 92, 18], ⟨49, true, (88941/250000)⟩⟩, ⟨.polynomial 59, [13, 24, 37], ⟨18, true, (96681/250000)⟩⟩, ⟨.polynomial 60, [18, 94, 28], ⟨79, true, (324707/1000000)⟩⟩, ⟨.polynomial 61, [26, 95, 28], ⟨89, true, (187263/500000)⟩⟩, ⟨.polynomial 62, [13, 93, 85], ⟨234, true, (10389/31250)⟩⟩, ⟨.polynomial 63, [27, 91, 81], ⟨123, true, (66081/200000)⟩⟩, ⟨.polynomial 64, [44, 90, 24], ⟨249, true, (50851/125000)⟩⟩, ⟨.polynomial 65, [94, 91, 20], ⟨259, true, (2677/8000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (2677/8000)⟩, ⟨249, true, (50851/125000)⟩, ⟨123, true, (66081/200000)⟩, ⟨234, true, (10389/31250)⟩, ⟨89, true, (187263/500000)⟩, ⟨79, true, (324707/1000000)⟩, ⟨18, true, (96681/250000)⟩, ⟨49, true, (88941/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [28, 92, 34], ⟨279, true, (171621/500000)⟩⟩, ⟨.polynomial 67, [30, 93, 34], ⟨289, true, (24847/62500)⟩⟩, ⟨.polynomial 68, [91, 18, 24], ⟨346, true, (1001/3125)⟩⟩, ⟨.polynomial 69, [25, 80, 38], ⟨468, true, (291143/1000000)⟩⟩, ⟨.polynomial 1, [31, 79, 78], ⟨158, true, (200589/500000)⟩⟩, ⟨.polynomial 70, [80, 28, 78], ⟨589, true, (13581/40000)⟩⟩, ⟨.polynomial 2, [115, 17, 114, 53, 78], ⟨28, true, (27869/250000)⟩⟩, ⟨.polynomial 4, [111, 18, 15, 110, 77], ⟨68, true, (37351/250000)⟩⟩]
def state12 : List Endpoint := [⟨68, true, (37351/250000)⟩, ⟨28, true, (27869/250000)⟩, ⟨589, true, (13581/40000)⟩, ⟨158, true, (200589/500000)⟩, ⟨468, true, (291143/1000000)⟩, ⟨346, true, (1001/3125)⟩, ⟨289, true, (24847/62500)⟩, ⟨279, true, (171621/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [19, 109, 47, 14, 74], ⟨15, true, (25349/200000)⟩⟩, ⟨.polynomial 72, [11, 94, 108, 96, 74], ⟨138, true, (189089/1000000)⟩⟩, ⟨.polynomial 73, [101, 94, 7, 97, 65], ⟨356, true, (224159/1000000)⟩⟩, ⟨.polynomial 74, [2, 5, 22, 87, 61], ⟨59, true, (66137/500000)⟩⟩, ⟨.polynomial 11, [21, 88, 113, 99, 80], ⟨139, true, (3871/31250)⟩⟩, ⟨.polynomial 12, [19, 89, 114, 8, 81], ⟨189, true, (27949/250000)⟩⟩, ⟨.polynomial 15, [7, 99, 25, 113, 73], ⟨38, true, (117161/1000000)⟩⟩, ⟨.polynomial 16, [26, 88, 19, 90, 64], ⟨78, true, (29063/200000)⟩⟩]
def state13 : List Endpoint := [⟨78, true, (29063/200000)⟩, ⟨38, true, (117161/1000000)⟩, ⟨189, true, (27949/250000)⟩, ⟨139, true, (3871/31250)⟩, ⟨59, true, (66137/500000)⟩, ⟨356, true, (224159/1000000)⟩, ⟨138, true, (189089/1000000)⟩, ⟨15, true, (25349/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 17, [115, 10, 14, 101, 75], ⟨389, true, (17257/100000)⟩⟩, ⟨.polynomial 75, [101, 24, 54, 27, 4, 121, 86], ⟨369, true, (111357/1000000)⟩⟩, ⟨.polynomial 76, [21, 38, 108, 124, 20, 122, 80], ⟨36, true, (137399/1000000)⟩⟩, ⟨.polynomial 22, [110, 37, 101, 36, 106, 116, 74], ⟨257, true, (23757/125000)⟩⟩, ⟨.polynomial 77, [110, 112, 104, 21, 17, 113, 83], ⟨146, true, (31311/200000)⟩⟩, ⟨.polynomial 23, [108, 113, 105, 21, 10, 114, 84], ⟨156, true, (33839/250000)⟩⟩, ⟨.polynomial 26, [64, 106, 125, 112, 126, 109, 93], ⟨456, true, (102313/500000)⟩⟩, ⟨.polynomial 78, [126, 71, 47, 110, 48, 107, 94], ⟨567, true, (80881/500000)⟩⟩]
def state14 : List Endpoint := [⟨567, true, (80881/500000)⟩, ⟨456, true, (102313/500000)⟩, ⟨156, true, (33839/250000)⟩, ⟨146, true, (31311/200000)⟩, ⟨257, true, (23757/125000)⟩, ⟨36, true, (137399/1000000)⟩, ⟨369, true, (111357/1000000)⟩, ⟨389, true, (17257/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [60, 11, 18, 108, 45, 14, 62], ⟨689, true, (72123/500000)⟩⟩, ⟨.polynomial 29, [133, 21, 65, 129, 18, 2, 92], ⟨246, true, (158173/1000000)⟩⟩, ⟨.polynomial 30, [134, 103, 37, 123, 19, 107, 85], ⟨47, true, (61737/500000)⟩⟩, ⟨.polynomial 80, [124, 21, 26, 107, 28, 102, 86], ⟨479, true, (122719/1000000)⟩⟩, ⟨.polynomial 32, [113, 48, 39, 112, 13, 6, 100], ⟨168, true, (131919/1000000)⟩⟩, ⟨.polynomial 81, [40, 66, 23, 49, 17, 0, 95], ⟨156, true, (4481/31250)⟩⟩, ⟨.polynomial 34, [33, 104, 128, 113, 32, 107, 85], ⟨278, true, (128001/1000000)⟩⟩, ⟨.polynomial 35, [136, 104, 116, 36, 16, 54, 98], ⟨379, true, (7213/40000)⟩⟩]
def state15 : List Endpoint := [⟨379, true, (7213/40000)⟩, ⟨278, true, (128001/1000000)⟩, ⟨156, true, (4481/31250)⟩, ⟨168, true, (131919/1000000)⟩, ⟨479, true, (122719/1000000)⟩, ⟨47, true, (61737/500000)⟩, ⟨246, true, (158173/1000000)⟩, ⟨689, true, (72123/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨379, true, (7213/40000)⟩, ⟨278, true, (128001/1000000)⟩, ⟨156, true, (4481/31250)⟩, ⟨168, true, (131919/1000000)⟩, ⟨479, true, (122719/1000000)⟩, ⟨47, true, (61737/500000)⟩, ⟨246, true, (158173/1000000)⟩, ⟨689, true, (72123/500000)⟩, ⟨567, true, (80881/500000)⟩, ⟨456, true, (102313/500000)⟩, ⟨146, true, (31311/200000)⟩, ⟨257, true, (23757/125000)⟩, ⟨36, true, (137399/1000000)⟩, ⟨369, true, (111357/1000000)⟩, ⟨389, true, (17257/100000)⟩, ⟨78, true, (29063/200000)⟩, ⟨38, true, (117161/1000000)⟩, ⟨189, true, (27949/250000)⟩, ⟨139, true, (3871/31250)⟩, ⟨59, true, (66137/500000)⟩, ⟨356, true, (224159/1000000)⟩, ⟨68, true, (37351/250000)⟩, ⟨28, true, (27869/250000)⟩, ⟨589, true, (13581/40000)⟩, ⟨158, true, (200589/500000)⟩, ⟨346, true, (1001/3125)⟩, ⟨279, true, (171621/500000)⟩, ⟨259, true, (2677/8000)⟩, ⟨234, true, (10389/31250)⟩, ⟨49, true, (88941/250000)⟩, ⟨58, true, (352899/500000)⟩, ⟨24, true, (44853/250000)⟩, ⟨57, false, (624371/1000000)⟩, ⟨127, true, (176109/500000)⟩, ⟨27, true, (36499/250000)⟩, ⟨16, true, (3759/31250)⟩, ⟨467, true, (99769/1000000)⟩, ⟨67, true, (50287/500000)⟩, ⟨57, true, (35569/100000)⟩, ⟨157, true, (107589/500000)⟩, ⟨268, true, (84703/500000)⟩, ⟨236, true, (28881/200000)⟩, ⟨137, true, (52657/250000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 29, 31, 32, 35, 39, 43, 44, 46, 50, 51, 52, 54, 56, 57, 59, 61, 62, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [12, 94, 13], ⟨39, true, (85439/250000)⟩⟩, ⟨.polynomial 38, [98, 97, 10], ⟨45, true, (195313/500000)⟩⟩, ⟨.polynomial 39, [7, 17, 73], ⟨48, true, (361789/1000000)⟩⟩, ⟨.polynomial 40, [38, 24, 6], ⟨18, true, (401611/1000000)⟩⟩, ⟨.polynomial 41, [25, 98, 11], ⟨89, true, (7733/20000)⟩⟩, ⟨.polynomial 43, [46, 91, 18], ⟨239, true, (174381/500000)⟩⟩, ⟨.polynomial 45, [97, 7, 77], ⟨248, true, (314001/1000000)⟩⟩, ⟨.polynomial 47, [18, 8, 76], ⟨258, true, (411057/1000000)⟩⟩]
def state16 : List Endpoint := [⟨258, true, (411057/1000000)⟩, ⟨248, true, (314001/1000000)⟩, ⟨239, true, (174381/500000)⟩, ⟨89, true, (7733/20000)⟩, ⟨18, true, (401611/1000000)⟩, ⟨48, true, (361789/1000000)⟩, ⟨45, true, (195313/500000)⟩, ⟨39, true, (85439/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 82, [48, 94, 15], ⟨289, true, (101663/250000)⟩⟩, ⟨.polynomial 48, [92, 9, 13], ⟨349, true, (99011/250000)⟩⟩, ⟨.polynomial 51, [38], ⟨123, true, (10389/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 31, 107, 23, 106, 29, 81], ⟨169, true, (96291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [77, 90, 47, 24, 41, 2, 84], ⟨469, true, (1859/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [78, 91, 48, 25, 28, 90, 81], ⟨678, true, (100423/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [78, 23, 110, 111, 11, 44], ⟨68, true, (75193/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [79, 24, 111, 112, 37, 8, 7], ⟨268, true, (36441/200000)⟩⟩]
def state17 : List Endpoint := [⟨268, true, (36441/200000)⟩, ⟨68, true, (75193/500000)⟩, ⟨678, true, (100423/1000000)⟩, ⟨469, true, (1859/10000)⟩, ⟨169, true, (96291/1000000)⟩, ⟨123, true, (10389/31250)⟩, ⟨349, true, (99011/250000)⟩, ⟨289, true, (101663/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [79, 26, 51, 113, 118, 44, 5], ⟨236, true, (503/3125)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [80, 27, 52, 114, 51, 108, 50], ⟨267, true, (3403/25000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [50, 26, 55, 114, 34, 97, 95], ⟨368, true, (6461/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [80, 88, 34, 57, 114, 89, 36], ⟨179, true, (50317/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [78, 98, 108, 3, 46, 20, 0], ⟨679, true, (29273/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [79, 99, 109, 4, 12, 35, 38], ⟨689, true, (10141/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [77, 93, 23, 113, 123, 20, 52], ⟨57, true, (180683/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [78, 94, 24, 114, 122, 120, 8], ⟨67, true, (101143/1000000)⟩⟩]
def state18 : List Endpoint := [⟨67, true, (101143/1000000)⟩, ⟨57, true, (180683/500000)⟩, ⟨689, true, (10141/62500)⟩, ⟨679, true, (29273/200000)⟩, ⟨179, true, (50317/500000)⟩, ⟨368, true, (6461/50000)⟩, ⟨267, true, (3403/25000)⟩, ⟨236, true, (503/3125)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [79, 95, 25, 115, 51, 97, 47], ⟨579, true, (16227/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [77, 28, 9, 113, 52, 95, 48], ⟨569, true, (159659/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [77, 4, 112, 10, 126, 22, 121], ⟨16, true, (62877/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [77, 102, 107, 110, 129, 58, 128], ⟨27, true, (73481/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [78, 103, 108, 111, 17, 120, 118], ⟨127, true, (9409/25000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [76, 98, 106, 109, 47, 99, 46], ⟨179, true, (51419/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [75, 97, 34, 101, 58, 123, 24], ⟨237, true, (32151/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [76, 98, 35, 102, 56, 12, 44], ⟨367, true, (35793/250000)⟩⟩]
def state19 : List Endpoint := [⟨367, true, (35793/250000)⟩, ⟨237, true, (32151/200000)⟩, ⟨179, true, (51419/500000)⟩, ⟨127, true, (9409/25000)⟩, ⟨27, true, (73481/500000)⟩, ⟨16, true, (62877/500000)⟩, ⟨569, true, (159659/1000000)⟩, ⟨579, true, (16227/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨367, true, (35793/250000)⟩, ⟨237, true, (32151/200000)⟩, ⟨179, true, (51419/500000)⟩, ⟨127, true, (9409/25000)⟩, ⟨27, true, (73481/500000)⟩, ⟨16, true, (62877/500000)⟩, ⟨569, true, (159659/1000000)⟩, ⟨579, true, (16227/100000)⟩, ⟨67, true, (101143/1000000)⟩, ⟨57, true, (180683/500000)⟩, ⟨689, true, (10141/62500)⟩, ⟨679, true, (29273/200000)⟩, ⟨267, true, (3403/25000)⟩, ⟨236, true, (503/3125)⟩, ⟨268, true, (36441/200000)⟩, ⟨68, true, (75193/500000)⟩, ⟨678, true, (100423/1000000)⟩, ⟨469, true, (1859/10000)⟩, ⟨169, true, (96291/1000000)⟩, ⟨89, true, (7733/20000)⟩, ⟨45, true, (195313/500000)⟩, ⟨39, true, (85439/250000)⟩, ⟨156, true, (4481/31250)⟩, ⟨168, true, (131919/1000000)⟩, ⟨47, true, (61737/500000)⟩, ⟨246, true, (158173/1000000)⟩, ⟨36, true, (137399/1000000)⟩, ⟨38, true, (117161/1000000)⟩, ⟨59, true, (66137/500000)⟩, ⟨158, true, (200589/500000)⟩, ⟨58, true, (352899/500000)⟩, ⟨467, true, (99769/1000000)⟩, ⟨157, true, (107589/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 27, 30, 31, 34, 35, 37, 38, 44, 48, 51, 56, 62, 68, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [34, 58, 7, 60, 89, 27, 21], ⟨37, true, (50743/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [35, 59, 8, 61, 53, 29], ⟨57, false, (124471/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [36, 60, 9, 62, 32, 21], ⟨78, true, (73473/500000)⟩⟩, ⟨.polynomial 54, [11, 19], ⟨58, true, (11069/15625)⟩⟩, ⟨.polynomial 55, [3, 28, 78], ⟨34, true, (209723/500000)⟩⟩, ⟨.polynomial 56, [31, 10, 74], ⟨13, true, (356153/1000000)⟩⟩, ⟨.polynomial 57, [30, 3, 68], ⟨48, true, (18171/50000)⟩⟩, ⟨.polynomial 58, [95, 92, 24], ⟨49, true, (3719/10000)⟩⟩]
def state20 : List Endpoint := [⟨49, true, (3719/10000)⟩, ⟨48, true, (18171/50000)⟩, ⟨13, true, (356153/1000000)⟩, ⟨34, true, (209723/500000)⟩, ⟨58, true, (11069/15625)⟩, ⟨78, true, (73473/500000)⟩, ⟨57, false, (124471/200000)⟩, ⟨37, true, (50743/250000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [13, 23, 31], ⟨18, true, (408059/1000000)⟩⟩, ⟨.polynomial 60, [17, 94, 20], ⟨79, true, (85127/250000)⟩⟩, ⟨.polynomial 61, [25, 95, 20], ⟨89, true, (202821/500000)⟩⟩, ⟨.polynomial 62, [12, 93, 85], ⟨234, true, (69351/200000)⟩⟩, ⟨.polynomial 63, [25, 91, 81], ⟨123, true, (4337/12500)⟩⟩, ⟨.polynomial 64, [38, 90, 30], ⟨249, true, (437073/1000000)⟩⟩, ⟨.polynomial 65, [94, 91, 20], ⟨259, true, (345659/1000000)⟩⟩, ⟨.polynomial 66, [27, 92, 26], ⟨279, true, (75097/200000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (75097/200000)⟩, ⟨259, true, (345659/1000000)⟩, ⟨249, true, (437073/1000000)⟩, ⟨123, true, (4337/12500)⟩, ⟨234, true, (69351/200000)⟩, ⟨89, true, (202821/500000)⟩, ⟨79, true, (85127/250000)⟩, ⟨18, true, (408059/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 67, [30, 93, 26], ⟨289, true, (437461/1000000)⟩⟩, ⟨.polynomial 68, [91, 17, 48], ⟨346, true, (335941/1000000)⟩⟩, ⟨.polynomial 70, [78, 25, 76], ⟨589, true, (34827/100000)⟩⟩, ⟨.polynomial 2, [112, 15, 111, 46, 76], ⟨28, true, (14127/125000)⟩⟩, ⟨.polynomial 4, [108, 16, 13, 107, 75], ⟨68, true, (18873/125000)⟩⟩, ⟨.polynomial 71, [17, 107, 49, 12, 72], ⟨15, true, (4277/31250)⟩⟩, ⟨.polynomial 6, [10, 94, 9, 98, 62], ⟨235, true, (321291/1000000)⟩⟩, ⟨.polynomial 73, [99, 92, 5, 95, 63], ⟨356, true, (233643/1000000)⟩⟩]
def state22 : List Endpoint := [⟨356, true, (233643/1000000)⟩, ⟨235, true, (321291/1000000)⟩, ⟨15, true, (4277/31250)⟩, ⟨68, true, (18873/125000)⟩, ⟨28, true, (14127/125000)⟩, ⟨589, true, (34827/100000)⟩, ⟨346, true, (335941/1000000)⟩, ⟨289, true, (437461/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 74, [2, 5, 20, 85, 59], ⟨59, true, (138209/1000000)⟩⟩, ⟨.polynomial 11, [19, 86, 111, 97, 78], ⟨139, true, (125811/1000000)⟩⟩, ⟨.polynomial 12, [17, 87, 112, 55, 79], ⟨189, true, (14353/125000)⟩⟩, ⟨.polynomial 15, [7, 97, 23, 111, 71], ⟨38, true, (14747/125000)⟩⟩, ⟨.polynomial 16, [24, 86, 17, 88, 62], ⟨78, true, (149853/1000000)⟩⟩, ⟨.polynomial 17, [113, 10, 12, 99, 73], ⟨389, true, (1169/6250)⟩⟩, ⟨.polynomial 75, [99, 22, 48, 25, 4, 118, 84], ⟨369, true, (5767/50000)⟩⟩, ⟨.polynomial 76, [19, 36, 106, 121, 18, 119, 78], ⟨36, true, (143289/1000000)⟩⟩]
def state23 : List Endpoint := [⟨36, true, (143289/1000000)⟩, ⟨369, true, (5767/50000)⟩, ⟨389, true, (1169/6250)⟩, ⟨78, true, (149853/1000000)⟩, ⟨38, true, (14747/125000)⟩, ⟨189, true, (14353/125000)⟩, ⟨139, true, (125811/1000000)⟩, ⟨59, true, (138209/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 22, [108, 35, 99, 33, 104, 114, 72], ⟨257, true, (199829/1000000)⟩⟩, ⟨.polynomial 77, [108, 110, 102, 19, 15, 111, 81], ⟨146, true, (162257/1000000)⟩⟩, ⟨.polynomial 26, [54, 103, 121, 109, 122, 106, 90], ⟨456, true, (206299/1000000)⟩⟩, ⟨.polynomial 78, [122, 68, 43, 107, 44, 104, 91], ⟨567, true, (40757/250000)⟩⟩, ⟨.polynomial 83, [129, 1, 13, 124, 128, 18, 93], ⟨246, true, (163719/1000000)⟩⟩, ⟨.polynomial 30, [129, 99, 33, 119, 17, 103, 81], ⟨47, true, (61971/500000)⟩⟩, ⟨.polynomial 80, [120, 19, 22, 103, 24, 98, 82], ⟨479, true, (26149/200000)⟩⟩, ⟨.polynomial 32, [109, 44, 35, 108, 11, 61, 96], ⟨168, true, (3379/25000)⟩⟩]
def state24 : List Endpoint := [⟨168, true, (3379/25000)⟩, ⟨479, true, (26149/200000)⟩, ⟨47, true, (61971/500000)⟩, ⟨246, true, (163719/1000000)⟩, ⟨567, true, (40757/250000)⟩, ⟨456, true, (206299/1000000)⟩, ⟨146, true, (162257/1000000)⟩, ⟨257, true, (199829/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨168, true, (3379/25000)⟩, ⟨479, true, (26149/200000)⟩, ⟨47, true, (61971/500000)⟩, ⟨246, true, (163719/1000000)⟩, ⟨567, true, (40757/250000)⟩, ⟨456, true, (206299/1000000)⟩, ⟨146, true, (162257/1000000)⟩, ⟨257, true, (199829/1000000)⟩, ⟨36, true, (143289/1000000)⟩, ⟨369, true, (5767/50000)⟩, ⟨389, true, (1169/6250)⟩, ⟨78, true, (149853/1000000)⟩, ⟨38, true, (14747/125000)⟩, ⟨189, true, (14353/125000)⟩, ⟨139, true, (125811/1000000)⟩, ⟨59, true, (138209/1000000)⟩, ⟨356, true, (233643/1000000)⟩, ⟨68, true, (18873/125000)⟩, ⟨28, true, (14127/125000)⟩, ⟨589, true, (34827/100000)⟩, ⟨346, true, (335941/1000000)⟩, ⟨289, true, (437461/1000000)⟩, ⟨279, true, (75097/200000)⟩, ⟨259, true, (345659/1000000)⟩, ⟨123, true, (4337/12500)⟩, ⟨234, true, (69351/200000)⟩, ⟨79, true, (85127/250000)⟩, ⟨49, true, (3719/10000)⟩, ⟨58, true, (11069/15625)⟩, ⟨57, false, (124471/200000)⟩, ⟨179, true, (51419/500000)⟩, ⟨127, true, (9409/25000)⟩, ⟨27, true, (73481/500000)⟩, ⟨16, true, (62877/500000)⟩, ⟨579, true, (16227/100000)⟩, ⟨67, true, (101143/1000000)⟩, ⟨689, true, (10141/62500)⟩, ⟨236, true, (503/3125)⟩, ⟨169, true, (96291/1000000)⟩, ⟨467, true, (99769/1000000)⟩, ⟨157, true, (107589/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 32, 36, 38, 42, 43, 44, 45, 47, 48, 50, 53, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 81, [28, 38, 19, 33, 15, 0, 59], ⟨156, true, (74617/500000)⟩⟩, ⟨.polynomial 34, [26, 68, 92, 77, 25, 71, 49], ⟨278, true, (65643/500000)⟩⟩, ⟨.polynomial 84, [82, 68, 71, 78, 16, 70, 47], ⟨178, true, (93111/1000000)⟩⟩, ⟨.polynomial 35, [100, 69, 81, 29, 15, 37, 63], ⟨379, true, (4667/25000)⟩⟩, ⟨.polynomial 37, [12, 97, 13], ⟨39, true, (351629/1000000)⟩⟩, ⟨.polynomial 38, [101, 100, 10], ⟨45, true, (392299/1000000)⟩⟩, ⟨.polynomial 39, [8, 17, 76], ⟨48, true, (73359/200000)⟩⟩, ⟨.polynomial 40, [40, 24, 7], ⟨18, true, (205949/500000)⟩⟩]
def state25 : List Endpoint := [⟨18, true, (205949/500000)⟩, ⟨48, true, (73359/200000)⟩, ⟨45, true, (392299/1000000)⟩, ⟨39, true, (351629/1000000)⟩, ⟨379, true, (4667/25000)⟩, ⟨178, true, (93111/1000000)⟩, ⟨278, true, (65643/500000)⟩, ⟨156, true, (74617/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 41, [25, 101, 44], ⟨89, true, (2539/6250)⟩⟩, ⟨.polynomial 43, [46, 94, 18], ⟨239, true, (3693/10000)⟩⟩, ⟨.polynomial 45, [100, 8, 80], ⟨248, true, (158643/500000)⟩⟩, ⟨.polynomial 47, [18, 9, 79], ⟨258, true, (84823/200000)⟩⟩, ⟨.polynomial 48, [94, 8, 13], ⟨349, true, (16417/40000)⟩⟩, ⟨.polynomial 85, [53, 81, 10], ⟨158, true, (401289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 30, 109, 22, 108, 28, 83], ⟨169, true, (48249/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [79, 92, 48, 23, 42, 2, 86], ⟨469, true, (48369/250000)⟩⟩]
def state26 : List Endpoint := [⟨469, true, (48369/250000)⟩, ⟨169, true, (48249/500000)⟩, ⟨158, true, (401289/1000000)⟩, ⟨349, true, (16417/40000)⟩, ⟨258, true, (84823/200000)⟩, ⟨248, true, (158643/500000)⟩, ⟨239, true, (3693/10000)⟩, ⟨89, true, (2539/6250)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 93, 49, 24, 27, 92, 13], ⟨678, true, (101091/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [80, 22, 112, 113, 10, 45], ⟨68, true, (7573/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [81, 23, 113, 114, 36, 7, 6], ⟨268, true, (185613/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [81, 25, 52, 115, 120, 44, 43], ⟨236, true, (41723/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [82, 26, 53, 116, 52, 110, 51], ⟨267, true, (69859/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [50, 25, 56, 116, 33, 99, 97], ⟨368, true, (12977/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 99, 109, 2, 44, 18, 52], ⟨679, true, (7671/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [80, 100, 110, 3, 44, 33, 36], ⟨689, true, (3417/20000)⟩⟩]
def state27 : List Endpoint := [⟨689, true, (3417/20000)⟩, ⟨679, true, (7671/50000)⟩, ⟨368, true, (12977/100000)⟩, ⟨267, true, (69859/500000)⟩, ⟨236, true, (41723/250000)⟩, ⟨268, true, (185613/1000000)⟩, ⟨68, true, (7573/50000)⟩, ⟨678, true, (101091/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [78, 94, 22, 114, 124, 18, 52], ⟨57, true, (45329/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [79, 95, 23, 115, 123, 121, 7], ⟨67, true, (20259/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [80, 96, 24, 116, 49, 98, 45], ⟨579, true, (165077/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [78, 27, 8, 114, 50, 96, 46], ⟨569, true, (81707/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [78, 4, 113, 9, 127, 20, 122], ⟨16, true, (25369/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [78, 103, 108, 111, 53, 120, 118], ⟨127, true, (192507/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [76, 98, 106, 109, 44, 99, 43], ⟨179, true, (51911/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [75, 97, 32, 101, 56, 123, 21], ⟨237, true, (82761/500000)⟩⟩]
def state28 : List Endpoint := [⟨237, true, (82761/500000)⟩, ⟨179, true, (51911/500000)⟩, ⟨127, true, (192507/500000)⟩, ⟨16, true, (25369/200000)⟩, ⟨569, true, (81707/500000)⟩, ⟨579, true, (165077/1000000)⟩, ⟨67, true, (20259/200000)⟩, ⟨57, true, (45329/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨237, true, (82761/500000)⟩, ⟨179, true, (51911/500000)⟩, ⟨127, true, (192507/500000)⟩, ⟨16, true, (25369/200000)⟩, ⟨569, true, (81707/500000)⟩, ⟨579, true, (165077/1000000)⟩, ⟨67, true, (20259/200000)⟩, ⟨57, true, (45329/125000)⟩, ⟨689, true, (3417/20000)⟩, ⟨679, true, (7671/50000)⟩, ⟨368, true, (12977/100000)⟩, ⟨267, true, (69859/500000)⟩, ⟨236, true, (41723/250000)⟩, ⟨268, true, (185613/1000000)⟩, ⟨68, true, (7573/50000)⟩, ⟨678, true, (101091/1000000)⟩, ⟨469, true, (48369/250000)⟩, ⟨169, true, (48249/500000)⟩, ⟨158, true, (401289/1000000)⟩, ⟨89, true, (2539/6250)⟩, ⟨45, true, (392299/1000000)⟩, ⟨39, true, (351629/1000000)⟩, ⟨156, true, (74617/500000)⟩, ⟨168, true, (3379/25000)⟩, ⟨479, true, (26149/200000)⟩, ⟨47, true, (61971/500000)⟩, ⟨246, true, (163719/1000000)⟩, ⟨36, true, (143289/1000000)⟩, ⟨369, true, (5767/50000)⟩, ⟨38, true, (14747/125000)⟩, ⟨59, true, (138209/1000000)⟩, ⟨346, true, (335941/1000000)⟩, ⟨58, true, (11069/15625)⟩, ⟨27, true, (73481/500000)⟩, ⟨467, true, (99769/1000000)⟩, ⟨157, true, (107589/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 26, 27, 31, 32, 33, 34, 35, 40, 41, 44, 47, 52, 60, 64, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [39, 61, 24, 64, 31, 10, 28], ⟨367, true, (74149/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [38, 62, 6, 63, 92, 30, 22], ⟨37, true, (6403/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [39, 63, 7, 64, 57, 32], ⟨57, false, (621557/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [40, 64, 8, 65, 35, 22], ⟨78, true, (149933/1000000)⟩⟩, ⟨.polynomial 54, [10, 19], ⟨58, true, (177309/250000)⟩⟩, ⟨.polynomial 55, [3, 30, 81], ⟨34, true, (210919/500000)⟩⟩, ⟨.polynomial 56, [33, 9, 77], ⟨13, true, (181567/500000)⟩⟩, ⟨.polynomial 57, [32, 3, 71], ⟨48, true, (587/1600)⟩⟩]
def state29 : List Endpoint := [⟨48, true, (587/1600)⟩, ⟨13, true, (181567/500000)⟩, ⟨34, true, (210919/500000)⟩, ⟨58, true, (177309/250000)⟩, ⟨78, true, (149933/1000000)⟩, ⟨57, false, (621557/1000000)⟩, ⟨37, true, (6403/31250)⟩, ⟨367, true, (74149/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 58, [98, 95, 24], ⟨49, true, (94869/250000)⟩⟩, ⟨.polynomial 59, [12, 23, 32], ⟨18, true, (82693/200000)⟩⟩, ⟨.polynomial 60, [16, 97, 19], ⟨79, true, (69543/200000)⟩⟩, ⟨.polynomial 61, [25, 98, 19], ⟨89, true, (41531/100000)⟩⟩, ⟨.polynomial 62, [12, 96, 88], ⟨234, true, (175761/500000)⟩⟩, ⟨.polynomial 63, [25, 94, 84], ⟨123, true, (88223/250000)⟩⟩, ⟨.polynomial 64, [40, 93, 30], ⟨249, true, (90039/200000)⟩⟩, ⟨.polynomial 65, [97, 94, 19], ⟨259, true, (174707/500000)⟩⟩]
def state30 : List Endpoint := [⟨259, true, (174707/500000)⟩, ⟨249, true, (90039/200000)⟩, ⟨123, true, (88223/250000)⟩, ⟨234, true, (175761/500000)⟩, ⟨89, true, (41531/100000)⟩, ⟨79, true, (69543/200000)⟩, ⟨18, true, (82693/200000)⟩, ⟨49, true, (94869/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 66, [27, 95, 25], ⟨279, true, (193069/500000)⟩⟩, ⟨.polynomial 67, [30, 96, 25], ⟨289, true, (449463/1000000)⟩⟩, ⟨.polynomial 68, [94, 17, 52], ⟨346, true, (341067/1000000)⟩⟩, ⟨.polynomial 70, [81, 24, 80], ⟨589, true, (351077/1000000)⟩⟩, ⟨.polynomial 2, [115, 15, 114, 49, 80], ⟨28, true, (28341/250000)⟩⟩, ⟨.polynomial 4, [111, 16, 13, 110, 79], ⟨68, true, (75793/500000)⟩⟩, ⟨.polynomial 71, [17, 110, 52, 12, 76], ⟨15, true, (14057/100000)⟩⟩, ⟨.polynomial 6, [10, 97, 9, 101, 66], ⟨235, true, (326079/1000000)⟩⟩]
def state31 : List Endpoint := [⟨235, true, (326079/1000000)⟩, ⟨15, true, (14057/100000)⟩, ⟨68, true, (75793/500000)⟩, ⟨28, true, (28341/250000)⟩, ⟨589, true, (351077/1000000)⟩, ⟨346, true, (341067/1000000)⟩, ⟨289, true, (449463/1000000)⟩, ⟨279, true, (193069/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 73, [102, 95, 5, 98, 67], ⟨356, true, (47351/200000)⟩⟩, ⟨.polynomial 74, [2, 5, 20, 88, 63], ⟨59, true, (140353/1000000)⟩⟩, ⟨.polynomial 11, [19, 89, 114, 100, 82], ⟨139, true, (126801/1000000)⟩⟩, ⟨.polynomial 12, [17, 90, 115, 45, 83], ⟨189, true, (57803/500000)⟩⟩, ⟨.polynomial 15, [7, 100, 23, 114, 75], ⟨38, true, (59093/500000)⟩⟩, ⟨.polynomial 16, [24, 90, 17, 91, 66], ⟨78, true, (4727/31250)⟩⟩, ⟨.polynomial 17, [116, 10, 12, 102, 77], ⟨389, true, (47853/250000)⟩⟩, ⟨.polynomial 75, [102, 22, 48, 25, 4, 121, 88], ⟨369, true, (58411/500000)⟩⟩]
def state32 : List Endpoint := [⟨369, true, (58411/500000)⟩, ⟨389, true, (47853/250000)⟩, ⟨78, true, (4727/31250)⟩, ⟨38, true, (59093/500000)⟩, ⟨189, true, (57803/500000)⟩, ⟨139, true, (126801/1000000)⟩, ⟨59, true, (140353/1000000)⟩, ⟨356, true, (47351/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 76, [19, 35, 109, 124, 18, 122, 82], ⟨36, true, (72521/500000)⟩⟩, ⟨.polynomial 22, [111, 35, 102, 33, 107, 117, 76], ⟨257, true, (2541/12500)⟩⟩, ⟨.polynomial 77, [111, 113, 105, 19, 15, 114, 85], ⟨146, true, (41131/250000)⟩⟩, ⟨.polynomial 86, [96, 22, 17, 111, 18, 110, 77], ⟨278, true, (133941/1000000)⟩⟩, ⟨.polynomial 26, [56, 107, 125, 113, 126, 110, 95], ⟨456, true, (25817/125000)⟩⟩, ⟨.polynomial 78, [126, 73, 43, 111, 44, 108, 96], ⟨567, true, (163331/1000000)⟩⟩, ⟨.polynomial 83, [133, 1, 14, 128, 132, 19, 98], ⟨246, true, (33179/200000)⟩⟩, ⟨.polynomial 30, [133, 103, 34, 123, 18, 107, 86], ⟨47, true, (62037/500000)⟩⟩]
def state33 : List Endpoint := [⟨47, true, (62037/500000)⟩, ⟨246, true, (33179/200000)⟩, ⟨567, true, (163331/1000000)⟩, ⟨456, true, (25817/125000)⟩, ⟨278, true, (133941/1000000)⟩, ⟨146, true, (41131/250000)⟩, ⟨257, true, (2541/12500)⟩, ⟨36, true, (72521/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨47, true, (62037/500000)⟩, ⟨246, true, (33179/200000)⟩, ⟨567, true, (163331/1000000)⟩, ⟨456, true, (25817/125000)⟩, ⟨278, true, (133941/1000000)⟩, ⟨146, true, (41131/250000)⟩, ⟨257, true, (2541/12500)⟩, ⟨36, true, (72521/500000)⟩, ⟨369, true, (58411/500000)⟩, ⟨389, true, (47853/250000)⟩, ⟨78, true, (4727/31250)⟩, ⟨38, true, (59093/500000)⟩, ⟨189, true, (57803/500000)⟩, ⟨139, true, (126801/1000000)⟩, ⟨59, true, (140353/1000000)⟩, ⟨356, true, (47351/200000)⟩, ⟨68, true, (75793/500000)⟩, ⟨28, true, (28341/250000)⟩, ⟨589, true, (351077/1000000)⟩, ⟨346, true, (341067/1000000)⟩, ⟨289, true, (449463/1000000)⟩, ⟨279, true, (193069/500000)⟩, ⟨259, true, (174707/500000)⟩, ⟨249, true, (90039/200000)⟩, ⟨123, true, (88223/250000)⟩, ⟨234, true, (175761/500000)⟩, ⟨79, true, (69543/200000)⟩, ⟨49, true, (94869/250000)⟩, ⟨58, true, (177309/250000)⟩, ⟨57, false, (621557/1000000)⟩, ⟨179, true, (51911/500000)⟩, ⟨127, true, (192507/500000)⟩, ⟨16, true, (25369/200000)⟩, ⟨579, true, (165077/1000000)⟩, ⟨67, true, (20259/200000)⟩, ⟨689, true, (3417/20000)⟩, ⟨236, true, (41723/250000)⟩, ⟨169, true, (48249/500000)⟩, ⟨156, true, (74617/500000)⟩, ⟨27, true, (73481/500000)⟩, ⟨157, true, (107589/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 35, 37, 41, 42, 43, 45, 46, 48, 52, 57, 62, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 87, [79, 89, 88, 81, 24, 73, 58], ⟨147, true, (152851/1000000)⟩⟩, ⟨.polynomial 80, [90, 19, 22, 73, 24, 68, 53], ⟨479, true, (66869/500000)⟩⟩, ⟨.polynomial 32, [79, 34, 30, 78, 13, 40, 67], ⟨168, true, (136423/1000000)⟩⟩, ⟨.polynomial 81, [31, 40, 21, 35, 17, 0, 62], ⟨156, true, (75433/500000)⟩⟩, ⟨.polynomial 84, [83, 70, 72, 79, 17, 71, 49], ⟨178, true, (46617/500000)⟩⟩, ⟨.polynomial 35, [101, 71, 82, 31, 16, 38, 65], ⟨379, true, (94697/500000)⟩⟩, ⟨.polynomial 37, [13, 98, 14], ⟨39, true, (22179/62500)⟩⟩, ⟨.polynomial 38, [102, 101, 10], ⟨45, true, (49067/125000)⟩⟩]
def state34 : List Endpoint := [⟨45, true, (49067/125000)⟩, ⟨39, true, (22179/62500)⟩, ⟨379, true, (94697/500000)⟩, ⟨178, true, (46617/500000)⟩, ⟨156, true, (75433/500000)⟩, ⟨168, true, (136423/1000000)⟩, ⟨479, true, (66869/500000)⟩, ⟨147, true, (152851/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 39, [8, 18, 77], ⟨48, true, (184169/500000)⟩⟩, ⟨.polynomial 40, [41, 25, 6], ⟨18, true, (207427/500000)⟩⟩, ⟨.polynomial 41, [26, 102, 45], ⟨89, true, (103859/250000)⟩⟩, ⟨.polynomial 43, [47, 95, 19], ⟨239, true, (188357/500000)⟩⟩, ⟨.polynomial 45, [101, 16, 81], ⟨248, true, (319941/1000000)⟩⟩, ⟨.polynomial 47, [19, 17, 80], ⟨258, true, (430221/1000000)⟩⟩, ⟨.polynomial 48, [95, 8, 12], ⟨349, true, (104033/250000)⟩⟩, ⟨.polynomial 85, [55, 82, 10], ⟨158, true, (100353/250000)⟩⟩]
def state35 : List Endpoint := [⟨158, true, (100353/250000)⟩, ⟨349, true, (104033/250000)⟩, ⟨258, true, (430221/1000000)⟩, ⟨248, true, (319941/1000000)⟩, ⟨239, true, (188357/500000)⟩, ⟨89, true, (103859/250000)⟩, ⟨18, true, (207427/500000)⟩, ⟨48, true, (184169/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 31, 110, 23, 109, 29, 84], ⟨169, true, (24151/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [81, 93, 49, 24, 44, 2, 87], ⟨469, true, (24523/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [82, 94, 50, 25, 28, 93, 13], ⟨678, true, (50659/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [82, 22, 113, 114, 10, 47], ⟨68, true, (9487/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [83, 23, 114, 115, 37, 7, 6], ⟨268, true, (187097/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [83, 26, 53, 116, 121, 46, 45], ⟨236, true, (168799/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [84, 27, 54, 117, 61, 111, 53], ⟨267, true, (17619/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [52, 25, 57, 117, 34, 100, 98], ⟨368, true, (12993/100000)⟩⟩]
def state36 : List Endpoint := [⟨368, true, (12993/100000)⟩, ⟨267, true, (17619/125000)⟩, ⟨236, true, (168799/1000000)⟩, ⟨268, true, (187097/1000000)⟩, ⟨68, true, (9487/62500)⟩, ⟨678, true, (50659/500000)⟩, ⟨469, true, (24523/125000)⟩, ⟨169, true, (24151/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [81, 100, 110, 2, 45, 18, 54], ⟨679, true, (156021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [82, 101, 111, 3, 45, 34, 37], ⟨689, true, (173733/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [80, 95, 30, 115, 125, 18, 54], ⟨57, true, (45407/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [81, 96, 31, 116, 124, 122, 7], ⟨67, true, (50671/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [82, 97, 32, 117, 50, 99, 46], ⟨579, true, (20751/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [82, 25, 115, 116, 118, 102, 28], ⟨467, true, (24943/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [81, 27, 9, 116, 52, 98, 48], ⟨569, true, (164743/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [81, 5, 115, 10, 129, 21, 124], ⟨16, true, (127159/1000000)⟩⟩]
def state37 : List Endpoint := [⟨16, true, (127159/1000000)⟩, ⟨569, true, (164743/1000000)⟩, ⟨467, true, (24943/250000)⟩, ⟨579, true, (20751/125000)⟩, ⟨67, true, (50671/500000)⟩, ⟨57, true, (45407/125000)⟩, ⟨689, true, (173733/1000000)⟩, ⟨679, true, (156021/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨16, true, (127159/1000000)⟩, ⟨569, true, (164743/1000000)⟩, ⟨467, true, (24943/250000)⟩, ⟨579, true, (20751/125000)⟩, ⟨67, true, (50671/500000)⟩, ⟨57, true, (45407/125000)⟩, ⟨689, true, (173733/1000000)⟩, ⟨679, true, (156021/1000000)⟩, ⟨368, true, (12993/100000)⟩, ⟨267, true, (17619/125000)⟩, ⟨236, true, (168799/1000000)⟩, ⟨268, true, (187097/1000000)⟩, ⟨68, true, (9487/62500)⟩, ⟨678, true, (50659/500000)⟩, ⟨469, true, (24523/125000)⟩, ⟨169, true, (24151/250000)⟩, ⟨158, true, (100353/250000)⟩, ⟨239, true, (188357/500000)⟩, ⟨89, true, (103859/250000)⟩, ⟨45, true, (49067/125000)⟩, ⟨39, true, (22179/62500)⟩, ⟨156, true, (75433/500000)⟩, ⟨168, true, (136423/1000000)⟩, ⟨479, true, (66869/500000)⟩, ⟨47, true, (62037/500000)⟩, ⟨246, true, (33179/200000)⟩, ⟨36, true, (72521/500000)⟩, ⟨369, true, (58411/500000)⟩, ⟨38, true, (59093/500000)⟩, ⟨189, true, (57803/500000)⟩, ⟨139, true, (126801/1000000)⟩, ⟨59, true, (140353/1000000)⟩, ⟨346, true, (341067/1000000)⟩, ⟨123, true, (88223/250000)⟩, ⟨234, true, (175761/500000)⟩, ⟨58, true, (177309/250000)⟩, ⟨27, true, (73481/500000)⟩, ⟨157, true, (107589/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 24, 25, 28, 29, 30, 32, 33, 39, 40, 43, 44, 45, 46, 51, 56, 57, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [46, 70, 75, 78, 33, 87, 85], ⟨127, true, (386189/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [44, 65, 73, 76, 31, 66, 30], ⟨179, true, (104173/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [43, 65, 25, 68, 36, 90, 19], ⟨237, true, (167189/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [44, 66, 26, 69, 35, 11, 30], ⟨367, true, (75041/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [43, 67, 7, 68, 97, 32, 24], ⟨37, true, (41097/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [44, 68, 8, 69, 62, 36], ⟨57, false, (621269/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [45, 69, 9, 70, 41, 24], ⟨78, true, (1891/12500)⟩⟩, ⟨.polynomial 54, [11, 20], ⟨58, true, (70951/100000)⟩⟩]
def state38 : List Endpoint := [⟨58, true, (70951/100000)⟩, ⟨78, true, (1891/12500)⟩, ⟨57, false, (621269/1000000)⟩, ⟨37, true, (41097/200000)⟩, ⟨367, true, (75041/500000)⟩, ⟨237, true, (167189/1000000)⟩, ⟨179, true, (104173/1000000)⟩, ⟨127, true, (386189/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 55, [3, 32, 86], ⟨34, true, (422559/1000000)⟩⟩, ⟨.polynomial 56, [35, 9, 82], ⟨13, true, (365201/1000000)⟩⟩, ⟨.polynomial 57, [34, 3, 76], ⟨48, true, (184177/500000)⟩⟩, ⟨.polynomial 58, [103, 100, 25], ⟨49, true, (47773/125000)⟩⟩, ⟨.polynomial 59, [12, 24, 34], ⟨18, true, (207687/500000)⟩⟩, ⟨.polynomial 60, [17, 102, 20], ⟨79, true, (350363/1000000)⟩⟩, ⟨.polynomial 61, [26, 103, 20], ⟨89, true, (16741/40000)⟩⟩, ⟨.polynomial 62, [12, 101, 93], ⟨234, true, (353189/1000000)⟩⟩]
def state39 : List Endpoint := [⟨234, true, (353189/1000000)⟩, ⟨89, true, (16741/40000)⟩, ⟨79, true, (350363/1000000)⟩, ⟨18, true, (207687/500000)⟩, ⟨49, true, (47773/125000)⟩, ⟨48, true, (184177/500000)⟩, ⟨13, true, (365201/1000000)⟩, ⟨34, true, (422559/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 63, [26, 99, 89], ⟨123, true, (354799/1000000)⟩⟩, ⟨.polynomial 64, [42, 98, 31], ⟨249, true, (455079/1000000)⟩⟩, ⟨.polynomial 65, [102, 99, 19], ⟨259, true, (350743/1000000)⟩⟩, ⟨.polynomial 66, [28, 100, 26], ⟨279, true, (389973/1000000)⟩⟩, ⟨.polynomial 67, [31, 101, 26], ⟨289, true, (45383/100000)⟩⟩, ⟨.polynomial 68, [99, 17, 23], ⟨346, true, (171427/500000)⟩⟩, ⟨.polynomial 70, [86, 25, 85], ⟨589, true, (44001/125000)⟩⟩, ⟨.polynomial 2, [120, 15, 119, 51, 85], ⟨28, true, (5673/50000)⟩⟩]
def state40 : List Endpoint := [⟨28, true, (5673/50000)⟩, ⟨589, true, (44001/125000)⟩, ⟨346, true, (171427/500000)⟩, ⟨289, true, (45383/100000)⟩, ⟨279, true, (389973/1000000)⟩, ⟨259, true, (350743/1000000)⟩, ⟨249, true, (455079/1000000)⟩, ⟨123, true, (354799/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 4, [116, 16, 13, 115, 84], ⟨68, true, (151833/1000000)⟩⟩, ⟨.polynomial 71, [17, 115, 56, 12, 81], ⟨15, true, (70959/500000)⟩⟩, ⟨.polynomial 6, [10, 102, 9, 106, 71], ⟨235, true, (3277/10000)⟩⟩, ⟨.polynomial 73, [107, 100, 5, 103, 72], ⟨356, true, (2973/12500)⟩⟩, ⟨.polynomial 74, [2, 5, 20, 93, 68], ⟨59, true, (141121/1000000)⟩⟩, ⟨.polynomial 11, [19, 94, 119, 105, 87], ⟨139, true, (25419/200000)⟩⟩, ⟨.polynomial 12, [17, 95, 120, 46, 88], ⟨189, true, (23179/200000)⟩⟩, ⟨.polynomial 15, [7, 105, 23, 119, 80], ⟨38, true, (473/4000)⟩⟩]
def state41 : List Endpoint := [⟨38, true, (473/4000)⟩, ⟨189, true, (23179/200000)⟩, ⟨139, true, (25419/200000)⟩, ⟨59, true, (141121/1000000)⟩, ⟨356, true, (2973/12500)⟩, ⟨235, true, (3277/10000)⟩, ⟨15, true, (70959/500000)⟩, ⟨68, true, (151833/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨38, true, (473/4000)⟩, ⟨189, true, (23179/200000)⟩, ⟨139, true, (25419/200000)⟩, ⟨59, true, (141121/1000000)⟩, ⟨356, true, (2973/12500)⟩, ⟨235, true, (3277/10000)⟩, ⟨68, true, (151833/1000000)⟩, ⟨28, true, (5673/50000)⟩, ⟨589, true, (44001/125000)⟩, ⟨346, true, (171427/500000)⟩, ⟨289, true, (45383/100000)⟩, ⟨279, true, (389973/1000000)⟩, ⟨259, true, (350743/1000000)⟩, ⟨249, true, (455079/1000000)⟩, ⟨123, true, (354799/1000000)⟩, ⟨234, true, (353189/1000000)⟩, ⟨89, true, (16741/40000)⟩, ⟨79, true, (350363/1000000)⟩, ⟨49, true, (47773/125000)⟩, ⟨34, true, (422559/1000000)⟩, ⟨58, true, (70951/100000)⟩, ⟨57, false, (621269/1000000)⟩, ⟨237, true, (167189/1000000)⟩, ⟨179, true, (104173/1000000)⟩, ⟨127, true, (386189/1000000)⟩, ⟨16, true, (127159/1000000)⟩, ⟨579, true, (20751/125000)⟩, ⟨67, true, (50671/500000)⟩, ⟨57, true, (45407/125000)⟩, ⟨689, true, (173733/1000000)⟩, ⟨236, true, (168799/1000000)⟩, ⟨169, true, (24151/250000)⟩, ⟨45, true, (49067/125000)⟩, ⟨156, true, (75433/500000)⟩, ⟨27, true, (73481/500000)⟩, ⟨157, true, (107589/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 26, 29, 30, 31, 32, 35, 36, 37, 38, 42, 47, 51, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 16, [20, 61, 16, 62, 37], ⟨78, true, (151733/1000000)⟩⟩, ⟨.polynomial 17, [87, 9, 11, 73, 48], ⟨389, true, (6031/31250)⟩⟩, ⟨.polynomial 75, [73, 20, 33, 21, 4, 92, 59], ⟨369, true, (58673/500000)⟩⟩, ⟨.polynomial 76, [18, 28, 80, 95, 17, 93, 53], ⟨36, true, (145613/1000000)⟩⟩, ⟨.polynomial 22, [82, 28, 73, 26, 78, 88, 47], ⟨257, true, (25487/125000)⟩⟩, ⟨.polynomial 77, [82, 84, 76, 18, 14, 85, 56], ⟨146, true, (165353/1000000)⟩⟩, ⟨.polynomial 86, [67, 21, 16, 82, 17, 81, 48], ⟨278, true, (27011/200000)⟩⟩, ⟨.polynomial 26, [39, 78, 96, 84, 97, 81, 66], ⟨456, true, (20657/100000)⟩⟩]
def state42 : List Endpoint := [⟨456, true, (20657/100000)⟩, ⟨278, true, (27011/200000)⟩, ⟨146, true, (165353/1000000)⟩, ⟨257, true, (25487/125000)⟩, ⟨36, true, (145613/1000000)⟩, ⟨369, true, (58673/500000)⟩, ⟨389, true, (6031/31250)⟩, ⟨78, true, (151733/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 78, [97, 44, 35, 82, 36, 79, 67], ⟨567, true, (163457/1000000)⟩⟩, ⟨.polynomial 83, [104, 1, 14, 99, 103, 18, 69], ⟨246, true, (166643/1000000)⟩⟩, ⟨.polynomial 30, [104, 74, 30, 94, 17, 78, 57], ⟨47, true, (24823/200000)⟩⟩, ⟨.polynomial 87, [85, 95, 94, 87, 25, 79, 64], ⟨147, true, (2392/15625)⟩⟩, ⟨.polynomial 80, [96, 20, 23, 79, 25, 74, 59], ⟨479, true, (5393/40000)⟩⟩, ⟨.polynomial 32, [85, 38, 33, 84, 13, 46, 73], ⟨168, true, (27357/200000)⟩⟩, ⟨.polynomial 81, [34, 45, 22, 39, 17, 0, 68], ⟨156, true, (151421/1000000)⟩⟩, ⟨.polynomial 84, [89, 76, 78, 85, 17, 77, 55], ⟨178, true, (9327/100000)⟩⟩]
def state43 : List Endpoint := [⟨178, true, (9327/100000)⟩, ⟨156, true, (151421/1000000)⟩, ⟨168, true, (27357/200000)⟩, ⟨479, true, (5393/40000)⟩, ⟨147, true, (2392/15625)⟩, ⟨47, true, (24823/200000)⟩, ⟨246, true, (166643/1000000)⟩, ⟨567, true, (163457/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 35, [107, 77, 88, 33, 16, 42, 71], ⟨379, true, (1523/8000)⟩⟩, ⟨.polynomial 37, [13, 104, 14], ⟨39, true, (355959/1000000)⟩⟩, ⟨.polynomial 38, [108, 107, 10], ⟨45, true, (39257/100000)⟩⟩, ⟨.polynomial 39, [8, 18, 83], ⟨48, true, (23053/62500)⟩⟩, ⟨.polynomial 40, [45, 26, 6], ⟨18, true, (415777/1000000)⟩⟩, ⟨.polynomial 41, [27, 108, 50], ⟨89, true, (209283/500000)⟩⟩, ⟨.polynomial 43, [52, 101, 19], ⟨239, true, (75829/200000)⟩⟩, ⟨.polynomial 45, [107, 16, 87], ⟨248, true, (64211/200000)⟩⟩]
def state44 : List Endpoint := [⟨248, true, (64211/200000)⟩, ⟨239, true, (75829/200000)⟩, ⟨89, true, (209283/500000)⟩, ⟨18, true, (415777/1000000)⟩, ⟨48, true, (23053/62500)⟩, ⟨45, true, (39257/100000)⟩, ⟨39, true, (355959/1000000)⟩, ⟨379, true, (1523/8000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 47, [19, 17, 86], ⟨258, true, (431951/1000000)⟩⟩, ⟨.polynomial 48, [101, 8, 12], ⟨349, true, (2091/5000)⟩⟩, ⟨.polynomial 85, [61, 88, 10], ⟨158, true, (50181/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 31, 116, 23, 115, 29, 90], ⟨169, true, (19327/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [87, 99, 53, 24, 46, 2, 93], ⟨469, true, (49281/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 100, 54, 25, 28, 99, 13], ⟨678, true, (101393/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [88, 22, 119, 120, 10, 50], ⟨68, true, (151903/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [89, 23, 120, 121, 38, 7, 6], ⟨268, true, (187567/1000000)⟩⟩]
def state45 : List Endpoint := [⟨268, true, (187567/1000000)⟩, ⟨68, true, (151903/1000000)⟩, ⟨678, true, (101393/1000000)⟩, ⟨469, true, (49281/250000)⟩, ⟨169, true, (19327/200000)⟩, ⟨158, true, (50181/125000)⟩, ⟨349, true, (2091/5000)⟩, ⟨258, true, (431951/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [89, 26, 57, 122, 127, 47, 46], ⟨236, true, (6777/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [90, 27, 58, 123, 67, 117, 57], ⟨267, true, (141157/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [55, 25, 61, 123, 34, 106, 104], ⟨368, true, (129983/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [87, 106, 116, 2, 46, 18, 58], ⟨679, true, (39239/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [88, 107, 117, 3, 46, 34, 37], ⟨689, true, (2731/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [86, 101, 30, 121, 131, 18, 57], ⟨57, true, (72699/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [87, 102, 31, 122, 130, 128, 7], ⟨67, true, (50679/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [88, 103, 32, 123, 51, 105, 47], ⟨579, true, (166329/1000000)⟩⟩]
def state46 : List Endpoint := [⟨579, true, (166329/1000000)⟩, ⟨67, true, (50679/500000)⟩, ⟨57, true, (72699/200000)⟩, ⟨689, true, (2731/15625)⟩, ⟨679, true, (39239/250000)⟩, ⟨368, true, (129983/1000000)⟩, ⟨267, true, (141157/1000000)⟩, ⟨236, true, (6777/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨579, true, (166329/1000000)⟩, ⟨67, true, (50679/500000)⟩, ⟨57, true, (72699/200000)⟩, ⟨689, true, (2731/15625)⟩, ⟨679, true, (39239/250000)⟩, ⟨368, true, (129983/1000000)⟩, ⟨267, true, (141157/1000000)⟩, ⟨236, true, (6777/40000)⟩, ⟨268, true, (187567/1000000)⟩, ⟨68, true, (151903/1000000)⟩, ⟨678, true, (101393/1000000)⟩, ⟨469, true, (49281/250000)⟩, ⟨169, true, (19327/200000)⟩, ⟨158, true, (50181/125000)⟩, ⟨239, true, (75829/200000)⟩, ⟨89, true, (209283/500000)⟩, ⟨18, true, (415777/1000000)⟩, ⟨45, true, (39257/100000)⟩, ⟨39, true, (355959/1000000)⟩, ⟨156, true, (151421/1000000)⟩, ⟨168, true, (27357/200000)⟩, ⟨479, true, (5393/40000)⟩, ⟨147, true, (2392/15625)⟩, ⟨47, true, (24823/200000)⟩, ⟨246, true, (166643/1000000)⟩, ⟨36, true, (145613/1000000)⟩, ⟨369, true, (58673/500000)⟩, ⟨38, true, (473/4000)⟩, ⟨189, true, (23179/200000)⟩, ⟨139, true, (25419/200000)⟩, ⟨59, true, (141121/1000000)⟩, ⟨589, true, (44001/125000)⟩, ⟨346, true, (171427/500000)⟩, ⟨259, true, (350743/1000000)⟩, ⟨123, true, (354799/1000000)⟩, ⟨234, true, (353189/1000000)⟩, ⟨58, true, (70951/100000)⟩, ⟨27, true, (73481/500000)⟩, ⟨157, true, (107589/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 21, 22, 25, 26, 27, 28, 29, 30, 36, 37, 40, 41, 42, 43, 48, 49, 52, 54, 55, 60, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [51, 19, 84, 85, 87, 71, 22], ⟨467, true, (99799/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [50, 21, 9, 85, 34, 67, 32], ⟨569, true, (165183/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [50, 5, 84, 10, 98, 18, 93], ⟨16, true, (127257/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [50, 74, 79, 82, 37, 91, 89], ⟨127, true, (193283/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [48, 69, 77, 80, 33, 70, 32], ⟨179, true, (104289/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [47, 69, 26, 72, 40, 94, 19], ⟨237, true, (167749/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [48, 70, 27, 73, 38, 11, 32], ⟨367, true, (75353/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [47, 71, 7, 72, 101, 34, 25], ⟨37, true, (205679/1000000)⟩⟩]
def state47 : List Endpoint := [⟨37, true, (205679/1000000)⟩, ⟨367, true, (75353/500000)⟩, ⟨237, true, (167749/1000000)⟩, ⟨179, true, (104289/1000000)⟩, ⟨127, true, (193283/500000)⟩, ⟨16, true, (127257/1000000)⟩, ⟨569, true, (165183/1000000)⟩, ⟨467, true, (99799/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [48, 72, 8, 73, 66, 38], ⟨57, false, (124233/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [49, 73, 9, 74, 45, 24], ⟨78, true, (75869/500000)⟩⟩, ⟨.polynomial 54, [11, 20], ⟨58, true, (709601/1000000)⟩⟩, ⟨.polynomial 55, [3, 34, 90], ⟨34, true, (211397/500000)⟩⟩, ⟨.polynomial 56, [37, 9, 86], ⟨13, true, (36587/100000)⟩⟩, ⟨.polynomial 57, [36, 3, 80], ⟨48, true, (368853/1000000)⟩⟩, ⟨.polynomial 58, [107, 104, 25], ⟨49, true, (95781/250000)⟩⟩, ⟨.polynomial 59, [12, 24, 35], ⟨18, true, (83189/200000)⟩⟩]
def state48 : List Endpoint := [⟨18, true, (83189/200000)⟩, ⟨49, true, (95781/250000)⟩, ⟨48, true, (368853/1000000)⟩, ⟨13, true, (36587/100000)⟩, ⟨34, true, (211397/500000)⟩, ⟨58, true, (709601/1000000)⟩, ⟨78, true, (75869/500000)⟩, ⟨57, false, (124233/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 60, [17, 106, 20], ⟨79, true, (175657/500000)⟩⟩, ⟨.polynomial 61, [26, 107, 20], ⟨89, true, (419687/1000000)⟩⟩, ⟨.polynomial 62, [12, 105, 97], ⟨234, true, (353749/1000000)⟩⟩, ⟨.polynomial 63, [26, 103, 93], ⟨123, true, (14217/40000)⟩⟩, ⟨.polynomial 64, [44, 102, 31], ⟨249, true, (456767/1000000)⟩⟩, ⟨.polynomial 65, [106, 103, 19], ⟨259, true, (351183/1000000)⟩⟩, ⟨.polynomial 66, [28, 104, 26], ⟨279, true, (391113/1000000)⟩⟩, ⟨.polynomial 67, [31, 105, 26], ⟨289, true, (455351/1000000)⟩⟩]
def state49 : List Endpoint := [⟨289, true, (455351/1000000)⟩, ⟨279, true, (391113/1000000)⟩, ⟨259, true, (351183/1000000)⟩, ⟨249, true, (456767/1000000)⟩, ⟨123, true, (14217/40000)⟩, ⟨234, true, (353749/1000000)⟩, ⟨89, true, (419687/1000000)⟩, ⟨79, true, (175657/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 68, [103, 17, 23], ⟨346, true, (68701/200000)⟩⟩, ⟨.polynomial 70, [90, 25, 89], ⟨589, true, (352329/1000000)⟩⟩, ⟨.polynomial 2, [124, 15, 123, 53, 89], ⟨28, true, (11349/100000)⟩⟩, ⟨.polynomial 4, [120, 16, 13, 119, 88], ⟨68, true, (37979/250000)⟩⟩, ⟨.polynomial 71, [17, 119, 58, 12, 85], ⟨15, true, (142383/1000000)⟩⟩, ⟨.polynomial 6, [10, 106, 9, 110, 75], ⟨235, true, (4103/12500)⟩⟩, ⟨.polynomial 73, [111, 104, 5, 107, 76], ⟨356, true, (47647/200000)⟩⟩, ⟨.polynomial 74, [2, 5, 20, 97, 72], ⟨59, true, (70693/500000)⟩⟩]
def state50 : List Endpoint := [⟨59, true, (70693/500000)⟩, ⟨356, true, (47647/200000)⟩, ⟨235, true, (4103/12500)⟩, ⟨15, true, (142383/1000000)⟩, ⟨68, true, (37979/250000)⟩, ⟨28, true, (11349/100000)⟩, ⟨589, true, (352329/1000000)⟩, ⟨346, true, (68701/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨59, true, (70693/500000)⟩, ⟨356, true, (47647/200000)⟩, ⟨235, true, (4103/12500)⟩, ⟨68, true, (37979/250000)⟩, ⟨28, true, (11349/100000)⟩, ⟨589, true, (352329/1000000)⟩, ⟨346, true, (68701/200000)⟩, ⟨289, true, (455351/1000000)⟩, ⟨279, true, (391113/1000000)⟩, ⟨259, true, (351183/1000000)⟩, ⟨249, true, (456767/1000000)⟩, ⟨123, true, (14217/40000)⟩, ⟨234, true, (353749/1000000)⟩, ⟨89, true, (419687/1000000)⟩, ⟨79, true, (175657/500000)⟩, ⟨18, true, (83189/200000)⟩, ⟨49, true, (95781/250000)⟩, ⟨13, true, (36587/100000)⟩, ⟨34, true, (211397/500000)⟩, ⟨58, true, (709601/1000000)⟩, ⟨57, false, (124233/200000)⟩, ⟨237, true, (167749/1000000)⟩, ⟨179, true, (104289/1000000)⟩, ⟨127, true, (193283/500000)⟩, ⟨16, true, (127257/1000000)⟩, ⟨579, true, (166329/1000000)⟩, ⟨67, true, (50679/500000)⟩, ⟨57, true, (72699/200000)⟩, ⟨689, true, (2731/15625)⟩, ⟨236, true, (6777/40000)⟩, ⟨169, true, (19327/200000)⟩, ⟨158, true, (50181/125000)⟩, ⟨45, true, (39257/100000)⟩, ⟨156, true, (151421/1000000)⟩, ⟨27, true, (73481/500000)⟩, ⟨157, true, (107589/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 26, 27, 28, 29, 32, 33, 34, 35, 39, 44, 45, 49, 51, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 11, [17, 63, 88, 74, 56], ⟨139, true, (12719/100000)⟩⟩, ⟨.polynomial 12, [16, 64, 89, 32, 57], ⟨189, true, (115981/1000000)⟩⟩, ⟨.polynomial 15, [6, 74, 21, 88, 49], ⟨38, true, (11827/100000)⟩⟩, ⟨.polynomial 16, [22, 64, 16, 65, 40], ⟨78, true, (151901/1000000)⟩⟩, ⟨.polynomial 17, [90, 9, 11, 76, 51], ⟨389, true, (96771/500000)⟩⟩, ⟨.polynomial 75, [76, 21, 35, 23, 4, 95, 62], ⟨369, true, (58761/500000)⟩⟩, ⟨.polynomial 76, [18, 30, 83, 98, 17, 96, 56], ⟨36, true, (145801/1000000)⟩⟩, ⟨.polynomial 22, [85, 30, 76, 28, 81, 91, 50], ⟨257, true, (204097/1000000)⟩⟩]
def state51 : List Endpoint := [⟨257, true, (204097/1000000)⟩, ⟨36, true, (145801/1000000)⟩, ⟨369, true, (58761/500000)⟩, ⟨389, true, (96771/500000)⟩, ⟨78, true, (151901/1000000)⟩, ⟨38, true, (11827/100000)⟩, ⟨189, true, (115981/1000000)⟩, ⟨139, true, (12719/100000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 77, [85, 87, 79, 18, 14, 88, 59], ⟨146, true, (41411/250000)⟩⟩, ⟨.polynomial 86, [70, 21, 16, 85, 17, 84, 51], ⟨278, true, (67709/500000)⟩⟩, ⟨.polynomial 26, [42, 81, 99, 87, 100, 84, 69], ⟨456, true, (8263/40000)⟩⟩, ⟨.polynomial 78, [100, 47, 37, 85, 38, 82, 70], ⟨567, true, (10219/62500)⟩⟩, ⟨.polynomial 83, [107, 1, 14, 102, 106, 18, 72], ⟨246, true, (166909/1000000)⟩⟩, ⟨.polynomial 30, [107, 77, 32, 97, 17, 81, 60], ⟨47, true, (124129/1000000)⟩⟩, ⟨.polynomial 87, [88, 98, 97, 90, 25, 82, 67], ⟨147, true, (76583/500000)⟩⟩, ⟨.polynomial 80, [99, 20, 23, 82, 25, 77, 62], ⟨479, true, (6759/50000)⟩⟩]
def state52 : List Endpoint := [⟨479, true, (6759/50000)⟩, ⟨147, true, (76583/500000)⟩, ⟨47, true, (124129/1000000)⟩, ⟨246, true, (166909/1000000)⟩, ⟨567, true, (10219/62500)⟩, ⟨456, true, (8263/40000)⟩, ⟨278, true, (67709/500000)⟩, ⟨146, true, (41411/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 32, [88, 40, 35, 87, 13, 49, 76], ⟨168, true, (27381/200000)⟩⟩, ⟨.polynomial 81, [36, 47, 22, 41, 17, 0, 71], ⟨156, true, (151603/1000000)⟩⟩, ⟨.polynomial 84, [92, 79, 81, 88, 17, 80, 58], ⟨178, true, (46641/500000)⟩⟩, ⟨.polynomial 35, [110, 80, 91, 33, 16, 44, 74], ⟨379, true, (7629/40000)⟩⟩, ⟨.polynomial 37, [13, 107, 14], ⟨39, true, (356323/1000000)⟩⟩, ⟨.polynomial 38, [111, 110, 10], ⟨45, true, (15703/40000)⟩⟩, ⟨.polynomial 39, [8, 18, 86], ⟨48, true, (36903/100000)⟩⟩, ⟨.polynomial 40, [47, 26, 6], ⟨18, true, (208039/500000)⟩⟩]
def state53 : List Endpoint := [⟨18, true, (208039/500000)⟩, ⟨48, true, (36903/100000)⟩, ⟨45, true, (15703/40000)⟩, ⟨39, true, (356323/1000000)⟩, ⟨379, true, (7629/40000)⟩, ⟨178, true, (46641/500000)⟩, ⟨156, true, (151603/1000000)⟩, ⟨168, true, (27381/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 41, [27, 111, 52], ⟨89, true, (4197/10000)⟩⟩, ⟨.polynomial 43, [54, 104, 19], ⟨239, true, (379947/1000000)⟩⟩, ⟨.polynomial 45, [110, 16, 90], ⟨248, true, (160709/500000)⟩⟩, ⟨.polynomial 47, [19, 17, 89], ⟨258, true, (86503/200000)⟩⟩, ⟨.polynomial 48, [104, 8, 12], ⟨349, true, (83781/200000)⟩⟩, ⟨.polynomial 85, [64, 91, 10], ⟨158, true, (20073/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [90, 31, 119, 23, 118, 29, 93], ⟨169, true, (19329/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [90, 102, 55, 24, 47, 2, 96], ⟨469, true, (197443/1000000)⟩⟩]
def state54 : List Endpoint := [⟨469, true, (197443/1000000)⟩, ⟨169, true, (19329/200000)⟩, ⟨158, true, (20073/50000)⟩, ⟨349, true, (83781/200000)⟩, ⟨258, true, (86503/200000)⟩, ⟨248, true, (160709/500000)⟩, ⟨239, true, (379947/1000000)⟩, ⟨89, true, (4197/10000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [91, 103, 56, 25, 28, 102, 13], ⟨678, true, (5071/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [91, 22, 122, 123, 10, 52], ⟨68, true, (151941/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [92, 23, 123, 124, 38, 7, 6], ⟨268, true, (187719/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [92, 26, 59, 125, 130, 47, 46], ⟨236, true, (5301/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [93, 27, 60, 126, 70, 120, 59], ⟨267, true, (17653/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [57, 25, 63, 126, 34, 109, 107], ⟨368, true, (130001/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [90, 109, 119, 2, 46, 18, 60], ⟨679, true, (157251/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [91, 110, 120, 3, 46, 34, 37], ⟨689, true, (175139/1000000)⟩⟩]
def state55 : List Endpoint := [⟨689, true, (175139/1000000)⟩, ⟨679, true, (157251/1000000)⟩, ⟨368, true, (130001/1000000)⟩, ⟨267, true, (17653/125000)⟩, ⟨236, true, (5301/31250)⟩, ⟨268, true, (187719/1000000)⟩, ⟨68, true, (151941/1000000)⟩, ⟨678, true, (5071/50000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨689, true, (175139/1000000)⟩, ⟨679, true, (157251/1000000)⟩, ⟨368, true, (130001/1000000)⟩, ⟨267, true, (17653/125000)⟩, ⟨236, true, (5301/31250)⟩, ⟨268, true, (187719/1000000)⟩, ⟨68, true, (151941/1000000)⟩, ⟨678, true, (5071/50000)⟩, ⟨469, true, (197443/1000000)⟩, ⟨169, true, (19329/200000)⟩, ⟨158, true, (20073/50000)⟩, ⟨239, true, (379947/1000000)⟩, ⟨89, true, (4197/10000)⟩, ⟨18, true, (208039/500000)⟩, ⟨45, true, (15703/40000)⟩, ⟨39, true, (356323/1000000)⟩, ⟨156, true, (151603/1000000)⟩, ⟨168, true, (27381/200000)⟩, ⟨479, true, (6759/50000)⟩, ⟨147, true, (76583/500000)⟩, ⟨47, true, (124129/1000000)⟩, ⟨246, true, (166909/1000000)⟩, ⟨278, true, (67709/500000)⟩, ⟨36, true, (145801/1000000)⟩, ⟨369, true, (58761/500000)⟩, ⟨38, true, (11827/100000)⟩, ⟨189, true, (115981/1000000)⟩, ⟨139, true, (12719/100000)⟩, ⟨59, true, (70693/500000)⟩, ⟨589, true, (352329/1000000)⟩, ⟨346, true, (68701/200000)⟩, ⟨259, true, (351183/1000000)⟩, ⟨123, true, (14217/40000)⟩, ⟨234, true, (353749/1000000)⟩, ⟨58, true, (709601/1000000)⟩, ⟨27, true, (73481/500000)⟩, ⟨157, true, (107589/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 18, 19, 22, 23, 24, 25, 26, 27, 30, 33, 34, 37, 38, 39, 40, 45, 46, 49, 51, 52, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [50, 65, 22, 85, 95, 14, 34], ⟨57, true, (90893/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [51, 66, 23, 86, 94, 92, 7], ⟨67, true, (25341/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [52, 67, 24, 87, 33, 69, 31], ⟨579, true, (166437/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [52, 19, 85, 86, 88, 72, 22], ⟨467, true, (3119/31250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [51, 21, 9, 86, 35, 68, 33], ⟨569, true, (16533/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [51, 5, 85, 10, 99, 18, 94], ⟨16, true, (127289/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [51, 75, 80, 83, 38, 92, 90], ⟨127, true, (386691/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [49, 70, 78, 81, 34, 71, 33], ⟨179, true, (4173/40000)⟩⟩]
def state56 : List Endpoint := [⟨179, true, (4173/40000)⟩, ⟨127, true, (386691/1000000)⟩, ⟨16, true, (127289/1000000)⟩, ⟨569, true, (16533/100000)⟩, ⟨467, true, (3119/31250)⟩, ⟨579, true, (166437/1000000)⟩, ⟨67, true, (25341/250000)⟩, ⟨57, true, (90893/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [48, 70, 26, 73, 41, 95, 19], ⟨237, true, (2624/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [49, 71, 27, 74, 39, 11, 33], ⟨367, true, (75461/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [48, 72, 7, 73, 102, 35, 25], ⟨37, true, (102871/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [49, 73, 8, 74, 67, 39], ⟨57, false, (62113/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [50, 74, 9, 75, 46, 24], ⟨78, true, (151903/1000000)⟩⟩, ⟨.polynomial 54, [11, 20], ⟨58, true, (354817/500000)⟩⟩, ⟨.polynomial 55, [3, 34, 91], ⟨34, true, (422871/1000000)⟩⟩, ⟨.polynomial 56, [38, 9, 87], ⟨13, true, (36609/100000)⟩⟩]
def state57 : List Endpoint := [⟨13, true, (36609/100000)⟩, ⟨34, true, (422871/1000000)⟩, ⟨58, true, (354817/500000)⟩, ⟨78, true, (151903/1000000)⟩, ⟨57, false, (62113/100000)⟩, ⟨37, true, (102871/500000)⟩, ⟨367, true, (75461/500000)⟩, ⟨237, true, (2624/15625)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 57, [36, 3, 81], ⟨48, true, (46129/125000)⟩⟩, ⟨.polynomial 58, [108, 105, 25], ⟨49, true, (383443/1000000)⟩⟩, ⟨.polynomial 59, [12, 24, 35], ⟨18, true, (83227/200000)⟩⟩, ⟨.polynomial 60, [17, 107, 20], ⟨79, true, (70323/200000)⟩⟩, ⟨.polynomial 61, [26, 108, 20], ⟨89, true, (5251/12500)⟩⟩, ⟨.polynomial 62, [12, 106, 98], ⟨234, true, (22121/62500)⟩⟩, ⟨.polynomial 63, [26, 104, 94], ⟨123, true, (22227/62500)⟩⟩, ⟨.polynomial 64, [44, 103, 31], ⟨249, true, (57169/125000)⟩⟩]
def state58 : List Endpoint := [⟨249, true, (57169/125000)⟩, ⟨123, true, (22227/62500)⟩, ⟨234, true, (22121/62500)⟩, ⟨89, true, (5251/12500)⟩, ⟨79, true, (70323/200000)⟩, ⟨18, true, (83227/200000)⟩, ⟨49, true, (383443/1000000)⟩, ⟨48, true, (46129/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 65, [107, 104, 19], ⟨259, true, (35133/100000)⟩⟩, ⟨.polynomial 66, [28, 105, 26], ⟨279, true, (15659/40000)⟩⟩, ⟨.polynomial 67, [31, 106, 26], ⟨289, true, (227929/500000)⟩⟩, ⟨.polynomial 68, [104, 17, 23], ⟨346, true, (34373/100000)⟩⟩, ⟨.polynomial 70, [91, 25, 90], ⟨589, true, (352437/1000000)⟩⟩, ⟨.polynomial 2, [125, 15, 124, 54, 90], ⟨28, true, (227/2000)⟩⟩, ⟨.polynomial 4, [121, 16, 13, 120, 89], ⟨68, true, (75973/500000)⟩⟩, ⟨.polynomial 71, [17, 120, 59, 12, 86], ⟨15, true, (8909/62500)⟩⟩]
def state59 : List Endpoint := [⟨15, true, (8909/62500)⟩, ⟨68, true, (75973/500000)⟩, ⟨28, true, (227/2000)⟩, ⟨589, true, (352437/1000000)⟩, ⟨346, true, (34373/100000)⟩, ⟨289, true, (227929/500000)⟩, ⟨279, true, (15659/40000)⟩, ⟨259, true, (35133/100000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨15, true, (8909/62500)⟩, ⟨68, true, (75973/500000)⟩, ⟨28, true, (227/2000)⟩, ⟨589, true, (352437/1000000)⟩, ⟨346, true, (34373/100000)⟩, ⟨289, true, (227929/500000)⟩, ⟨279, true, (15659/40000)⟩, ⟨259, true, (35133/100000)⟩, ⟨249, true, (57169/125000)⟩, ⟨123, true, (22227/62500)⟩, ⟨234, true, (22121/62500)⟩, ⟨89, true, (5251/12500)⟩, ⟨79, true, (70323/200000)⟩, ⟨18, true, (83227/200000)⟩, ⟨49, true, (383443/1000000)⟩, ⟨13, true, (36609/100000)⟩, ⟨34, true, (422871/1000000)⟩, ⟨58, true, (354817/500000)⟩, ⟨57, false, (62113/100000)⟩, ⟨237, true, (2624/15625)⟩, ⟨179, true, (4173/40000)⟩, ⟨127, true, (386691/1000000)⟩, ⟨16, true, (127289/1000000)⟩, ⟨579, true, (166437/1000000)⟩, ⟨67, true, (25341/250000)⟩, ⟨57, true, (90893/250000)⟩, ⟨236, true, (5301/31250)⟩, ⟨169, true, (19329/200000)⟩, ⟨158, true, (20073/50000)⟩, ⟨45, true, (15703/40000)⟩, ⟨156, true, (151603/1000000)⟩, ⟨27, true, (73481/500000)⟩, ⟨157, true, (107589/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 23, 24, 25, 26, 29, 30, 31, 36, 41, 42, 46, 48, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 6, [10, 71, 9, 75, 40], ⟨235, true, (328419/1000000)⟩⟩, ⟨.polynomial 73, [76, 69, 5, 72, 41], ⟨356, true, (238371/1000000)⟩⟩, ⟨.polynomial 74, [2, 5, 19, 62, 37], ⟨59, true, (141477/1000000)⟩⟩, ⟨.polynomial 11, [18, 63, 88, 74, 56], ⟨139, true, (127221/1000000)⟩⟩, ⟨.polynomial 12, [17, 64, 89, 32, 57], ⟨189, true, (11601/100000)⟩⟩, ⟨.polynomial 15, [7, 74, 22, 88, 49], ⟨38, true, (118277/1000000)⟩⟩, ⟨.polynomial 16, [23, 64, 17, 65, 40], ⟨78, true, (151959/1000000)⟩⟩, ⟨.polynomial 17, [90, 10, 12, 76, 51], ⟨389, true, (96863/500000)⟩⟩]
def state60 : List Endpoint := [⟨389, true, (96863/500000)⟩, ⟨78, true, (151959/1000000)⟩, ⟨38, true, (118277/1000000)⟩, ⟨189, true, (11601/100000)⟩, ⟨139, true, (127221/1000000)⟩, ⟨59, true, (141477/1000000)⟩, ⟨356, true, (238371/1000000)⟩, ⟨235, true, (328419/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 75, [76, 22, 35, 24, 4, 95, 62], ⟨369, true, (117581/1000000)⟩⟩, ⟨.polynomial 76, [19, 31, 83, 98, 18, 96, 56], ⟨36, true, (145863/1000000)⟩⟩, ⟨.polynomial 22, [85, 31, 76, 29, 81, 91, 50], ⟨257, true, (51041/250000)⟩⟩, ⟨.polynomial 77, [85, 87, 79, 19, 15, 88, 59], ⟨146, true, (10359/62500)⟩⟩, ⟨.polynomial 86, [70, 22, 17, 85, 18, 84, 51], ⟨278, true, (135537/1000000)⟩⟩, ⟨.polynomial 26, [42, 81, 99, 87, 100, 84, 69], ⟨456, true, (12911/62500)⟩⟩, ⟨.polynomial 78, [100, 47, 38, 85, 39, 82, 70], ⟨567, true, (511/3125)⟩⟩, ⟨.polynomial 83, [107, 1, 14, 102, 106, 19, 72], ⟨246, true, (167/1000)⟩⟩]
def state61 : List Endpoint := [⟨246, true, (167/1000)⟩, ⟨567, true, (511/3125)⟩, ⟨456, true, (12911/62500)⟩, ⟨278, true, (135537/1000000)⟩, ⟨146, true, (10359/62500)⟩, ⟨257, true, (51041/250000)⟩, ⟨36, true, (145863/1000000)⟩, ⟨369, true, (117581/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 30, [107, 77, 33, 97, 18, 81, 60], ⟨47, true, (62067/500000)⟩⟩, ⟨.polynomial 87, [88, 98, 97, 90, 26, 82, 67], ⟨147, true, (19149/125000)⟩⟩, ⟨.polynomial 80, [99, 21, 24, 82, 26, 77, 62], ⟨479, true, (135299/1000000)⟩⟩, ⟨.polynomial 32, [88, 41, 36, 87, 13, 49, 76], ⟨168, true, (8559/62500)⟩⟩, ⟨.polynomial 81, [37, 47, 23, 42, 17, 0, 71], ⟨156, true, (151663/1000000)⟩⟩, ⟨.polynomial 84, [92, 79, 81, 88, 17, 80, 58], ⟨178, true, (46643/500000)⟩⟩, ⟨.polynomial 35, [110, 80, 91, 34, 16, 45, 74], ⟨379, true, (190837/1000000)⟩⟩, ⟨.polynomial 37, [13, 107, 14], ⟨39, true, (89111/250000)⟩⟩]
def state62 : List Endpoint := [⟨39, true, (89111/250000)⟩, ⟨379, true, (190837/1000000)⟩, ⟨178, true, (46643/500000)⟩, ⟨156, true, (151663/1000000)⟩, ⟨168, true, (8559/62500)⟩, ⟨479, true, (135299/1000000)⟩, ⟨147, true, (19149/125000)⟩, ⟨47, true, (62067/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 38, [111, 110, 10], ⟨45, true, (6134/15625)⟩⟩, ⟨.polynomial 39, [8, 18, 86], ⟨48, true, (369093/1000000)⟩⟩, ⟨.polynomial 40, [48, 27, 6], ⟨18, true, (416179/1000000)⟩⟩, ⟨.polynomial 43, [53, 103, 18], ⟨239, true, (380213/1000000)⟩⟩, ⟨.polynomial 45, [109, 15, 89], ⟨248, true, (321537/1000000)⟩⟩, ⟨.polynomial 47, [18, 16, 88], ⟨258, true, (432701/1000000)⟩⟩, ⟨.polynomial 48, [103, 7, 11], ⟨349, true, (6549/15625)⟩⟩, ⟨.polynomial 85, [63, 90, 9], ⟨158, true, (50183/125000)⟩⟩]
def state63 : List Endpoint := [⟨158, true, (50183/125000)⟩, ⟨349, true, (6549/15625)⟩, ⟨258, true, (432701/1000000)⟩, ⟨248, true, (321537/1000000)⟩, ⟨239, true, (380213/1000000)⟩, ⟨18, true, (416179/1000000)⟩, ⟨48, true, (369093/1000000)⟩, ⟨45, true, (6134/15625)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [89, 30, 118, 22, 117, 28, 92], ⟨169, true, (12081/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [89, 101, 55, 23, 47, 2, 95], ⟨469, true, (197549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [90, 102, 56, 24, 27, 101, 12], ⟨678, true, (101429/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [90, 21, 121, 122, 9, 52], ⟨68, true, (30391/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [91, 22, 122, 123, 38, 7, 6], ⟨268, true, (187769/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [91, 25, 59, 124, 129, 47, 46], ⟨236, true, (1697/10000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [92, 26, 60, 125, 69, 119, 59], ⟨267, true, (141247/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [57, 24, 63, 125, 33, 108, 106], ⟨368, true, (16251/125000)⟩⟩]
def state64 : List Endpoint := [⟨368, true, (16251/125000)⟩, ⟨267, true, (141247/1000000)⟩, ⟨236, true, (1697/10000)⟩, ⟨268, true, (187769/1000000)⟩, ⟨68, true, (30391/200000)⟩, ⟨678, true, (101429/1000000)⟩, ⟨469, true, (197549/1000000)⟩, ⟨169, true, (12081/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨368, true, (16251/125000)⟩, ⟨267, true, (141247/1000000)⟩, ⟨236, true, (1697/10000)⟩, ⟨268, true, (187769/1000000)⟩, ⟨68, true, (30391/200000)⟩, ⟨678, true, (101429/1000000)⟩, ⟨469, true, (197549/1000000)⟩, ⟨169, true, (12081/125000)⟩, ⟨158, true, (50183/125000)⟩, ⟨239, true, (380213/1000000)⟩, ⟨18, true, (416179/1000000)⟩, ⟨48, true, (369093/1000000)⟩, ⟨45, true, (6134/15625)⟩, ⟨39, true, (89111/250000)⟩, ⟨379, true, (190837/1000000)⟩, ⟨156, true, (151663/1000000)⟩, ⟨168, true, (8559/62500)⟩, ⟨479, true, (135299/1000000)⟩, ⟨147, true, (19149/125000)⟩, ⟨47, true, (62067/500000)⟩, ⟨246, true, (167/1000)⟩, ⟨456, true, (12911/62500)⟩, ⟨278, true, (135537/1000000)⟩, ⟨36, true, (145863/1000000)⟩, ⟨369, true, (117581/1000000)⟩, ⟨389, true, (96863/500000)⟩, ⟨38, true, (118277/1000000)⟩, ⟨189, true, (11601/100000)⟩, ⟨139, true, (127221/1000000)⟩, ⟨59, true, (141477/1000000)⟩, ⟨589, true, (352437/1000000)⟩, ⟨346, true, (34373/100000)⟩, ⟨289, true, (227929/500000)⟩, ⟨279, true, (15659/40000)⟩, ⟨259, true, (35133/100000)⟩, ⟨123, true, (22227/62500)⟩, ⟨234, true, (22121/62500)⟩, ⟨58, true, (354817/500000)⟩, ⟨179, true, (4173/40000)⟩, ⟨27, true, (73481/500000)⟩, ⟨157, true, (107589/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 30, 31, 32, 34, 35, 36, 37, 43, 44, 45, 46, 47, 49, 50, 57, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [57, 76, 86, 2, 33, 14, 38], ⟨679, true, (4917/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [58, 77, 87, 3, 33, 26, 28], ⟨689, true, (87629/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [56, 71, 24, 91, 101, 14, 39], ⟨57, true, (363597/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [57, 72, 25, 92, 100, 98, 7], ⟨67, true, (50683/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [58, 73, 26, 93, 38, 75, 34], ⟨579, true, (166473/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [58, 20, 91, 92, 94, 78, 23], ⟨467, true, (99811/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [57, 22, 9, 92, 40, 74, 36], ⟨569, true, (165379/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [57, 5, 91, 10, 105, 17, 100], ⟨16, true, (1273/10000)⟩⟩]
def state65 : List Endpoint := [⟨16, true, (1273/10000)⟩, ⟨569, true, (165379/1000000)⟩, ⟨467, true, (99811/1000000)⟩, ⟨579, true, (166473/1000000)⟩, ⟨67, true, (50683/500000)⟩, ⟨57, true, (363597/1000000)⟩, ⟨689, true, (87629/500000)⟩, ⟨679, true, (4917/31250)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [57, 81, 86, 89, 43, 98, 96], ⟨127, true, (96683/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [55, 76, 84, 87, 37, 77, 36], ⟨179, true, (6521/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [54, 76, 27, 79, 46, 101, 19], ⟨237, true, (83999/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [55, 77, 28, 80, 42, 11, 35], ⟨367, true, (37749/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [54, 78, 7, 79, 108, 38, 25], ⟨37, true, (51441/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [55, 79, 8, 80, 73, 42], ⟨57, false, (621117/1000000)⟩⟩, ⟨.polynomial 54, [10, 19], ⟨58, true, (141929/200000)⟩⟩, ⟨.polynomial 55, [2, 34, 96], ⟨34, true, (211449/500000)⟩⟩]
def state66 : List Endpoint := [⟨34, true, (211449/500000)⟩, ⟨58, true, (141929/200000)⟩, ⟨57, false, (621117/1000000)⟩, ⟨37, true, (51441/250000)⟩, ⟨367, true, (37749/250000)⟩, ⟨237, true, (83999/500000)⟩, ⟨179, true, (6521/62500)⟩, ⟨127, true, (96683/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 56, [39, 8, 92], ⟨13, true, (366163/1000000)⟩⟩, ⟨.polynomial 58, [112, 109, 23], ⟨49, true, (383549/1000000)⟩⟩, ⟨.polynomial 59, [10, 22, 34], ⟨18, true, (416199/1000000)⟩⟩, ⟨.polynomial 60, [15, 111, 18], ⟨79, true, (35171/100000)⟩⟩, ⟨.polynomial 61, [24, 112, 18], ⟨89, true, (420213/1000000)⟩⟩, ⟨.polynomial 62, [10, 110, 102], ⟨234, true, (176999/500000)⟩⟩, ⟨.polynomial 63, [24, 108, 98], ⟨123, true, (3557/10000)⟩⟩, ⟨.polynomial 64, [43, 107, 29], ⟨249, true, (457549/1000000)⟩⟩]
def state67 : List Endpoint := [⟨249, true, (457549/1000000)⟩, ⟨123, true, (3557/10000)⟩, ⟨234, true, (176999/500000)⟩, ⟨89, true, (420213/1000000)⟩, ⟨79, true, (35171/100000)⟩, ⟨18, true, (416199/1000000)⟩, ⟨49, true, (383549/1000000)⟩, ⟨13, true, (366163/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 65, [111, 108, 17], ⟨259, true, (351379/1000000)⟩⟩, ⟨.polynomial 66, [26, 109, 24], ⟨279, true, (391591/1000000)⟩⟩, ⟨.polynomial 67, [29, 110, 24], ⟨289, true, (456027/1000000)⟩⟩, ⟨.polynomial 68, [108, 15, 21], ⟨346, true, (343807/1000000)⟩⟩, ⟨.polynomial 70, [95, 23, 94], ⟨589, true, (352473/1000000)⟩⟩, ⟨.polynomial 2, [129, 14, 128, 55, 94], ⟨28, true, (3547/31250)⟩⟩, ⟨.polynomial 4, [125, 15, 41, 124, 93], ⟨68, true, (37989/250000)⟩⟩, ⟨.polynomial 71, [16, 124, 60, 12, 90], ⟨15, true, (71299/500000)⟩⟩]
def state68 : List Endpoint := [⟨15, true, (71299/500000)⟩, ⟨68, true, (37989/250000)⟩, ⟨28, true, (3547/31250)⟩, ⟨589, true, (352473/1000000)⟩, ⟨346, true, (343807/1000000)⟩, ⟨289, true, (456027/1000000)⟩, ⟨279, true, (391591/1000000)⟩, ⟨259, true, (351379/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨15, true, (71299/500000)⟩, ⟨68, true, (37989/250000)⟩, ⟨28, true, (3547/31250)⟩, ⟨589, true, (352473/1000000)⟩, ⟨346, true, (343807/1000000)⟩, ⟨289, true, (456027/1000000)⟩, ⟨279, true, (391591/1000000)⟩, ⟨259, true, (351379/1000000)⟩, ⟨249, true, (457549/1000000)⟩, ⟨123, true, (3557/10000)⟩, ⟨234, true, (176999/500000)⟩, ⟨89, true, (420213/1000000)⟩, ⟨79, true, (35171/100000)⟩, ⟨18, true, (416199/1000000)⟩, ⟨49, true, (383549/1000000)⟩, ⟨13, true, (366163/1000000)⟩, ⟨34, true, (211449/500000)⟩, ⟨58, true, (141929/200000)⟩, ⟨57, false, (621117/1000000)⟩, ⟨237, true, (83999/500000)⟩, ⟨179, true, (6521/62500)⟩, ⟨127, true, (96683/250000)⟩, ⟨16, true, (1273/10000)⟩, ⟨579, true, (166473/1000000)⟩, ⟨67, true, (50683/500000)⟩, ⟨57, true, (363597/1000000)⟩, ⟨236, true, (1697/10000)⟩, ⟨169, true, (12081/125000)⟩, ⟨158, true, (50183/125000)⟩, ⟨156, true, (151663/1000000)⟩, ⟨456, true, (12911/62500)⟩, ⟨27, true, (73481/500000)⟩, ⟨157, true, (107589/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨158, false, (20539229381/25000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 27, 28, 29, 34, 39, 40, 47, 53, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 6, [10, 70, 9, 74, 39], ⟨235, true, (328479/1000000)⟩⟩, ⟨.polynomial 73, [75, 68, 5, 71, 40], ⟨356, true, (119209/500000)⟩⟩, ⟨.polynomial 74, [2, 5, 19, 61, 37], ⟨59, true, (35377/250000)⟩⟩, ⟨.polynomial 11, [18, 62, 87, 73, 55], ⟨139, true, (127231/1000000)⟩⟩, ⟨.polynomial 12, [17, 63, 88, 32, 56], ⟨189, true, (116019/1000000)⟩⟩, ⟨.polynomial 15, [7, 73, 22, 87, 48], ⟨38, true, (2957/25000)⟩⟩, ⟨.polynomial 16, [23, 63, 17, 64, 40], ⟨78, true, (75989/500000)⟩⟩, ⟨.polynomial 17, [89, 10, 12, 75, 50], ⟨389, true, (193787/1000000)⟩⟩]
def state69 : List Endpoint := [⟨389, true, (193787/1000000)⟩, ⟨78, true, (75989/500000)⟩, ⟨38, true, (2957/25000)⟩, ⟨189, true, (116019/1000000)⟩, ⟨139, true, (127231/1000000)⟩, ⟨59, true, (35377/250000)⟩, ⟨356, true, (119209/500000)⟩, ⟨235, true, (328479/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 75, [75, 22, 35, 24, 4, 94, 61], ⟨369, true, (147/1250)⟩⟩, ⟨.polynomial 76, [19, 31, 82, 97, 18, 95, 55], ⟨36, true, (145883/1000000)⟩⟩, ⟨.polynomial 22, [84, 31, 75, 29, 80, 90, 49], ⟨257, true, (102093/500000)⟩⟩, ⟨.polynomial 77, [84, 86, 78, 19, 15, 87, 58], ⟨146, true, (82889/500000)⟩⟩, ⟨.polynomial 86, [69, 22, 17, 84, 18, 83, 50], ⟨278, true, (16947/125000)⟩⟩, ⟨.polynomial 78, [98, 46, 37, 83, 38, 80, 68], ⟨567, true, (6541/40000)⟩⟩, ⟨.polynomial 83, [105, 44, 13, 100, 104, 18, 70], ⟨246, true, (167031/1000000)⟩⟩, ⟨.polynomial 30, [105, 75, 32, 95, 17, 79, 58], ⟨47, true, (24827/200000)⟩⟩]
def state70 : List Endpoint := [⟨47, true, (24827/200000)⟩, ⟨246, true, (167031/1000000)⟩, ⟨567, true, (6541/40000)⟩, ⟨278, true, (16947/125000)⟩, ⟨146, true, (82889/500000)⟩, ⟨257, true, (102093/500000)⟩, ⟨36, true, (145883/1000000)⟩, ⟨369, true, (147/1250)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 87, [86, 96, 95, 88, 25, 80, 65], ⟨147, true, (383/2500)⟩⟩, ⟨.polynomial 80, [97, 20, 23, 80, 25, 75, 60], ⟨479, true, (67669/500000)⟩⟩, ⟨.polynomial 32, [86, 40, 35, 85, 12, 47, 74], ⟨168, true, (68479/500000)⟩⟩, ⟨.polynomial 81, [36, 46, 22, 41, 16, 0, 69], ⟨156, true, (37921/250000)⟩⟩, ⟨.polynomial 84, [90, 77, 79, 86, 16, 78, 57], ⟨178, true, (93287/1000000)⟩⟩, ⟨.polynomial 35, [108, 78, 89, 33, 15, 44, 72], ⟨379, true, (190873/1000000)⟩⟩, ⟨.polynomial 37, [12, 105, 13], ⟨39, true, (356483/1000000)⟩⟩, ⟨.polynomial 39, [7, 16, 83], ⟨48, true, (369113/1000000)⟩⟩]
def state71 : List Endpoint := [⟨48, true, (369113/1000000)⟩, ⟨39, true, (356483/1000000)⟩, ⟨379, true, (190873/1000000)⟩, ⟨178, true, (93287/1000000)⟩, ⟨156, true, (37921/250000)⟩, ⟨168, true, (68479/500000)⟩, ⟨479, true, (67669/500000)⟩, ⟨147, true, (383/2500)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 40, [46, 25, 5], ⟨18, true, (208107/500000)⟩⟩, ⟨.polynomial 43, [51, 100, 16], ⟨239, true, (3803/10000)⟩⟩, ⟨.polynomial 45, [106, 13, 86], ⟨248, true, (40197/125000)⟩⟩, ⟨.polynomial 47, [16, 14, 85], ⟨258, true, (216381/500000)⟩⟩, ⟨.polynomial 48, [100, 6, 10], ⟨349, true, (419211/1000000)⟩⟩, ⟨.polynomial 85, [61, 87, 8], ⟨158, true, (80293/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 28, 115, 20, 114, 26, 89], ⟨169, true, (1933/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [86, 98, 53, 21, 45, 2, 92], ⟨469, true, (12349/62500)⟩⟩]
def state72 : List Endpoint := [⟨469, true, (12349/62500)⟩, ⟨169, true, (1933/20000)⟩, ⟨158, true, (80293/200000)⟩, ⟨349, true, (419211/1000000)⟩, ⟨258, true, (216381/500000)⟩, ⟨248, true, (40197/125000)⟩, ⟨239, true, (3803/10000)⟩, ⟨18, true, (208107/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [87, 99, 54, 22, 25, 98, 11], ⟨678, true, (12679/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [87, 63, 118, 119, 9, 50], ⟨68, true, (151959/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [88, 64, 119, 120, 36, 7, 6], ⟨268, true, (93893/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [88, 23, 57, 121, 126, 45, 44], ⟨236, true, (169723/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [89, 24, 58, 122, 67, 116, 57], ⟨267, true, (28251/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [55, 23, 61, 122, 31, 105, 103], ⟨368, true, (13001/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [86, 105, 115, 2, 44, 16, 58], ⟨679, true, (157373/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [87, 106, 116, 3, 44, 31, 34], ⟨689, true, (175297/1000000)⟩⟩]
def state73 : List Endpoint := [⟨689, true, (175297/1000000)⟩, ⟨679, true, (157373/1000000)⟩, ⟨368, true, (13001/100000)⟩, ⟨267, true, (28251/200000)⟩, ⟨236, true, (169723/1000000)⟩, ⟨268, true, (93893/500000)⟩, ⟨68, true, (151959/1000000)⟩, ⟨678, true, (12679/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨689, true, (175297/1000000)⟩, ⟨679, true, (157373/1000000)⟩, ⟨368, true, (13001/100000)⟩, ⟨267, true, (28251/200000)⟩, ⟨236, true, (169723/1000000)⟩, ⟨268, true, (93893/500000)⟩, ⟨68, true, (151959/1000000)⟩, ⟨678, true, (12679/125000)⟩, ⟨469, true, (12349/62500)⟩, ⟨169, true, (1933/20000)⟩, ⟨158, true, (80293/200000)⟩, ⟨239, true, (3803/10000)⟩, ⟨18, true, (208107/500000)⟩, ⟨39, true, (356483/1000000)⟩, ⟨156, true, (37921/250000)⟩, ⟨168, true, (68479/500000)⟩, ⟨479, true, (67669/500000)⟩, ⟨147, true, (383/2500)⟩, ⟨47, true, (24827/200000)⟩, ⟨246, true, (167031/1000000)⟩, ⟨278, true, (16947/125000)⟩, ⟨36, true, (145883/1000000)⟩, ⟨369, true, (147/1250)⟩, ⟨38, true, (2957/25000)⟩, ⟨589, true, (352473/1000000)⟩, ⟨346, true, (343807/1000000)⟩, ⟨259, true, (351379/1000000)⟩, ⟨123, true, (3557/10000)⟩, ⟨234, true, (176999/500000)⟩, ⟨67, true, (50683/500000)⟩, ⟨456, true, (12911/62500)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 17, 20, 21, 22, 23, 24, 25, 27, 30, 31, 34, 43, 44, 47, 49, 50, 64, 70, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [41, 53, 20, 72, 26, 54, 24], ⟨579, true, (33297/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [41, 15, 70, 71, 73, 57, 18], ⟨467, true, (24953/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [40, 17, 7, 71, 28, 54, 26], ⟨569, true, (33079/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [40, 3, 70, 8, 84, 15, 79], ⟨16, true, (127303/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [40, 60, 65, 68, 31, 77, 75], ⟨127, true, (77349/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [37, 55, 21, 58, 33, 79, 16], ⟨237, true, (84009/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [38, 56, 22, 59, 31, 8, 28], ⟨367, true, (7551/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [38, 57, 6, 58, 86, 30, 20], ⟨37, true, (205771/1000000)⟩⟩]
def state74 : List Endpoint := [⟨37, true, (205771/1000000)⟩, ⟨367, true, (7551/50000)⟩, ⟨237, true, (84009/500000)⟩, ⟨127, true, (77349/200000)⟩, ⟨16, true, (127303/1000000)⟩, ⟨569, true, (33079/200000)⟩, ⟨467, true, (24953/250000)⟩, ⟨579, true, (33297/200000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 54, [37, 15], ⟨58, true, (44353/62500)⟩⟩, ⟨.polynomial 55, [1, 27, 73], ⟨34, true, (211453/500000)⟩⟩, ⟨.polynomial 56, [31, 6, 69], ⟨13, true, (183093/500000)⟩⟩, ⟨.polynomial 58, [89, 86, 19], ⟨49, true, (11987/31250)⟩⟩, ⟨.polynomial 59, [8, 18, 27], ⟨18, true, (20811/50000)⟩⟩, ⟨.polynomial 61, [19, 88, 13], ⟨89, true, (13133/31250)⟩⟩, ⟨.polynomial 62, [8, 86, 78], ⟨234, true, (177009/500000)⟩⟩, ⟨.polynomial 63, [19, 84, 74], ⟨123, true, (355723/1000000)⟩⟩]
def state75 : List Endpoint := [⟨123, true, (355723/1000000)⟩, ⟨234, true, (177009/500000)⟩, ⟨89, true, (13133/31250)⟩, ⟨18, true, (20811/50000)⟩, ⟨49, true, (11987/31250)⟩, ⟨13, true, (183093/500000)⟩, ⟨34, true, (211453/500000)⟩, ⟨58, true, (44353/62500)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 64, [35, 83, 24], ⟨249, true, (91523/200000)⟩⟩, ⟨.polynomial 65, [87, 84, 14], ⟨259, true, (70279/200000)⟩⟩, ⟨.polynomial 66, [21, 85, 19], ⟨279, true, (97907/250000)⟩⟩, ⟨.polynomial 67, [24, 86, 19], ⟨289, true, (456083/1000000)⟩⟩, ⟨.polynomial 68, [84, 13, 18], ⟨346, true, (42979/125000)⟩⟩, ⟨.polynomial 70, [72, 20, 71], ⟨589, true, (70497/200000)⟩⟩, ⟨.polynomial 2, [105, 13, 104, 45, 71], ⟨28, true, (22701/200000)⟩⟩, ⟨.polynomial 11, [12, 75, 99, 85, 68], ⟨139, true, (63617/500000)⟩⟩]
def state76 : List Endpoint := [⟨139, true, (63617/500000)⟩, ⟨28, true, (22701/200000)⟩, ⟨589, true, (70497/200000)⟩, ⟨346, true, (42979/125000)⟩, ⟨289, true, (456083/1000000)⟩, ⟨279, true, (97907/250000)⟩, ⟨259, true, (70279/200000)⟩, ⟨249, true, (91523/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨139, true, (63617/500000)⟩, ⟨28, true, (22701/200000)⟩, ⟨589, true, (70497/200000)⟩, ⟨346, true, (42979/125000)⟩, ⟨289, true, (456083/1000000)⟩, ⟨279, true, (97907/250000)⟩, ⟨259, true, (70279/200000)⟩, ⟨249, true, (91523/200000)⟩, ⟨123, true, (355723/1000000)⟩, ⟨234, true, (177009/500000)⟩, ⟨89, true, (13133/31250)⟩, ⟨18, true, (20811/50000)⟩, ⟨49, true, (11987/31250)⟩, ⟨34, true, (211453/500000)⟩, ⟨58, true, (44353/62500)⟩, ⟨237, true, (84009/500000)⟩, ⟨127, true, (77349/200000)⟩, ⟨16, true, (127303/1000000)⟩, ⟨236, true, (169723/1000000)⟩, ⟨169, true, (1933/20000)⟩, ⟨158, true, (80293/200000)⟩, ⟨156, true, (37921/250000)⟩, ⟨38, true, (2957/25000)⟩, ⟨67, true, (50683/500000)⟩, ⟨456, true, (12911/62500)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨359, false, (748433/1000000)⟩, ⟨349, false, (412129299979/500000000000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨15, false, (163857268431/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 20, 28, 33, 34, 38, 47, 53, 54, 55, 56, 57, 58, 59, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101, 102, 104, 106, 107] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 12, [11, 43, 65, 20, 36], ⟨189, true, (58011/500000)⟩⟩, ⟨.polynomial 16, [15, 42, 11, 43, 26], ⟨78, true, (9499/62500)⟩⟩, ⟨.polynomial 17, [65, 4, 6, 53, 33], ⟨389, true, (193807/1000000)⟩⟩, ⟨.polynomial 75, [53, 15, 22, 16, 3, 70, 40], ⟨369, true, (117607/1000000)⟩⟩, ⟨.polynomial 76, [13, 21, 60, 72, 12, 71, 37], ⟨36, true, (14589/100000)⟩⟩, ⟨.polynomial 22, [62, 21, 53, 20, 58, 67, 34], ⟨257, true, (204193/1000000)⟩⟩, ⟨.polynomial 77, [62, 64, 56, 13, 9, 65, 40], ⟨146, true, (16579/100000)⟩⟩, ⟨.polynomial 86, [48, 16, 11, 62, 12, 61, 35], ⟨278, true, (135589/1000000)⟩⟩]
def state77 : List Endpoint := [⟨278, true, (135589/1000000)⟩, ⟨146, true, (16579/100000)⟩, ⟨257, true, (204193/1000000)⟩, ⟨36, true, (14589/100000)⟩, ⟨369, true, (117607/1000000)⟩, ⟨389, true, (193807/1000000)⟩, ⟨78, true, (9499/62500)⟩, ⟨189, true, (58011/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 30, [77, 52, 22, 70, 9, 55, 39], ⟨47, true, (15517/125000)⟩⟩, ⟨.polynomial 80, [71, 11, 14, 55, 16, 51, 40], ⟨479, true, (135351/1000000)⟩⟩, ⟨.polynomial 32, [61, 27, 24, 60, 32, 31, 50], ⟨168, true, (68481/500000)⟩⟩, ⟨.polynomial 84, [64, 52, 54, 60, 11, 53, 38], ⟨178, true, (11661/125000)⟩⟩, ⟨.polynomial 39, [3, 10, 56], ⟨48, true, (2307/6250)⟩⟩, ⟨.polynomial 43, [31, 71, 9], ⟨239, true, (38033/100000)⟩⟩, ⟨.polynomial 45, [76, 6, 58], ⟨248, true, (321589/1000000)⟩⟩, ⟨.polynomial 47, [9, 7, 57], ⟨258, true, (216391/500000)⟩⟩]
def state78 : List Endpoint := [⟨258, true, (216391/500000)⟩, ⟨248, true, (321589/1000000)⟩, ⟨239, true, (38033/100000)⟩, ⟨48, true, (2307/6250)⟩, ⟨178, true, (11661/125000)⟩, ⟨168, true, (68481/500000)⟩, ⟨479, true, (135351/1000000)⟩, ⟨47, true, (15517/125000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨258, true, (216391/500000)⟩, ⟨248, true, (321589/1000000)⟩, ⟨239, true, (38033/100000)⟩, ⟨48, true, (2307/6250)⟩, ⟨178, true, (11661/125000)⟩, ⟨168, true, (68481/500000)⟩, ⟨479, true, (135351/1000000)⟩, ⟨278, true, (135589/1000000)⟩, ⟨146, true, (16579/100000)⟩, ⟨36, true, (14589/100000)⟩, ⟨389, true, (193807/1000000)⟩, ⟨78, true, (9499/62500)⟩, ⟨189, true, (58011/500000)⟩, ⟨28, true, (22701/200000)⟩, ⟨589, true, (70497/200000)⟩, ⟨289, true, (456083/1000000)⟩, ⟨259, true, (70279/200000)⟩, ⟨123, true, (355723/1000000)⟩, ⟨234, true, (177009/500000)⟩, ⟨58, true, (44353/62500)⟩, ⟨16, true, (127303/1000000)⟩, ⟨67, true, (50683/500000)⟩, ⟨456, true, (12911/62500)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨489, false, (679720162033/1000000000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15, 17, 18, 20, 22, 24, 25, 30, 33, 39, 40, 41, 42, 46, 48, 51, 53, 54, 55, 57, 58, 59, 60, 61, 65, 66, 67, 68, 71, 74, 76, 77, 78, 79, 80, 82, 83, 86] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [30, 37, 20, 9, 11, 36, 4], ⟨678, true, (101433/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [30, 23, 48, 49, 4, 20], ⟨68, true, (151961/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [31, 24, 49, 50, 15, 3, 2], ⟨268, true, (187791/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [31, 11, 23, 51, 52, 21, 20], ⟨236, true, (16973/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [31, 41, 46, 0, 19, 14, 16], ⟨689, true, (17531/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [31, 39, 12, 49, 21, 40, 19], ⟨579, true, (166489/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [31, 11, 3, 48, 22, 39, 20], ⟨569, true, (165401/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [31, 38, 13, 41, 25, 52, 9], ⟨237, true, (6721/40000)⟩⟩]
def state79 : List Endpoint := [⟨237, true, (6721/40000)⟩, ⟨569, true, (165401/1000000)⟩, ⟨579, true, (166489/1000000)⟩, ⟨689, true, (17531/100000)⟩, ⟨236, true, (16973/100000)⟩, ⟨268, true, (187791/1000000)⟩, ⟨68, true, (151961/1000000)⟩, ⟨678, true, (101433/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨237, true, (6721/40000)⟩, ⟨569, true, (165401/1000000)⟩, ⟨579, true, (166489/1000000)⟩, ⟨689, true, (17531/100000)⟩, ⟨236, true, (16973/100000)⟩, ⟨68, true, (151961/1000000)⟩, ⟨678, true, (101433/1000000)⟩, ⟨67, true, (50683/500000)⟩, ⟨589, false, (27655694959/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 6, 7, 29, 31, 39, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 54, [7, 6], ⟨58, true, (709649/1000000)⟩⟩, ⟨.polynomial 61, [6, 23, 4], ⟨89, true, (420271/1000000)⟩⟩, ⟨.polynomial 62, [2, 22, 18], ⟨234, true, (14161/40000)⟩⟩, ⟨.polynomial 63, [7, 21, 16], ⟨123, true, (35573/100000)⟩⟩, ⟨.polynomial 65, [23, 21, 5], ⟨259, true, (351401/1000000)⟩⟩, ⟨.polynomial 70, [15, 7, 14], ⟨589, true, (352489/1000000)⟩⟩, ⟨.polynomial 16, [5, 15, 4, 16, 14], ⟨78, true, (75993/500000)⟩⟩]
def state80 : List Endpoint := [⟨78, true, (75993/500000)⟩, ⟨589, true, (352489/1000000)⟩, ⟨259, true, (351401/1000000)⟩, ⟨123, true, (35573/100000)⟩, ⟨234, true, (14161/40000)⟩, ⟨89, true, (420271/1000000)⟩, ⟨58, true, (709649/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-709649/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-14161/40000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-35573/100000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-351401/1000000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor5 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-352489/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-75993/500000),[])]
def factor10 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor22 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (709649/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((709649/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (14161/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((14161/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (35573/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((35573/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (351401/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((351401/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (352489/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((352489/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (75993/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((75993/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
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
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((124991/1000000),(217761/500000)), ((123997/1000000),(230613/500000)), ((531469/1000000),(868003/1000000)), ((531389/1000000),(868003/1000000)), ((265619/500000),(868003/1000000)), ((550643/1000000),(875009/1000000)), ((108477/500000),(458341/1000000)), ((9563/31250),(109857/200000)), ((312137/500000),(43749/50000)), ((276849/1000000),(127721/200000)), ((25323/31250),1), ((124991/1000000),(21821/50000)), ((123997/1000000),(126967/250000)), ((720793/1000000),1)]

def box0 : Box := [((124259/1000000),(27411/62500)), ((123749/1000000),(232989/500000)), ((265259/500000),(434527/500000)), ((106107/200000),(436091/500000)), ((265259/500000),(436091/500000)), ((548079/1000000),(875741/1000000)), ((216749/1000000),(14437/31250)), ((19081/62500),(551503/1000000)), ((15587/25000),(218919/250000)), ((65133/250000),(642389/1000000)), ((404759/500000),1), ((124259/1000000),(87467/200000)), ((123749/1000000),(25537/50000)), ((179707/250000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(87467/200000)⟩, ⟨1,1,false,(18651/40000)⟩, ⟨2,1,false,(232989/500000)⟩, ⟨3,12,false,(520781/1000000)⟩, ⟨4,2,false,(434527/500000)⟩, ⟨4,10,true,(404759/500000)⟩, ⟨5,12,false,(25537/50000)⟩, ⟨6,13,true,(179707/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124259/1000000),(8741/20000)), ((123749/1000000),(232989/500000)), ((265259/500000),(434527/500000)), ((106107/200000),(436091/500000)), ((265259/500000),(436091/500000)), ((549311/1000000),(875741/1000000)), ((216749/1000000),(229947/500000)), ((152659/500000),(68789/125000)), ((15587/25000),(109457/125000)), ((55249/200000),(321141/500000)), ((404759/500000),1), ((124259/1000000),(87467/200000)), ((123749/1000000),(25537/50000)), ((179707/250000),1)]
def cutGroup1 : List Cut := [⟨7,5,true,(549311/1000000)⟩, ⟨7,6,false,(229947/500000)⟩, ⟨7,7,false,(68789/125000)⟩, ⟨8,8,false,(109457/125000)⟩, ⟨9,9,true,(55249/200000)⟩, ⟨10,0,false,(8741/20000)⟩, ⟨10,7,true,(152659/500000)⟩, ⟨11,9,false,(321141/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124781/1000000),(8741/20000)), ((123927/1000000),(232989/500000)), ((265259/500000),(434527/500000)), ((106107/200000),(434527/500000)), ((265259/500000),(434527/500000)), ((549311/1000000),(875219/1000000)), ((216749/1000000),(229947/500000)), ((152659/500000),(68789/125000)), ((311759/500000),(109457/125000)), ((55249/200000),(321141/500000)), ((404759/500000),1), ((124781/1000000),(87467/200000)), ((123927/1000000),(25537/50000)), ((179707/250000),1)]
def cutGroup2 : List Cut := [⟨12,8,true,(311759/500000)⟩, ⟨13,4,false,(434527/500000)⟩, ⟨14,0,true,(124781/1000000)⟩, ⟨15,11,true,(124781/1000000)⟩, ⟨16,5,false,(875219/1000000)⟩, ⟨17,12,true,(123927/1000000)⟩, ⟨18,1,true,(123927/1000000)⟩, ⟨19,3,false,(434527/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((12481/100000),(8741/20000)), ((123927/1000000),(230843/500000)), ((265341/500000),(434527/500000)), ((106233/200000),(434527/500000)), ((106107/200000),(434527/500000)), ((549311/1000000),(875219/1000000)), ((216749/1000000),(229947/500000)), ((152659/500000),(68789/125000)), ((311759/500000),(109457/125000)), ((55249/200000),(321141/500000)), ((404759/500000),1), ((12481/100000),(436837/1000000)), ((123927/1000000),(25537/50000)), ((179707/250000),1)]
def cutGroup3 : List Cut := [⟨19,4,true,(106107/200000)⟩, ⟨20,2,true,(265341/500000)⟩, ⟨21,1,false,(92909/200000)⟩, ⟨21,3,true,(106233/200000)⟩, ⟨22,0,true,(12481/100000)⟩, ⟨0,11,false,(436837/1000000)⟩, ⟨23,11,true,(12481/100000)⟩, ⟨1,1,false,(230843/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12481/100000),(8741/20000)), ((123927/1000000),(230843/500000)), ((106259/200000),(868741/1000000)), ((106233/200000),(434527/500000)), ((106107/200000),(434527/500000)), ((274729/500000),(87519/100000)), ((216749/1000000),(459411/1000000)), ((152659/500000),(68789/125000)), ((311759/500000),(109457/125000)), ((55249/200000),(321141/500000)), ((809963/1000000),1), ((12481/100000),(436837/1000000)), ((123927/1000000),(254183/500000)), ((45037/62500),1)]
def cutGroup4 : List Cut := [⟨1,2,true,(106259/200000)⟩, ⟨4,2,false,(868741/1000000)⟩, ⟨4,10,true,(809963/1000000)⟩, ⟨5,12,false,(254183/500000)⟩, ⟨6,5,false,(87519/100000)⟩, ⟨6,13,true,(45037/62500)⟩, ⟨7,5,true,(274729/500000)⟩, ⟨7,6,false,(459411/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12481/100000),(436197/1000000)), ((123927/1000000),(230843/500000)), ((106259/200000),(868741/1000000)), ((106233/200000),(434527/500000)), ((106107/200000),(434527/500000)), ((274729/500000),(87519/100000)), ((216927/1000000),(459411/1000000)), ((305887/1000000),(549781/1000000)), ((623809/1000000),(875041/1000000)), ((69199/250000),(638941/1000000)), ((809963/1000000),1), ((12481/100000),(436837/1000000)), ((123927/1000000),(254183/500000)), ((45037/62500),1)]
def cutGroup5 : List Cut := [⟨7,7,false,(549781/1000000)⟩, ⟨8,8,false,(875041/1000000)⟩, ⟨9,9,true,(69199/250000)⟩, ⟨10,0,false,(436197/1000000)⟩, ⟨10,7,true,(305887/1000000)⟩, ⟨11,9,false,(638941/1000000)⟩, ⟨24,6,true,(216927/1000000)⟩, ⟨12,8,true,(623809/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124863/1000000),(436197/1000000)), ((61977/500000),(230843/500000)), ((106259/200000),(868741/1000000)), ((106233/200000),(868741/1000000)), ((106233/200000),(868741/1000000)), ((274729/500000),(875137/1000000)), ((216927/1000000),(459411/1000000)), ((305887/1000000),(549781/1000000)), ((623809/1000000),(875041/1000000)), ((69199/250000),(638941/1000000)), ((809963/1000000),1), ((124863/1000000),(436837/1000000)), ((61977/500000),(254183/500000)), ((45037/62500),1)]
def cutGroup6 : List Cut := [⟨13,4,false,(868741/1000000)⟩, ⟨14,0,true,(124863/1000000)⟩, ⟨15,11,true,(124863/1000000)⟩, ⟨16,5,false,(875137/1000000)⟩, ⟨17,12,true,(61977/500000)⟩, ⟨18,1,true,(61977/500000)⟩, ⟨19,3,false,(868741/1000000)⟩, ⟨19,4,true,(106233/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124863/1000000),(436197/1000000)), ((61977/500000),(230613/500000)), ((531469/1000000),(868003/1000000)), ((265619/500000),(868741/1000000)), ((106233/200000),(868741/1000000)), ((274729/500000),(875137/1000000)), ((216927/1000000),(459411/1000000)), ((305887/1000000),(549781/1000000)), ((623809/1000000),(875041/1000000)), ((69199/250000),(638941/1000000)), ((25323/31250),1), ((124863/1000000),(21821/50000)), ((61977/500000),(126967/250000)), ((720793/1000000),1)]
def cutGroup7 : List Cut := [⟨21,3,true,(265619/500000)⟩, ⟨0,11,false,(21821/50000)⟩, ⟨1,1,false,(230613/500000)⟩, ⟨1,2,true,(531469/1000000)⟩, ⟨4,2,false,(868003/1000000)⟩, ⟨4,10,true,(25323/31250)⟩, ⟨5,12,false,(126967/250000)⟩, ⟨6,13,true,(720793/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124863/1000000),(217761/500000)), ((61977/500000),(230613/500000)), ((531469/1000000),(868003/1000000)), ((265619/500000),(868741/1000000)), ((106233/200000),(868741/1000000)), ((550643/1000000),(875137/1000000)), ((216927/1000000),(458341/1000000)), ((9563/31250),(109857/200000)), ((623809/1000000),(43749/50000)), ((276849/1000000),(127721/200000)), ((25323/31250),1), ((124863/1000000),(21821/50000)), ((61977/500000),(126967/250000)), ((720793/1000000),1)]
def cutGroup8 : List Cut := [⟨7,5,true,(550643/1000000)⟩, ⟨7,6,false,(458341/1000000)⟩, ⟨7,7,false,(109857/200000)⟩, ⟨8,8,false,(43749/50000)⟩, ⟨9,9,true,(276849/1000000)⟩, ⟨10,0,false,(217761/500000)⟩, ⟨10,7,true,(9563/31250)⟩, ⟨11,9,false,(127721/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((124991/1000000),(217761/500000)), ((123997/1000000),(230613/500000)), ((531469/1000000),(868003/1000000)), ((265619/500000),(868741/1000000)), ((106233/200000),(868003/1000000)), ((550643/1000000),(875009/1000000)), ((108477/500000),(458341/1000000)), ((9563/31250),(109857/200000)), ((312137/500000),(43749/50000)), ((276849/1000000),(127721/200000)), ((25323/31250),1), ((124991/1000000),(21821/50000)), ((123997/1000000),(126967/250000)), ((720793/1000000),1)]
def cutGroup9 : List Cut := [⟨24,6,true,(108477/500000)⟩, ⟨12,8,true,(312137/500000)⟩, ⟨13,4,false,(868003/1000000)⟩, ⟨14,0,true,(124991/1000000)⟩, ⟨15,11,true,(124991/1000000)⟩, ⟨16,5,false,(875009/1000000)⟩, ⟨17,12,true,(123997/1000000)⟩, ⟨18,1,true,(123997/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨19,3,false,(868003/1000000)⟩, ⟨19,4,true,(265619/500000)⟩, ⟨21,3,true,(531389/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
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
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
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
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  exact coordinate_bounds p hbox hs hstate80


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-134156421009/1000000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-12553359453/125000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((21555929521/250000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-7494791121/100000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((2767582623/125000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-108735598369/500000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-62613581/976562500))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-43869021327/500000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-14600223033/200000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-10394781279/250000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2195070299/31250000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-16687694633/100000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((20372548669/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (687866432433/1000000000000)⟩, ⟨158, false, (204706053239/250000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨125, false, (817159535993/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨235, false, (372003/500000)⟩, ⟨234, false, (322899720009/500000000000)⟩, ⟨89, false, (875009/1000000)⟩, ⟨18, false, (375009/500000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨48, false, (185753/250000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨34, false, (810916805443/1000000000000)⟩, ⟨25, false, (319193166297/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (101807709843/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (113567182869/1000000000000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨249, true, (149107825383/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨34, true, (170489469331/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (87691566403/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (687866432433/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((687866432433/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (204706053239/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((204706053239/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (168978955011/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((168978955011/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (372003/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((372003/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (23431590651/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((23431590651/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51388619901/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51388619901/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (435642764093/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((435642764093/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (468731508693/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((468731508693/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (876003/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((876003/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (820625279767/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((820625279767/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (825101540169/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((825101540169/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (817159535993/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((817159535993/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (162720185259/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((162720185259/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (437070138509/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((437070138509/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (372003/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((372003/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (325505973027/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((325505973027/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (372003/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((372003/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (322899720009/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((322899720009/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (875009/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((875009/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (375009/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((375009/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (875009/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((875009/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (325508937027/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((325508937027/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (185753/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((185753/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (375009/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((375009/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (164778734819/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((164778734819/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (325508937027/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((325508937027/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (868003/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((868003/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (810916805443/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((810916805443/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (319193166297/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((319193166297/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (101807709843/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-101807709843/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (113567182869/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-113567182869/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (32178213357/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-32178213357/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (531266872921/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-531266872921/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (266965235119/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-266965235119/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (348241405963/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-348241405963/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (149107825383/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-149107825383/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (135440638649/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-135440638649/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (265684197209/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-265684197209/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (170489469331/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-170489469331/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (87691566403/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-87691566403/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,5,7,9⟩
def clause : Clause := [[(-1,[58, 789]), (1,[78, 589]), (-1,[89, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,3,5,9⟩
def clause : Clause := [[(-1,[238, 589]), (1,[258, 389]), (-1,[289, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 2 3 4 5 7
def clause : Clause := [[(1,[345, 27]), (-1,[457, 23]), (-1,[357, 24]), (-1,[347, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 5 7 8 9
def clause : Clause := [[(-1,[578, 249]), (-1,[789, 245]), (-1,[589, 247]), (1,[579, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 4 0 2 5 8
def clause : Clause := [[(-1,[25, 348]), (1,[258, 34]), (-1,[58, 234]), (-1,[28, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (-1,[258, 46]), (1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 8 0 4 7 9
def clause : Clause := [[(-1,[47, 589]), (1,[479, 58]), (-1,[79, 458]), (-1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := earSupportTerms (0,2,3,4,5) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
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
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 1 5 6 8 9
def clause : Clause := [[(-1,[568, 139]), (1,[689, 135]), (-1,[589, 136]), (-1,[569, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 5 8 2 4 7 9
def clause : Clause := [[(-1,[247, 589]), (1,[479, 258]), (-1,[279, 458]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (-1,[235, 46]), (1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 4 2 7 8 9
def clause : Clause := [[(1,[278, 349]), (-1,[789, 234]), (-1,[289, 347]), (-1,[279, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by simpa [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.2
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 2 3 4 5 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [77, 74, 41], ⟨45, true, (299567/1000000)⟩⟩, ⟨.polynomial 1, [35, 33, 31], ⟨158, true, (77923/200000)⟩⟩, ⟨.polynomial 2, [88, 75, 86, 80, 28], ⟨28, true, (104249/1000000)⟩⟩, ⟨.polynomial 3, [84, 77, 83, 80, 27], ⟨36, true, (61543/500000)⟩⟩, ⟨.polynomial 4, [81, 77, 80, 78, 28], ⟨68, true, (17161/125000)⟩⟩, ⟨.polynomial 5, [86, 52, 85, 55, 12], ⟨37, true, (4327/25000)⟩⟩, ⟨.polynomial 6, [72, 54, 71, 58, 12], ⟨235, true, (12973/50000)⟩⟩, ⟨.polynomial 7, [73, 54, 0, 57, 14], ⟨237, true, (53417/500000)⟩⟩]
def state0 : List Endpoint := [⟨237, true, (53417/500000)⟩, ⟨235, true, (12973/50000)⟩, ⟨37, true, (4327/25000)⟩, ⟨68, true, (17161/125000)⟩, ⟨36, true, (61543/500000)⟩, ⟨28, true, (104249/1000000)⟩, ⟨158, true, (77923/200000)⟩, ⟨45, true, (299567/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 55, 58, 56, 15], ⟨137, true, (211343/1000000)⟩⟩, ⟨.polynomial 9, [75, 51, 72, 61, 15], ⟨245, true, (214697/1000000)⟩⟩, ⟨.polynomial 10, [73, 60, 72, 61, 27], ⟨147, true, (154907/1000000)⟩⟩, ⟨.polynomial 11, [90, 44, 81, 59, 32], ⟨139, true, (115749/1000000)⟩⟩, ⟨.polynomial 12, [83, 45, 82, 10, 33], ⟨189, true, (95513/1000000)⟩⟩, ⟨.polynomial 13, [76, 58, 70, 64, 28], ⟨146, true, (153667/1000000)⟩⟩, ⟨.polynomial 14, [74, 59, 71, 62, 29], ⟨156, true, (125641/1000000)⟩⟩, ⟨.polynomial 15, [12, 61, 88, 79, 25], ⟨38, true, (113473/1000000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (113473/1000000)⟩, ⟨156, true, (125641/1000000)⟩, ⟨146, true, (153667/1000000)⟩, ⟨189, true, (95513/1000000)⟩, ⟨139, true, (115749/1000000)⟩, ⟨147, true, (154907/1000000)⟩, ⟨245, true, (214697/1000000)⟩, ⟨137, true, (211343/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [89, 45, 83, 48, 16], ⟨78, true, (2631/20000)⟩⟩, ⟨.polynomial 17, [81, 48, 70, 63, 27], ⟨389, true, (31447/250000)⟩⟩, ⟨.polynomial 18, [58, 104, 65, 103, 68, 102, 25], ⟨27, true, (21721/200000)⟩⟩, ⟨.polynomial 19, [84, 96, 64, 104, 76, 100, 42], ⟨236, true, (49311/500000)⟩⟩, ⟨.polynomial 20, [68, 15, 5, 4, 65, 93, 39], ⟨356, true, (202309/1000000)⟩⟩, ⟨.polynomial 21, [53, 82, 50, 11, 52, 83, 33], ⟨579, true, (113151/1000000)⟩⟩, ⟨.polynomial 22, [74, 78, 64, 14, 70, 84, 28], ⟨257, true, (161829/1000000)⟩⟩, ⟨.polynomial 23, [71, 77, 68, 81, 2, 78, 37], ⟨156, true, (12657/100000)⟩⟩]
def state2 : List Endpoint := [⟨156, true, (12657/100000)⟩, ⟨257, true, (161829/1000000)⟩, ⟨579, true, (113151/1000000)⟩, ⟨356, true, (202309/1000000)⟩, ⟨236, true, (49311/500000)⟩, ⟨27, true, (21721/200000)⟩, ⟨389, true, (31447/250000)⟩, ⟨78, true, (2631/20000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [108, 73, 97, 90, 21, 76, 51], ⟨258, true, (153319/500000)⟩⟩, ⟨.polynomial 25, [110, 70, 102, 90, 107, 76, 50], ⟨246, true, (141183/1000000)⟩⟩, ⟨.polynomial 26, [25, 71, 100, 77, 103, 74, 51], ⟨456, true, (2437/12500)⟩⟩, ⟨.polynomial 27, [1, 15, 81, 78, 88, 72, 42], ⟨469, true, (143977/1000000)⟩⟩, ⟨.polynomial 28, [87, 16, 82, 76, 86, 73, 43], ⟨569, true, (26457/200000)⟩⟩, ⟨.polynomial 29, [113, 65, 4, 106, 26, 2, 49], ⟨246, true, (72389/500000)⟩⟩, ⟨.polynomial 30, [114, 65, 103, 92, 27, 70, 40], ⟨47, true, (6071/50000)⟩⟩, ⟨.polynomial 31, [0, 62, 99, 70, 106, 63, 51], ⟨479, true, (49011/500000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (49011/500000)⟩, ⟨47, true, (6071/50000)⟩, ⟨246, true, (72389/500000)⟩, ⟨569, true, (26457/200000)⟩, ⟨469, true, (143977/1000000)⟩, ⟨456, true, (2437/12500)⟩, ⟨246, true, (141183/1000000)⟩, ⟨258, true, (153319/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [78, 104, 105, 77, 16, 8, 58], ⟨168, true, (24159/200000)⟩⟩, ⟨.polynomial 33, [79, 102, 106, 77, 17, 4, 59], ⟨689, true, (121543/1000000)⟩⟩, ⟨.polynomial 34, [100, 64, 97, 77, 99, 69, 40], ⟨278, true, (117387/1000000)⟩⟩, ⟨.polynomial 35, [115, 64, 81, 103, 19, 13, 55], ⟨379, true, (16011/100000)⟩⟩, ⟨.polynomial 36, [30, 5, 86], ⟨34, true, (31/80)⟩⟩, ⟨.polynomial 37, [33, 106, 81], ⟨39, true, (154543/500000)⟩⟩, ⟨.polynomial 38, [115, 112, 11], ⟨45, true, (2381/6250)⟩⟩, ⟨.polynomial 39, [8, 22, 74], ⟨48, true, (34597/100000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (34597/100000)⟩, ⟨45, true, (2381/6250)⟩, ⟨39, true, (154543/500000)⟩, ⟨34, true, (31/80)⟩, ⟨379, true, (16011/100000)⟩, ⟨278, true, (117387/1000000)⟩, ⟨689, true, (121543/1000000)⟩, ⟨168, true, (24159/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [112, 35, 7], ⟨18, true, (351083/1000000)⟩⟩, ⟨.polynomial 41, [36, 110, 7], ⟨89, true, (351831/1000000)⟩⟩, ⟨.polynomial 42, [34, 104, 92], ⟨234, true, (146417/500000)⟩⟩, ⟨.polynomial 43, [23, 97, 87], ⟨239, true, (142311/500000)⟩⟩, ⟨.polynomial 44, [14, 98, 16], ⟨249, true, (76351/200000)⟩⟩, ⟨.polynomial 45, [107, 10, 80], ⟨248, true, (303387/1000000)⟩⟩, ⟨.polynomial 46, [105, 100, 17], ⟨259, true, (63657/200000)⟩⟩, ⟨.polynomial 47, [24, 12, 79], ⟨258, true, (46527/125000)⟩⟩]
def state5 : List Endpoint := [⟨258, true, (46527/125000)⟩, ⟨259, true, (63657/200000)⟩, ⟨248, true, (303387/1000000)⟩, ⟨249, true, (76351/200000)⟩, ⟨239, true, (142311/500000)⟩, ⟨234, true, (146417/500000)⟩, ⟨89, true, (351831/1000000)⟩, ⟨18, true, (351083/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [98, 12, 16], ⟨349, true, (87783/250000)⟩⟩, ⟨.polynomial 49, [81, 27, 78], ⟨589, true, (299151/1000000)⟩⟩, ⟨.polynomial 50, [3, 78], ⟨59, true, (7479/62500)⟩⟩, ⟨.polynomial 51, [8], ⟨123, true, (146417/500000)⟩⟩, ⟨.polynomial 52, [104], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [80, 103, 22, 47, 123, 41, 90], ⟨179, true, (48203/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 33, 128, 50, 124, 42, 87], ⟨169, true, (95437/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [80, 100, 127, 51, 128, 101, 53], ⟨568, true, (359197/1000000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (359197/1000000)⟩, ⟨169, true, (95437/1000000)⟩, ⟨179, true, (48203/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (146417/500000)⟩, ⟨59, true, (7479/62500)⟩, ⟨589, true, (299151/1000000)⟩, ⟨349, true, (87783/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨568, true, (359197/1000000)⟩, ⟨169, true, (95437/1000000)⟩, ⟨179, true, (48203/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (146417/500000)⟩, ⟨59, true, (7479/62500)⟩, ⟨589, true, (299151/1000000)⟩, ⟨349, true, (87783/250000)⟩, ⟨258, true, (46527/125000)⟩, ⟨259, true, (63657/200000)⟩, ⟨248, true, (303387/1000000)⟩, ⟨249, true, (76351/200000)⟩, ⟨239, true, (142311/500000)⟩, ⟨234, true, (146417/500000)⟩, ⟨89, true, (351831/1000000)⟩, ⟨18, true, (351083/1000000)⟩, ⟨48, true, (34597/100000)⟩, ⟨45, true, (2381/6250)⟩, ⟨39, true, (154543/500000)⟩, ⟨34, true, (31/80)⟩, ⟨379, true, (16011/100000)⟩, ⟨278, true, (117387/1000000)⟩, ⟨168, true, (24159/200000)⟩, ⟨47, true, (6071/50000)⟩, ⟨246, true, (72389/500000)⟩, ⟨456, true, (2437/12500)⟩, ⟨156, true, (12657/100000)⟩, ⟨27, true, (21721/200000)⟩, ⟨389, true, (31447/250000)⟩, ⟨78, true, (2631/20000)⟩, ⟨38, true, (113473/1000000)⟩, ⟨146, true, (153667/1000000)⟩, ⟨189, true, (95513/1000000)⟩, ⟨147, true, (154907/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨235, true, (12973/50000)⟩, ⟨36, true, (61543/500000)⟩, ⟨28, true, (104249/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨158, false, (204706053239/250000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨125, false, (817159535993/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨235, false, (372003/500000)⟩, ⟨234, false, (322899720009/500000000000)⟩, ⟨89, false, (875009/1000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨48, false, (185753/250000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (87691566403/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 29, 32, 37, 38, 39, 40, 42, 43, 45, 47, 49, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 85, 86, 88, 89, 91, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 115, 116, 118, 119, 120, 124, 125, 126, 128, 129, 130, 133, 136, 138, 139, 140, 141, 142] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [62, 76, 96, 36, 29, 74, 65], ⟨678, true, (49253/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [63, 77, 97, 37, 94, 21, 3], ⟨679, true, (13159/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [64, 78, 98, 38, 16, 30, 34], ⟨689, true, (136453/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [64, 28, 101, 102, 22, 103], ⟨36, true, (2593/20000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [65, 29, 102, 103, 20, 101], ⟨68, true, (73369/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [66, 30, 103, 104, 110, 18, 40], ⟨236, true, (144683/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [67, 31, 104, 105, 43, 16, 14], ⟨268, true, (42539/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,8, false⟩, [68, 32, 105, 106, 37, 87, 84], ⟨368, true, (1253/10000)⟩⟩]
def state7 : List Endpoint := [⟨368, true, (1253/10000)⟩, ⟨268, true, (42539/250000)⟩, ⟨236, true, (144683/1000000)⟩, ⟨68, true, (73369/500000)⟩, ⟨36, true, (2593/20000)⟩, ⟨689, true, (136453/1000000)⟩, ⟨679, true, (13159/100000)⟩, ⟨678, true, (49253/500000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [68, 39, 104, 107, 35, 98, 94], ⟨267, true, (5963/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [68, 77, 38, 32, 114, 22, 101], ⟨237, true, (6419/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [65, 91, 100, 0, 21, 17], ⟨479, true, (105541/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [66, 92, 101, 1, 100, 90, 84], ⟨157, true, (218297/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 88, 99, 6, 23, 19, 81], ⟨469, true, (1369/8000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [63, 81, 34, 103, 116, 30, 110], ⟨57, true, (71337/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [64, 82, 35, 104, 115, 113, 9], ⟨67, true, (50339/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [65, 83, 36, 105, 24, 85, 21], ⟨579, true, (30929/200000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (30929/200000)⟩, ⟨67, true, (50339/500000)⟩, ⟨57, true, (71337/200000)⟩, ⟨469, true, (1369/8000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨479, true, (105541/1000000)⟩, ⟨237, true, (6419/50000)⟩, ⟨267, true, (5963/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [65, 42, 103, 104, 29, 99, 98], ⟨346, true, (77539/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [66, 43, 104, 105, 107, 89, 50], ⟨467, true, (20009/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [65, 40, 11, 105, 27, 85, 24], ⟨569, true, (37381/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [65, 16, 103, 12, 121, 34, 114], ⟨16, true, (120399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [65, 92, 98, 101, 125, 124, 123], ⟨27, true, (146249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [66, 93, 99, 102, 25, 112, 110], ⟨127, true, (5519/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [62, 86, 11, 90, 35, 114, 34], ⟨237, true, (7343/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [63, 87, 12, 91, 6, 15, 98], ⟨367, true, (63961/500000)⟩⟩]
def state9 : List Endpoint := [⟨367, true, (63961/500000)⟩, ⟨237, true, (7343/50000)⟩, ⟨127, true, (5519/15625)⟩, ⟨27, true, (146249/1000000)⟩, ⟨16, true, (120399/1000000)⟩, ⟨569, true, (37381/250000)⟩, ⟨467, true, (20009/200000)⟩, ⟨346, true, (77539/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨367, true, (63961/500000)⟩, ⟨237, true, (7343/50000)⟩, ⟨127, true, (5519/15625)⟩, ⟨27, true, (146249/1000000)⟩, ⟨16, true, (120399/1000000)⟩, ⟨569, true, (37381/250000)⟩, ⟨467, true, (20009/200000)⟩, ⟨579, true, (30929/200000)⟩, ⟨67, true, (50339/500000)⟩, ⟨57, true, (71337/200000)⟩, ⟨469, true, (1369/8000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨267, true, (5963/50000)⟩, ⟨268, true, (42539/250000)⟩, ⟨236, true, (144683/1000000)⟩, ⟨68, true, (73369/500000)⟩, ⟨36, true, (2593/20000)⟩, ⟨689, true, (136453/1000000)⟩, ⟨679, true, (13159/100000)⟩, ⟨678, true, (49253/500000)⟩, ⟨568, true, (359197/1000000)⟩, ⟨169, true, (95437/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨59, true, (7479/62500)⟩, ⟨258, true, (46527/125000)⟩, ⟨89, true, (351831/1000000)⟩, ⟨45, true, (2381/6250)⟩, ⟨39, true, (154543/500000)⟩, ⟨168, true, (24159/200000)⟩, ⟨47, true, (6071/50000)⟩, ⟨246, true, (72389/500000)⟩, ⟨38, true, (113473/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨158, false, (204706053239/250000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨235, false, (372003/500000)⟩, ⟨89, false, (875009/1000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 32, 38, 41, 42, 46, 47, 48, 54, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 125, 126, 127, 129] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [33, 56, 7, 58, 88, 31, 27], ⟨37, true, (196419/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [34, 57, 8, 59, 51, 24], ⟨57, false, (622227/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [35, 58, 9, 60, 87, 27], ⟨78, true, (141397/1000000)⟩⟩, ⟨.polynomial 53, [94, 56], ⟨24, true, (22447/125000)⟩⟩, ⟨.polynomial 54, [12, 23], ⟨58, true, (353017/500000)⟩⟩, ⟨.polynomial 55, [4, 34, 77], ⟨34, true, (410839/1000000)⟩⟩, ⟨.polynomial 56, [22, 10, 73], ⟨13, true, (343049/1000000)⟩⟩, ⟨.polynomial 57, [36, 4, 67], ⟨48, true, (355817/1000000)⟩⟩]
def state10 : List Endpoint := [⟨48, true, (355817/1000000)⟩, ⟨13, true, (343049/1000000)⟩, ⟨34, true, (410839/1000000)⟩, ⟨58, true, (353017/500000)⟩, ⟨24, true, (22447/125000)⟩, ⟨78, true, (141397/1000000)⟩, ⟨57, false, (622227/1000000)⟩, ⟨37, true, (196419/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [95, 91, 18], ⟨49, true, (2857/8000)⟩⟩, ⟨.polynomial 59, [13, 24, 37], ⟨18, true, (96983/250000)⟩⟩, ⟨.polynomial 60, [18, 93, 28], ⟨79, true, (81317/250000)⟩⟩, ⟨.polynomial 61, [26, 94, 28], ⟨89, true, (376191/1000000)⟩⟩, ⟨.polynomial 62, [13, 92, 84], ⟨234, true, (16643/50000)⟩⟩, ⟨.polynomial 63, [27, 90, 80], ⟨123, true, (330683/1000000)⟩⟩, ⟨.polynomial 64, [44, 89, 24], ⟨249, true, (408903/1000000)⟩⟩, ⟨.polynomial 65, [93, 90, 20], ⟨259, true, (83881/250000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (83881/250000)⟩, ⟨249, true, (408903/1000000)⟩, ⟨123, true, (330683/1000000)⟩, ⟨234, true, (16643/50000)⟩, ⟨89, true, (376191/1000000)⟩, ⟨79, true, (81317/250000)⟩, ⟨18, true, (96983/250000)⟩, ⟨49, true, (2857/8000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [28, 91, 34], ⟨279, true, (6877/20000)⟩⟩, ⟨.polynomial 67, [30, 92, 34], ⟨289, true, (399609/1000000)⟩⟩, ⟨.polynomial 68, [90, 18, 24], ⟨346, true, (320967/1000000)⟩⟩, ⟨.polynomial 69, [25, 79, 38], ⟨468, true, (291551/1000000)⟩⟩, ⟨.polynomial 1, [31, 78, 77], ⟨158, true, (404297/1000000)⟩⟩, ⟨.polynomial 70, [79, 28, 77], ⟨589, true, (68129/200000)⟩⟩, ⟨.polynomial 2, [114, 17, 113, 53, 77], ⟨28, true, (112119/1000000)⟩⟩, ⟨.polynomial 4, [110, 18, 15, 109, 76], ⟨68, true, (5993/40000)⟩⟩]
def state12 : List Endpoint := [⟨68, true, (5993/40000)⟩, ⟨28, true, (112119/1000000)⟩, ⟨589, true, (68129/200000)⟩, ⟨158, true, (404297/1000000)⟩, ⟨468, true, (291551/1000000)⟩, ⟨346, true, (320967/1000000)⟩, ⟨289, true, (399609/1000000)⟩, ⟨279, true, (6877/20000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [19, 108, 47, 14, 73], ⟨15, true, (128093/1000000)⟩⟩, ⟨.polynomial 72, [11, 93, 107, 95, 73], ⟨138, true, (47603/250000)⟩⟩, ⟨.polynomial 73, [100, 93, 7, 96, 65], ⟨356, true, (225489/1000000)⟩⟩, ⟨.polynomial 74, [2, 5, 22, 86, 61], ⟨59, true, (66739/500000)⟩⟩, ⟨.polynomial 11, [21, 87, 112, 98, 79], ⟨139, true, (62449/500000)⟩⟩, ⟨.polynomial 12, [19, 88, 113, 8, 80], ⟨189, true, (28293/250000)⟩⟩, ⟨.polynomial 15, [7, 98, 25, 112, 73], ⟨38, true, (117491/1000000)⟩⟩, ⟨.polynomial 16, [26, 87, 19, 89, 64], ⟨78, true, (146317/1000000)⟩⟩]
def state13 : List Endpoint := [⟨78, true, (146317/1000000)⟩, ⟨38, true, (117491/1000000)⟩, ⟨189, true, (28293/250000)⟩, ⟨139, true, (62449/500000)⟩, ⟨59, true, (66739/500000)⟩, ⟨356, true, (225489/1000000)⟩, ⟨138, true, (47603/250000)⟩, ⟨15, true, (128093/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 17, [114, 10, 14, 100, 75], ⟨389, true, (173519/1000000)⟩⟩, ⟨.polynomial 75, [100, 24, 54, 27, 4, 120, 85], ⟨369, true, (112047/1000000)⟩⟩, ⟨.polynomial 76, [21, 38, 107, 123, 20, 121, 79], ⟨36, true, (17229/125000)⟩⟩, ⟨.polynomial 22, [109, 37, 100, 36, 105, 115, 74], ⟨257, true, (191507/1000000)⟩⟩, ⟨.polynomial 77, [109, 111, 103, 21, 17, 112, 82], ⟨146, true, (157973/1000000)⟩⟩, ⟨.polynomial 23, [107, 112, 104, 21, 10, 113, 83], ⟨156, true, (136533/1000000)⟩⟩, ⟨.polynomial 26, [64, 105, 124, 111, 125, 108, 92], ⟨456, true, (51647/250000)⟩⟩, ⟨.polynomial 78, [125, 71, 47, 109, 48, 106, 93], ⟨567, true, (163303/1000000)⟩⟩]
def state14 : List Endpoint := [⟨567, true, (163303/1000000)⟩, ⟨456, true, (51647/250000)⟩, ⟨156, true, (136533/1000000)⟩, ⟨146, true, (157973/1000000)⟩, ⟨257, true, (191507/1000000)⟩, ⟨36, true, (17229/125000)⟩, ⟨369, true, (112047/1000000)⟩, ⟨389, true, (173519/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [60, 11, 18, 107, 45, 14, 62], ⟨689, true, (2913/20000)⟩⟩, ⟨.polynomial 29, [132, 21, 65, 128, 18, 2, 91], ⟨246, true, (79497/500000)⟩⟩, ⟨.polynomial 30, [133, 102, 37, 122, 19, 106, 85], ⟨47, true, (123663/1000000)⟩⟩, ⟨.polynomial 80, [123, 21, 26, 106, 28, 101, 86], ⟨479, true, (3081/25000)⟩⟩, ⟨.polynomial 32, [112, 48, 39, 111, 13, 6, 99], ⟨168, true, (66413/500000)⟩⟩, ⟨.polynomial 81, [40, 66, 23, 49, 17, 0, 94], ⟨156, true, (7207/50000)⟩⟩, ⟨.polynomial 34, [33, 103, 127, 112, 32, 106, 85], ⟨278, true, (32163/250000)⟩⟩, ⟨.polynomial 82, [117, 103, 106, 113, 18, 105, 83], ⟨178, true, (23411/250000)⟩⟩]
def state15 : List Endpoint := [⟨178, true, (23411/250000)⟩, ⟨278, true, (32163/250000)⟩, ⟨156, true, (7207/50000)⟩, ⟨168, true, (66413/500000)⟩, ⟨479, true, (3081/25000)⟩, ⟨47, true, (123663/1000000)⟩, ⟨246, true, (79497/500000)⟩, ⟨689, true, (2913/20000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨178, true, (23411/250000)⟩, ⟨278, true, (32163/250000)⟩, ⟨156, true, (7207/50000)⟩, ⟨168, true, (66413/500000)⟩, ⟨479, true, (3081/25000)⟩, ⟨47, true, (123663/1000000)⟩, ⟨246, true, (79497/500000)⟩, ⟨689, true, (2913/20000)⟩, ⟨567, true, (163303/1000000)⟩, ⟨456, true, (51647/250000)⟩, ⟨146, true, (157973/1000000)⟩, ⟨257, true, (191507/1000000)⟩, ⟨36, true, (17229/125000)⟩, ⟨369, true, (112047/1000000)⟩, ⟨389, true, (173519/1000000)⟩, ⟨78, true, (146317/1000000)⟩, ⟨38, true, (117491/1000000)⟩, ⟨189, true, (28293/250000)⟩, ⟨139, true, (62449/500000)⟩, ⟨59, true, (66739/500000)⟩, ⟨356, true, (225489/1000000)⟩, ⟨68, true, (5993/40000)⟩, ⟨28, true, (112119/1000000)⟩, ⟨589, true, (68129/200000)⟩, ⟨346, true, (320967/1000000)⟩, ⟨279, true, (6877/20000)⟩, ⟨259, true, (83881/250000)⟩, ⟨234, true, (16643/50000)⟩, ⟨79, true, (81317/250000)⟩, ⟨49, true, (2857/8000)⟩, ⟨58, true, (353017/500000)⟩, ⟨24, true, (22447/125000)⟩, ⟨57, false, (622227/1000000)⟩, ⟨127, true, (5519/15625)⟩, ⟨27, true, (146249/1000000)⟩, ⟨16, true, (120399/1000000)⟩, ⟨467, true, (20009/200000)⟩, ⟨579, true, (30929/200000)⟩, ⟨67, true, (50339/500000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨268, true, (42539/250000)⟩, ⟨236, true, (144683/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨158, false, (204706053239/250000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨89, false, (875009/1000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 29, 31, 32, 35, 37, 39, 43, 44, 46, 50, 51, 52, 54, 55, 56, 59, 61, 62, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 35, [95, 65, 76, 28, 16, 37, 59], ⟨379, true, (90477/500000)⟩⟩, ⟨.polynomial 37, [13, 92, 14], ⟨39, true, (342879/1000000)⟩⟩, ⟨.polynomial 38, [96, 95, 11], ⟨45, true, (98147/250000)⟩⟩, ⟨.polynomial 39, [8, 18, 71], ⟨48, true, (18149/50000)⟩⟩, ⟨.polynomial 83, [97, 42, 12], ⟨57, true, (356981/1000000)⟩⟩, ⟨.polynomial 40, [40, 26, 8], ⟨18, true, (8061/20000)⟩⟩, ⟨.polynomial 41, [27, 97, 13], ⟨89, true, (15539/40000)⟩⟩, ⟨.polynomial 43, [48, 90, 20], ⟨239, true, (34973/100000)⟩⟩]
def state16 : List Endpoint := [⟨239, true, (34973/100000)⟩, ⟨89, true, (15539/40000)⟩, ⟨18, true, (8061/20000)⟩, ⟨57, true, (356981/1000000)⟩, ⟨48, true, (18149/50000)⟩, ⟨45, true, (98147/250000)⟩, ⟨39, true, (342879/1000000)⟩, ⟨379, true, (90477/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [96, 9, 76], ⟨248, true, (78663/250000)⟩⟩, ⟨.polynomial 47, [20, 10, 75], ⟨258, true, (413159/1000000)⟩⟩, ⟨.polynomial 84, [50, 93, 17], ⟨289, true, (204403/500000)⟩⟩, ⟨.polynomial 48, [91, 10, 15], ⟨349, true, (198597/500000)⟩⟩, ⟨.polynomial 85, [51, 78, 12], ⟨158, true, (404941/1000000)⟩⟩, ⟨.polynomial 51, [40], ⟨123, true, (16643/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 34, 107, 26, 106, 32, 81], ⟨169, true, (96417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [78, 90, 50, 27, 44, 3, 84], ⟨469, true, (46747/250000)⟩⟩]
def state17 : List Endpoint := [⟨469, true, (46747/250000)⟩, ⟨169, true, (96417/1000000)⟩, ⟨123, true, (16643/50000)⟩, ⟨158, true, (404941/1000000)⟩, ⟨349, true, (198597/500000)⟩, ⟨289, true, (204403/500000)⟩, ⟨258, true, (413159/1000000)⟩, ⟨248, true, (78663/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [79, 91, 51, 28, 31, 90, 16], ⟨678, true, (6297/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [79, 26, 110, 111, 13, 47], ⟨68, true, (37709/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [80, 27, 111, 112, 40, 9, 8], ⟨268, true, (45793/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [80, 29, 54, 113, 118, 46, 5], ⟨236, true, (80623/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [81, 30, 55, 114, 54, 108, 53], ⟨267, true, (136481/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [53, 29, 59, 114, 37, 97, 95], ⟨368, true, (64761/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [81, 88, 37, 17, 114, 89, 39], ⟨179, true, (101229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 98, 108, 3, 48, 22, 0], ⟨679, true, (147277/1000000)⟩⟩]
def state18 : List Endpoint := [⟨679, true, (147277/1000000)⟩, ⟨179, true, (101229/1000000)⟩, ⟨368, true, (64761/500000)⟩, ⟨267, true, (136481/1000000)⟩, ⟨236, true, (80623/500000)⟩, ⟨268, true, (45793/250000)⟩, ⟨68, true, (37709/250000)⟩, ⟨678, true, (6297/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [81, 99, 109, 4, 13, 38, 41], ⟨689, true, (6561/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [79, 93, 26, 113, 123, 22, 55], ⟨57, true, (362467/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [80, 94, 27, 114, 122, 120, 8], ⟨67, true, (101263/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [81, 95, 28, 115, 53, 97, 50], ⟨579, true, (40759/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [80, 31, 9, 113, 54, 95, 51], ⟨569, true, (160319/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [80, 4, 112, 10, 126, 23, 121], ⟨16, true, (31479/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [80, 102, 107, 110, 129, 61, 128], ⟨27, true, (147081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [81, 103, 108, 111, 17, 120, 118], ⟨127, true, (377359/1000000)⟩⟩]
def state19 : List Endpoint := [⟨127, true, (377359/1000000)⟩, ⟨27, true, (147081/1000000)⟩, ⟨16, true, (31479/250000)⟩, ⟨569, true, (160319/1000000)⟩, ⟨579, true, (40759/250000)⟩, ⟨67, true, (101263/1000000)⟩, ⟨57, true, (362467/1000000)⟩, ⟨689, true, (6561/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨127, true, (377359/1000000)⟩, ⟨27, true, (147081/1000000)⟩, ⟨16, true, (31479/250000)⟩, ⟨569, true, (160319/1000000)⟩, ⟨579, true, (40759/250000)⟩, ⟨67, true, (101263/1000000)⟩, ⟨57, true, (362467/1000000)⟩, ⟨689, true, (6561/40000)⟩, ⟨679, true, (147277/1000000)⟩, ⟨368, true, (64761/500000)⟩, ⟨267, true, (136481/1000000)⟩, ⟨236, true, (80623/500000)⟩, ⟨268, true, (45793/250000)⟩, ⟨68, true, (37709/250000)⟩, ⟨678, true, (6297/62500)⟩, ⟨469, true, (46747/250000)⟩, ⟨169, true, (96417/1000000)⟩, ⟨158, true, (404941/1000000)⟩, ⟨239, true, (34973/100000)⟩, ⟨89, true, (15539/40000)⟩, ⟨45, true, (98147/250000)⟩, ⟨39, true, (342879/1000000)⟩, ⟨178, true, (23411/250000)⟩, ⟨156, true, (7207/50000)⟩, ⟨168, true, (66413/500000)⟩, ⟨479, true, (3081/25000)⟩, ⟨47, true, (123663/1000000)⟩, ⟨246, true, (79497/500000)⟩, ⟨36, true, (17229/125000)⟩, ⟨369, true, (112047/1000000)⟩, ⟨38, true, (117491/1000000)⟩, ⟨189, true, (28293/250000)⟩, ⟨139, true, (62449/500000)⟩, ⟨59, true, (66739/500000)⟩, ⟨346, true, (320967/1000000)⟩, ⟨234, true, (16643/50000)⟩, ⟨58, true, (353017/500000)⟩, ⟨467, true, (20009/200000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨158, false, (204706053239/250000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨89, false, (875009/1000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 24, 25, 29, 30, 32, 34, 35, 36, 37, 38, 44, 45, 48, 49, 50, 51, 56, 59, 62, 68, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [44, 63, 71, 74, 32, 64, 31], ⟨179, true, (103333/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [43, 63, 26, 66, 36, 88, 19], ⟨237, true, (80663/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [44, 64, 27, 67, 36, 11, 31], ⟨367, true, (71989/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [43, 65, 7, 66, 95, 33, 24], ⟨37, true, (2549/12500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [44, 66, 8, 67, 60, 37], ⟨57, false, (15509/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [45, 67, 9, 68, 41, 24], ⟨78, true, (73989/500000)⟩⟩, ⟨.polynomial 54, [11, 20], ⟨58, true, (141773/200000)⟩⟩, ⟨.polynomial 55, [3, 33, 84], ⟨34, true, (420583/1000000)⟩⟩]
def state20 : List Endpoint := [⟨34, true, (420583/1000000)⟩, ⟨58, true, (141773/200000)⟩, ⟨78, true, (73989/500000)⟩, ⟨57, false, (15509/25000)⟩, ⟨37, true, (2549/12500)⟩, ⟨367, true, (71989/500000)⟩, ⟨237, true, (80663/500000)⟩, ⟨179, true, (103333/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [36, 10, 80], ⟨13, true, (89187/250000)⟩⟩, ⟨.polynomial 57, [35, 3, 74], ⟨48, true, (364641/1000000)⟩⟩, ⟨.polynomial 58, [101, 98, 25], ⟨49, true, (93247/250000)⟩⟩, ⟨.polynomial 59, [13, 24, 35], ⟨18, true, (204789/500000)⟩⟩, ⟨.polynomial 60, [17, 100, 20], ⟨79, true, (17077/50000)⟩⟩, ⟨.polynomial 61, [26, 101, 20], ⟨89, true, (407861/1000000)⟩⟩, ⟨.polynomial 62, [12, 99, 91], ⟨234, true, (173663/500000)⟩⟩, ⟨.polynomial 63, [26, 97, 87], ⟨123, true, (173623/500000)⟩⟩]
def state21 : List Endpoint := [⟨123, true, (173623/500000)⟩, ⟨234, true, (173663/500000)⟩, ⟨89, true, (407861/1000000)⟩, ⟨79, true, (17077/50000)⟩, ⟨18, true, (204789/500000)⟩, ⟨49, true, (93247/250000)⟩, ⟨48, true, (364641/1000000)⟩, ⟨13, true, (89187/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [43, 96, 31], ⟨249, true, (219491/500000)⟩⟩, ⟨.polynomial 65, [100, 97, 20], ⟨259, true, (346319/1000000)⟩⟩, ⟨.polynomial 66, [28, 98, 26], ⟨279, true, (188379/500000)⟩⟩, ⟨.polynomial 67, [31, 99, 26], ⟨289, true, (440197/1000000)⟩⟩, ⟨.polynomial 68, [97, 17, 57], ⟨346, true, (337023/1000000)⟩⟩, ⟨.polynomial 70, [84, 25, 83], ⟨589, true, (87259/250000)⟩⟩, ⟨.polynomial 2, [118, 15, 117, 52, 83], ⟨28, true, (56857/500000)⟩⟩, ⟨.polynomial 4, [114, 16, 13, 113, 82], ⟨68, true, (151469/1000000)⟩⟩]
def state22 : List Endpoint := [⟨68, true, (151469/1000000)⟩, ⟨28, true, (56857/500000)⟩, ⟨589, true, (87259/250000)⟩, ⟨346, true, (337023/1000000)⟩, ⟨289, true, (440197/1000000)⟩, ⟨279, true, (188379/500000)⟩, ⟨259, true, (346319/1000000)⟩, ⟨249, true, (219491/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 71, [17, 113, 57, 12, 79], ⟨15, true, (6891/50000)⟩⟩, ⟨.polynomial 6, [10, 100, 9, 104, 71], ⟨235, true, (10093/31250)⟩⟩, ⟨.polynomial 73, [105, 98, 5, 101, 72], ⟨356, true, (2941/12500)⟩⟩, ⟨.polynomial 74, [2, 5, 20, 91, 68], ⟨59, true, (69629/500000)⟩⟩, ⟨.polynomial 11, [19, 92, 117, 103, 85], ⟨139, true, (25371/200000)⟩⟩, ⟨.polynomial 12, [17, 93, 118, 46, 86], ⟨189, true, (29089/250000)⟩⟩, ⟨.polynomial 15, [7, 103, 23, 117, 80], ⟨38, true, (118349/1000000)⟩⟩, ⟨.polynomial 16, [24, 93, 17, 94, 71], ⟨78, true, (75491/500000)⟩⟩]
def state23 : List Endpoint := [⟨78, true, (75491/500000)⟩, ⟨38, true, (118349/1000000)⟩, ⟨189, true, (29089/250000)⟩, ⟨139, true, (25371/200000)⟩, ⟨59, true, (69629/500000)⟩, ⟨356, true, (2941/12500)⟩, ⟨235, true, (10093/31250)⟩, ⟨15, true, (6891/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨78, true, (75491/500000)⟩, ⟨38, true, (118349/1000000)⟩, ⟨189, true, (29089/250000)⟩, ⟨139, true, (25371/200000)⟩, ⟨59, true, (69629/500000)⟩, ⟨356, true, (2941/12500)⟩, ⟨235, true, (10093/31250)⟩, ⟨68, true, (151469/1000000)⟩, ⟨28, true, (56857/500000)⟩, ⟨589, true, (87259/250000)⟩, ⟨346, true, (337023/1000000)⟩, ⟨289, true, (440197/1000000)⟩, ⟨279, true, (188379/500000)⟩, ⟨259, true, (346319/1000000)⟩, ⟨249, true, (219491/500000)⟩, ⟨123, true, (173623/500000)⟩, ⟨234, true, (173663/500000)⟩, ⟨79, true, (17077/50000)⟩, ⟨49, true, (93247/250000)⟩, ⟨34, true, (420583/1000000)⟩, ⟨58, true, (141773/200000)⟩, ⟨57, false, (15509/25000)⟩, ⟨237, true, (80663/500000)⟩, ⟨179, true, (103333/1000000)⟩, ⟨127, true, (377359/1000000)⟩, ⟨27, true, (147081/1000000)⟩, ⟨16, true, (31479/250000)⟩, ⟨579, true, (40759/250000)⟩, ⟨67, true, (101263/1000000)⟩, ⟨57, true, (362467/1000000)⟩, ⟨689, true, (6561/40000)⟩, ⟨236, true, (80623/500000)⟩, ⟨169, true, (96417/1000000)⟩, ⟨45, true, (98147/250000)⟩, ⟨178, true, (23411/250000)⟩, ⟨156, true, (7207/50000)⟩, ⟨467, true, (20009/200000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨158, false, (204706053239/250000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨89, false, (875009/1000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 24, 25, 27, 30, 31, 32, 33, 34, 36, 37, 38, 39, 43, 48, 52, 54, 55, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 17, [86, 9, 11, 72, 49], ⟨389, true, (188189/1000000)⟩⟩, ⟨.polynomial 75, [72, 19, 33, 20, 4, 91, 58], ⟨369, true, (58023/500000)⟩⟩, ⟨.polynomial 76, [18, 28, 79, 94, 17, 92, 53], ⟨36, true, (143779/1000000)⟩⟩, ⟨.polynomial 22, [81, 27, 72, 25, 77, 87, 48], ⟨257, true, (1611/8000)⟩⟩, ⟨.polynomial 77, [81, 83, 75, 18, 14, 84, 56], ⟨146, true, (8187/50000)⟩⟩, ⟨.polynomial 26, [38, 76, 94, 82, 95, 79, 64], ⟨456, true, (208249/1000000)⟩⟩, ⟨.polynomial 78, [95, 44, 34, 80, 35, 77, 65], ⟨567, true, (82303/500000)⟩⟩, ⟨.polynomial 86, [102, 1, 13, 97, 101, 17, 67], ⟨246, true, (33049/200000)⟩⟩]
def state24 : List Endpoint := [⟨246, true, (33049/200000)⟩, ⟨567, true, (82303/500000)⟩, ⟨456, true, (208249/1000000)⟩, ⟨146, true, (8187/50000)⟩, ⟨257, true, (1611/8000)⟩, ⟨36, true, (143779/1000000)⟩, ⟨369, true, (58023/500000)⟩, ⟨389, true, (188189/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [102, 72, 28, 92, 16, 76, 57], ⟨47, true, (62081/500000)⟩⟩, ⟨.polynomial 80, [93, 18, 21, 76, 23, 71, 58], ⟨479, true, (26257/200000)⟩⟩, ⟨.polynomial 32, [82, 36, 30, 81, 11, 45, 70], ⟨168, true, (5443/40000)⟩⟩, ⟨.polynomial 81, [31, 43, 20, 37, 15, 0, 65], ⟨156, true, (149993/1000000)⟩⟩, ⟨.polynomial 34, [28, 46, 97, 82, 27, 76, 57], ⟨278, true, (132221/1000000)⟩⟩, ⟨.polynomial 82, [87, 74, 76, 83, 16, 75, 55], ⟨178, true, (93889/1000000)⟩⟩, ⟨.polynomial 35, [105, 75, 86, 31, 15, 41, 69], ⟨379, true, (187429/1000000)⟩⟩, ⟨.polynomial 37, [12, 102, 13], ⟨39, true, (14113/40000)⟩⟩]
def state25 : List Endpoint := [⟨39, true, (14113/40000)⟩, ⟨379, true, (187429/1000000)⟩, ⟨178, true, (93889/1000000)⟩, ⟨278, true, (132221/1000000)⟩, ⟨156, true, (149993/1000000)⟩, ⟨168, true, (5443/40000)⟩, ⟨479, true, (26257/200000)⟩, ⟨47, true, (62081/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 38, [106, 105, 10], ⟨45, true, (394249/1000000)⟩⟩, ⟨.polynomial 39, [8, 17, 81], ⟨48, true, (23009/62500)⟩⟩, ⟨.polynomial 40, [44, 25, 7], ⟨18, true, (20673/50000)⟩⟩, ⟨.polynomial 41, [26, 106, 49], ⟨89, true, (204247/500000)⟩⟩, ⟨.polynomial 43, [51, 99, 18], ⟨239, true, (92573/250000)⟩⟩, ⟨.polynomial 45, [105, 8, 85], ⟨248, true, (318221/1000000)⟩⟩, ⟨.polynomial 47, [18, 9, 84], ⟨258, true, (106649/250000)⟩⟩, ⟨.polynomial 48, [99, 8, 13], ⟨349, true, (205857/500000)⟩⟩]
def state26 : List Endpoint := [⟨349, true, (205857/500000)⟩, ⟨258, true, (106649/250000)⟩, ⟨248, true, (318221/1000000)⟩, ⟨239, true, (92573/250000)⟩, ⟨89, true, (204247/500000)⟩, ⟨18, true, (20673/50000)⟩, ⟨48, true, (23009/62500)⟩, ⟨45, true, (394249/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 85, [61, 86, 10], ⟨158, true, (202593/500000)⟩⟩, ⟨.polynomial 51, [41], ⟨123, true, (173663/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 31, 115, 23, 114, 29, 89], ⟨169, true, (96627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [86, 98, 53, 24, 45, 3, 92], ⟨469, true, (2433/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [87, 99, 54, 25, 28, 98, 14], ⟨678, true, (101479/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [87, 23, 118, 119, 11, 49], ⟨68, true, (37991/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [88, 24, 119, 120, 38, 8, 7], ⟨268, true, (46679/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [88, 26, 57, 121, 126, 47, 5], ⟨236, true, (2613/15625)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (2613/15625)⟩, ⟨268, true, (46679/250000)⟩, ⟨68, true, (37991/250000)⟩, ⟨678, true, (101479/1000000)⟩, ⟨469, true, (2433/12500)⟩, ⟨169, true, (96627/1000000)⟩, ⟨123, true, (173663/500000)⟩, ⟨158, true, (202593/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [89, 27, 58, 122, 57, 116, 56], ⟨267, true, (70033/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [54, 26, 61, 122, 34, 105, 103], ⟨368, true, (130087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [87, 105, 115, 2, 46, 19, 57], ⟨679, true, (77203/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [88, 106, 116, 3, 46, 34, 37], ⟨689, true, (172879/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [86, 100, 23, 120, 130, 19, 56], ⟨57, true, (45479/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [87, 101, 24, 121, 129, 127, 7], ⟨67, true, (6339/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [88, 102, 25, 122, 51, 104, 47], ⟨579, true, (82889/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [87, 28, 8, 120, 52, 102, 48], ⟨569, true, (164021/1000000)⟩⟩]
def state28 : List Endpoint := [⟨569, true, (164021/1000000)⟩, ⟨579, true, (82889/500000)⟩, ⟨67, true, (6339/62500)⟩, ⟨57, true, (45479/125000)⟩, ⟨689, true, (172879/1000000)⟩, ⟨679, true, (77203/500000)⟩, ⟨368, true, (130087/1000000)⟩, ⟨267, true, (70033/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨569, true, (164021/1000000)⟩, ⟨579, true, (82889/500000)⟩, ⟨67, true, (6339/62500)⟩, ⟨57, true, (45479/125000)⟩, ⟨689, true, (172879/1000000)⟩, ⟨679, true, (77203/500000)⟩, ⟨368, true, (130087/1000000)⟩, ⟨267, true, (70033/500000)⟩, ⟨236, true, (2613/15625)⟩, ⟨268, true, (46679/250000)⟩, ⟨68, true, (37991/250000)⟩, ⟨678, true, (101479/1000000)⟩, ⟨469, true, (2433/12500)⟩, ⟨169, true, (96627/1000000)⟩, ⟨123, true, (173663/500000)⟩, ⟨158, true, (202593/500000)⟩, ⟨239, true, (92573/250000)⟩, ⟨89, true, (204247/500000)⟩, ⟨18, true, (20673/50000)⟩, ⟨45, true, (394249/1000000)⟩, ⟨39, true, (14113/40000)⟩, ⟨156, true, (149993/1000000)⟩, ⟨168, true, (5443/40000)⟩, ⟨479, true, (26257/200000)⟩, ⟨47, true, (62081/500000)⟩, ⟨246, true, (33049/200000)⟩, ⟨36, true, (143779/1000000)⟩, ⟨369, true, (58023/500000)⟩, ⟨38, true, (118349/1000000)⟩, ⟨189, true, (29089/250000)⟩, ⟨139, true, (25371/200000)⟩, ⟨59, true, (69629/500000)⟩, ⟨346, true, (337023/1000000)⟩, ⟨234, true, (173663/500000)⟩, ⟨58, true, (141773/200000)⟩, ⟨27, true, (147081/1000000)⟩, ⟨467, true, (20009/200000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨158, false, (204706053239/250000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨89, false, (875009/1000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 23, 24, 28, 29, 30, 31, 32, 37, 38, 41, 42, 43, 44, 50, 56, 60, 65, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [47, 4, 79, 9, 93, 18, 88], ⟨16, true, (127021/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [47, 69, 74, 77, 15, 86, 84], ⟨127, true, (77217/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [45, 64, 72, 75, 32, 65, 31], ⟨179, true, (104353/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [44, 64, 26, 67, 36, 89, 19], ⟨237, true, (33229/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [45, 65, 27, 68, 36, 10, 31], ⟨367, true, (149177/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [44, 66, 6, 67, 96, 33, 25], ⟨37, true, (20589/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [45, 67, 7, 68, 61, 37], ⟨57, false, (309789/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [46, 68, 8, 69, 41, 24], ⟨78, true, (151067/1000000)⟩⟩]
def state29 : List Endpoint := [⟨78, true, (151067/1000000)⟩, ⟨57, false, (309789/500000)⟩, ⟨37, true, (20589/100000)⟩, ⟨367, true, (149177/1000000)⟩, ⟨237, true, (33229/200000)⟩, ⟨179, true, (104353/1000000)⟩, ⟨127, true, (77217/200000)⟩, ⟨16, true, (127021/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 54, [10, 19], ⟨58, true, (709753/1000000)⟩⟩, ⟨.polynomial 55, [3, 33, 85], ⟨34, true, (105763/250000)⟩⟩, ⟨.polynomial 56, [36, 9, 81], ⟨13, true, (1819/5000)⟩⟩, ⟨.polynomial 57, [35, 3, 75], ⟨48, true, (368229/1000000)⟩⟩, ⟨.polynomial 58, [102, 99, 24], ⟨49, true, (2379/6250)⟩⟩, ⟨.polynomial 59, [12, 23, 35], ⟨18, true, (20753/50000)⟩⟩, ⟨.polynomial 60, [16, 101, 19], ⟨79, true, (34883/100000)⟩⟩, ⟨.polynomial 61, [25, 102, 19], ⟨89, true, (417843/1000000)⟩⟩]
def state30 : List Endpoint := [⟨89, true, (417843/1000000)⟩, ⟨79, true, (34883/100000)⟩, ⟨18, true, (20753/50000)⟩, ⟨49, true, (2379/6250)⟩, ⟨48, true, (368229/1000000)⟩, ⟨13, true, (1819/5000)⟩, ⟨34, true, (105763/250000)⟩, ⟨58, true, (709753/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 62, [12, 100, 92], ⟨234, true, (70429/200000)⟩⟩, ⟨.polynomial 63, [25, 98, 88], ⟨123, true, (22077/62500)⟩⟩, ⟨.polynomial 64, [43, 97, 30], ⟨249, true, (90577/200000)⟩⟩, ⟨.polynomial 65, [101, 98, 19], ⟨259, true, (350021/1000000)⟩⟩, ⟨.polynomial 66, [27, 99, 25], ⟨279, true, (24217/62500)⟩⟩, ⟨.polynomial 67, [30, 100, 25], ⟨289, true, (90519/200000)⟩⟩, ⟨.polynomial 68, [98, 17, 58], ⟨346, true, (171111/500000)⟩⟩, ⟨.polynomial 70, [85, 24, 84], ⟨589, true, (175889/500000)⟩⟩]
def state31 : List Endpoint := [⟨589, true, (175889/500000)⟩, ⟨346, true, (171111/500000)⟩, ⟨289, true, (90519/200000)⟩, ⟨279, true, (24217/62500)⟩, ⟨259, true, (350021/1000000)⟩, ⟨249, true, (90577/200000)⟩, ⟨123, true, (22077/62500)⟩, ⟨234, true, (70429/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 2, [119, 15, 118, 52, 84], ⟨28, true, (22817/200000)⟩⟩, ⟨.polynomial 4, [115, 16, 13, 114, 83], ⟨68, true, (152101/1000000)⟩⟩, ⟨.polynomial 71, [17, 114, 57, 12, 80], ⟨15, true, (35373/250000)⟩⟩, ⟨.polynomial 6, [10, 101, 9, 105, 72], ⟨235, true, (327831/1000000)⟩⟩, ⟨.polynomial 73, [106, 99, 5, 102, 73], ⟨356, true, (4769/20000)⟩⟩, ⟨.polynomial 74, [2, 5, 20, 92, 69], ⟨59, true, (70699/500000)⟩⟩, ⟨.polynomial 11, [19, 93, 118, 104, 86], ⟨139, true, (127863/1000000)⟩⟩, ⟨.polynomial 12, [17, 94, 119, 46, 87], ⟨189, true, (58587/500000)⟩⟩]
def state32 : List Endpoint := [⟨189, true, (58587/500000)⟩, ⟨139, true, (127863/1000000)⟩, ⟨59, true, (70699/500000)⟩, ⟨356, true, (4769/20000)⟩, ⟨235, true, (327831/1000000)⟩, ⟨15, true, (35373/250000)⟩, ⟨68, true, (152101/1000000)⟩, ⟨28, true, (22817/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨189, true, (58587/500000)⟩, ⟨139, true, (127863/1000000)⟩, ⟨59, true, (70699/500000)⟩, ⟨356, true, (4769/20000)⟩, ⟨235, true, (327831/1000000)⟩, ⟨68, true, (152101/1000000)⟩, ⟨28, true, (22817/200000)⟩, ⟨589, true, (175889/500000)⟩, ⟨346, true, (171111/500000)⟩, ⟨289, true, (90519/200000)⟩, ⟨279, true, (24217/62500)⟩, ⟨259, true, (350021/1000000)⟩, ⟨249, true, (90577/200000)⟩, ⟨123, true, (22077/62500)⟩, ⟨234, true, (70429/200000)⟩, ⟨89, true, (417843/1000000)⟩, ⟨79, true, (34883/100000)⟩, ⟨49, true, (2379/6250)⟩, ⟨34, true, (105763/250000)⟩, ⟨58, true, (709753/1000000)⟩, ⟨57, false, (309789/500000)⟩, ⟨237, true, (33229/200000)⟩, ⟨179, true, (104353/1000000)⟩, ⟨127, true, (77217/200000)⟩, ⟨16, true, (127021/1000000)⟩, ⟨579, true, (82889/500000)⟩, ⟨67, true, (6339/62500)⟩, ⟨57, true, (45479/125000)⟩, ⟨689, true, (172879/1000000)⟩, ⟨236, true, (2613/15625)⟩, ⟨169, true, (96627/1000000)⟩, ⟨45, true, (394249/1000000)⟩, ⟨156, true, (149993/1000000)⟩, ⟨27, true, (147081/1000000)⟩, ⟨467, true, (20009/200000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨158, false, (204706053239/250000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨89, false, (875009/1000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 40, 45, 51, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 15, [6, 70, 19, 84, 47], ⟨38, true, (4743/40000)⟩⟩, ⟨.polynomial 16, [20, 60, 16, 61, 38], ⟨78, true, (152451/1000000)⟩⟩, ⟨.polynomial 17, [86, 9, 11, 72, 49], ⟨389, true, (19269/100000)⟩⟩, ⟨.polynomial 75, [72, 20, 33, 21, 4, 91, 58], ⟨369, true, (23511/200000)⟩⟩, ⟨.polynomial 76, [18, 28, 79, 94, 17, 92, 53], ⟨36, true, (29111/200000)⟩⟩, ⟨.polynomial 22, [81, 28, 72, 26, 77, 87, 48], ⟨257, true, (204881/1000000)⟩⟩, ⟨.polynomial 77, [81, 83, 75, 18, 14, 84, 56], ⟨146, true, (10383/62500)⟩⟩, ⟨.polynomial 87, [66, 21, 16, 81, 17, 80, 49], ⟨278, true, (134849/1000000)⟩⟩]
def state33 : List Endpoint := [⟨278, true, (134849/1000000)⟩, ⟨146, true, (10383/62500)⟩, ⟨257, true, (204881/1000000)⟩, ⟨36, true, (29111/200000)⟩, ⟨369, true, (23511/200000)⟩, ⟨389, true, (19269/100000)⟩, ⟨78, true, (152451/1000000)⟩, ⟨38, true, (4743/40000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 26, [39, 77, 95, 83, 96, 80, 65], ⟨456, true, (104243/500000)⟩⟩, ⟨.polynomial 78, [96, 45, 35, 81, 36, 78, 66], ⟨567, true, (164933/1000000)⟩⟩, ⟨.polynomial 86, [103, 1, 14, 98, 102, 18, 68], ⟨246, true, (167461/1000000)⟩⟩, ⟨.polynomial 30, [103, 73, 30, 93, 17, 77, 58], ⟨47, true, (7769/62500)⟩⟩, ⟨.polynomial 80, [94, 19, 22, 77, 24, 72, 59], ⟨479, true, (134369/1000000)⟩⟩, ⟨.polynomial 32, [83, 37, 32, 82, 12, 45, 71], ⟨168, true, (68681/500000)⟩⟩, ⟨.polynomial 81, [33, 44, 21, 38, 16, 0, 66], ⟨156, true, (3791/25000)⟩⟩, ⟨.polynomial 82, [87, 74, 76, 83, 16, 75, 55], ⟨178, true, (18803/200000)⟩⟩]
def state34 : List Endpoint := [⟨178, true, (18803/200000)⟩, ⟨156, true, (3791/25000)⟩, ⟨168, true, (68681/500000)⟩, ⟨479, true, (134369/1000000)⟩, ⟨47, true, (7769/62500)⟩, ⟨246, true, (167461/1000000)⟩, ⟨567, true, (164933/1000000)⟩, ⟨456, true, (104243/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 35, [105, 75, 86, 32, 15, 41, 69], ⟨379, true, (190167/1000000)⟩⟩, ⟨.polynomial 37, [12, 102, 13], ⟨39, true, (35611/100000)⟩⟩, ⟨.polynomial 38, [106, 105, 9], ⟨45, true, (197243/500000)⟩⟩, ⟨.polynomial 39, [7, 17, 81], ⟨48, true, (73951/200000)⟩⟩, ⟨.polynomial 40, [44, 25, 6], ⟨18, true, (104121/250000)⟩⟩, ⟨.polynomial 41, [26, 106, 49], ⟨89, true, (20899/50000)⟩⟩, ⟨.polynomial 43, [51, 99, 18], ⟨239, true, (377787/1000000)⟩⟩, ⟨.polynomial 45, [105, 15, 85], ⟨248, true, (320849/1000000)⟩⟩]
def state35 : List Endpoint := [⟨248, true, (320849/1000000)⟩, ⟨239, true, (377787/1000000)⟩, ⟨89, true, (20899/50000)⟩, ⟨18, true, (104121/250000)⟩, ⟨48, true, (73951/200000)⟩, ⟨45, true, (197243/500000)⟩, ⟨39, true, (35611/100000)⟩, ⟨379, true, (190167/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 47, [18, 16, 84], ⟨258, true, (43273/100000)⟩⟩, ⟨.polynomial 48, [99, 8, 12], ⟨349, true, (6524/15625)⟩⟩, ⟨.polynomial 85, [61, 86, 10], ⟨158, true, (6333/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 30, 114, 22, 113, 28, 88], ⟨169, true, (19347/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [85, 97, 52, 23, 45, 2, 91], ⟨469, true, (19741/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [86, 98, 53, 24, 27, 97, 13], ⟨678, true, (101719/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [86, 21, 117, 118, 10, 49], ⟨68, true, (38079/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [87, 22, 118, 119, 37, 7, 6], ⟨268, true, (188219/1000000)⟩⟩]
def state36 : List Endpoint := [⟨268, true, (188219/1000000)⟩, ⟨68, true, (38079/250000)⟩, ⟨678, true, (101719/1000000)⟩, ⟨469, true, (19741/100000)⟩, ⟨169, true, (19347/200000)⟩, ⟨158, true, (6333/15625)⟩, ⟨349, true, (6524/15625)⟩, ⟨258, true, (43273/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [87, 25, 56, 120, 125, 46, 45], ⟨236, true, (42289/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [88, 26, 57, 121, 66, 115, 56], ⟨267, true, (3533/25000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [54, 24, 60, 121, 33, 104, 102], ⟨368, true, (8141/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [86, 104, 114, 2, 45, 18, 57], ⟨679, true, (2454/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [87, 105, 115, 3, 45, 33, 36], ⟨689, true, (87939/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [85, 99, 29, 119, 129, 18, 56], ⟨57, true, (364473/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [86, 100, 30, 120, 128, 126, 7], ⟨67, true, (4059/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [87, 101, 31, 121, 50, 103, 46], ⟨579, true, (166699/1000000)⟩⟩]
def state37 : List Endpoint := [⟨579, true, (166699/1000000)⟩, ⟨67, true, (4059/40000)⟩, ⟨57, true, (364473/1000000)⟩, ⟨689, true, (87939/500000)⟩, ⟨679, true, (2454/15625)⟩, ⟨368, true, (8141/62500)⟩, ⟨267, true, (3533/25000)⟩, ⟨236, true, (42289/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨579, true, (166699/1000000)⟩, ⟨67, true, (4059/40000)⟩, ⟨57, true, (364473/1000000)⟩, ⟨689, true, (87939/500000)⟩, ⟨679, true, (2454/15625)⟩, ⟨368, true, (8141/62500)⟩, ⟨267, true, (3533/25000)⟩, ⟨236, true, (42289/250000)⟩, ⟨268, true, (188219/1000000)⟩, ⟨68, true, (38079/250000)⟩, ⟨678, true, (101719/1000000)⟩, ⟨469, true, (19741/100000)⟩, ⟨169, true, (19347/200000)⟩, ⟨158, true, (6333/15625)⟩, ⟨239, true, (377787/1000000)⟩, ⟨89, true, (20899/50000)⟩, ⟨18, true, (104121/250000)⟩, ⟨45, true, (197243/500000)⟩, ⟨39, true, (35611/100000)⟩, ⟨156, true, (3791/25000)⟩, ⟨168, true, (68681/500000)⟩, ⟨479, true, (134369/1000000)⟩, ⟨47, true, (7769/62500)⟩, ⟨246, true, (167461/1000000)⟩, ⟨36, true, (29111/200000)⟩, ⟨369, true, (23511/200000)⟩, ⟨38, true, (4743/40000)⟩, ⟨189, true, (58587/500000)⟩, ⟨139, true, (127863/1000000)⟩, ⟨59, true, (70699/500000)⟩, ⟨589, true, (175889/500000)⟩, ⟨346, true, (171111/500000)⟩, ⟨259, true, (350021/1000000)⟩, ⟨123, true, (22077/62500)⟩, ⟨234, true, (70429/200000)⟩, ⟨58, true, (709753/1000000)⟩, ⟨27, true, (147081/1000000)⟩, ⟨467, true, (20009/200000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨158, false, (204706053239/250000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨89, false, (875009/1000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 21, 22, 25, 26, 27, 28, 29, 35, 36, 39, 40, 41, 42, 47, 48, 51, 53, 54, 59, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [49, 20, 8, 82, 32, 64, 30], ⟨569, true, (41337/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [49, 4, 81, 9, 95, 17, 90], ⟨16, true, (63671/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [49, 71, 76, 79, 35, 88, 86], ⟨127, true, (387627/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [47, 66, 74, 77, 31, 67, 30], ⟨179, true, (20943/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [46, 66, 25, 69, 38, 91, 18], ⟨237, true, (1049/6250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [47, 67, 26, 70, 36, 10, 30], ⟨367, true, (9437/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [46, 68, 6, 69, 98, 32, 24], ⟨37, true, (206499/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [47, 69, 7, 70, 63, 36], ⟨57, false, (619289/1000000)⟩⟩]
def state38 : List Endpoint := [⟨57, false, (619289/1000000)⟩, ⟨37, true, (206499/1000000)⟩, ⟨367, true, (9437/62500)⟩, ⟨237, true, (1049/6250)⟩, ⟨179, true, (20943/200000)⟩, ⟨127, true, (387627/1000000)⟩, ⟨16, true, (63671/500000)⟩, ⟨569, true, (41337/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [48, 70, 8, 71, 43, 23], ⟨78, true, (15247/100000)⟩⟩, ⟨.polynomial 54, [10, 19], ⟨58, true, (177511/250000)⟩⟩, ⟨.polynomial 55, [3, 32, 87], ⟨34, true, (423803/1000000)⟩⟩, ⟨.polynomial 56, [35, 9, 83], ⟨13, true, (365897/1000000)⟩⟩, ⟨.polynomial 57, [34, 3, 77], ⟨48, true, (184887/500000)⟩⟩, ⟨.polynomial 58, [104, 101, 24], ⟨49, true, (38341/100000)⟩⟩, ⟨.polynomial 59, [12, 23, 34], ⟨18, true, (20851/50000)⟩⟩, ⟨.polynomial 60, [16, 103, 19], ⟨79, true, (351531/1000000)⟩⟩]
def state39 : List Endpoint := [⟨79, true, (351531/1000000)⟩, ⟨18, true, (20851/50000)⟩, ⟨49, true, (38341/100000)⟩, ⟨48, true, (184887/500000)⟩, ⟨13, true, (365897/1000000)⟩, ⟨34, true, (423803/1000000)⟩, ⟨58, true, (177511/250000)⟩, ⟨78, true, (15247/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 61, [25, 104, 19], ⟨89, true, (210597/500000)⟩⟩, ⟨.polynomial 62, [12, 102, 94], ⟨234, true, (4423/12500)⟩⟩, ⟨.polynomial 63, [25, 100, 90], ⟨123, true, (88789/250000)⟩⟩, ⟨.polynomial 64, [42, 99, 30], ⟨249, true, (457871/1000000)⟩⟩, ⟨.polynomial 65, [103, 100, 19], ⟨259, true, (87837/250000)⟩⟩, ⟨.polynomial 66, [27, 101, 25], ⟨279, true, (24461/62500)⟩⟩, ⟨.polynomial 67, [30, 102, 25], ⟨289, true, (457097/1000000)⟩⟩, ⟨.polynomial 68, [100, 17, 60], ⟨346, true, (344037/1000000)⟩⟩]
def state40 : List Endpoint := [⟨346, true, (344037/1000000)⟩, ⟨289, true, (457097/1000000)⟩, ⟨279, true, (24461/62500)⟩, ⟨259, true, (87837/250000)⟩, ⟨249, true, (457871/1000000)⟩, ⟨123, true, (88789/250000)⟩, ⟨234, true, (4423/12500)⟩, ⟨89, true, (210597/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 70, [87, 24, 86], ⟨589, true, (352699/1000000)⟩⟩, ⟨.polynomial 2, [121, 15, 120, 51, 86], ⟨28, true, (114189/1000000)⟩⟩, ⟨.polynomial 4, [117, 16, 13, 116, 85], ⟨68, true, (3809/25000)⟩⟩, ⟨.polynomial 71, [17, 116, 56, 12, 82], ⟨15, true, (28571/200000)⟩⟩, ⟨.polynomial 6, [10, 103, 9, 107, 74], ⟨235, true, (8237/25000)⟩⟩, ⟨.polynomial 73, [108, 101, 5, 104, 75], ⟨356, true, (59889/250000)⟩⟩, ⟨.polynomial 74, [2, 5, 20, 94, 71], ⟨59, true, (71089/500000)⟩⟩, ⟨.polynomial 11, [19, 95, 120, 106, 88], ⟨139, true, (64081/500000)⟩⟩]
def state41 : List Endpoint := [⟨139, true, (64081/500000)⟩, ⟨59, true, (71089/500000)⟩, ⟨356, true, (59889/250000)⟩, ⟨235, true, (8237/25000)⟩, ⟨15, true, (28571/200000)⟩, ⟨68, true, (3809/25000)⟩, ⟨28, true, (114189/1000000)⟩, ⟨589, true, (352699/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨139, true, (64081/500000)⟩, ⟨59, true, (71089/500000)⟩, ⟨356, true, (59889/250000)⟩, ⟨235, true, (8237/25000)⟩, ⟨68, true, (3809/25000)⟩, ⟨28, true, (114189/1000000)⟩, ⟨589, true, (352699/1000000)⟩, ⟨346, true, (344037/1000000)⟩, ⟨289, true, (457097/1000000)⟩, ⟨279, true, (24461/62500)⟩, ⟨259, true, (87837/250000)⟩, ⟨249, true, (457871/1000000)⟩, ⟨123, true, (88789/250000)⟩, ⟨234, true, (4423/12500)⟩, ⟨89, true, (210597/500000)⟩, ⟨79, true, (351531/1000000)⟩, ⟨18, true, (20851/50000)⟩, ⟨49, true, (38341/100000)⟩, ⟨34, true, (423803/1000000)⟩, ⟨58, true, (177511/250000)⟩, ⟨57, false, (619289/1000000)⟩, ⟨237, true, (1049/6250)⟩, ⟨179, true, (20943/200000)⟩, ⟨127, true, (387627/1000000)⟩, ⟨16, true, (63671/500000)⟩, ⟨579, true, (166699/1000000)⟩, ⟨67, true, (4059/40000)⟩, ⟨57, true, (364473/1000000)⟩, ⟨689, true, (87939/500000)⟩, ⟨236, true, (42289/250000)⟩, ⟨169, true, (19347/200000)⟩, ⟨158, true, (6333/15625)⟩, ⟨45, true, (197243/500000)⟩, ⟨156, true, (3791/25000)⟩, ⟨27, true, (147081/1000000)⟩, ⟨467, true, (20009/200000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨158, false, (204706053239/250000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨89, false, (875009/1000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 27, 28, 29, 30, 32, 33, 34, 35, 39, 44, 45, 49, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 12, [16, 62, 87, 31, 55], ⟨189, true, (3671/31250)⟩⟩, ⟨.polynomial 15, [6, 72, 20, 86, 49], ⟨38, true, (118643/1000000)⟩⟩, ⟨.polynomial 16, [21, 62, 16, 63, 40], ⟨78, true, (9559/62500)⟩⟩, ⟨.polynomial 17, [88, 9, 11, 74, 51], ⟨389, true, (48579/250000)⟩⟩, ⟨.polynomial 75, [74, 21, 34, 22, 4, 93, 60], ⟨369, true, (59047/500000)⟩⟩, ⟨.polynomial 76, [18, 29, 81, 96, 17, 94, 55], ⟨36, true, (18267/125000)⟩⟩, ⟨.polynomial 22, [83, 29, 74, 27, 79, 89, 50], ⟨257, true, (329/1600)⟩⟩, ⟨.polynomial 77, [83, 85, 77, 18, 14, 86, 58], ⟨146, true, (83489/500000)⟩⟩]
def state42 : List Endpoint := [⟨146, true, (83489/500000)⟩, ⟨257, true, (329/1600)⟩, ⟨36, true, (18267/125000)⟩, ⟨369, true, (59047/500000)⟩, ⟨389, true, (48579/250000)⟩, ⟨78, true, (9559/62500)⟩, ⟨38, true, (118643/1000000)⟩, ⟨189, true, (3671/31250)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 87, [68, 21, 16, 83, 17, 82, 51], ⟨278, true, (16999/125000)⟩⟩, ⟨.polynomial 26, [41, 79, 97, 85, 98, 82, 67], ⟨456, true, (5213/25000)⟩⟩, ⟨.polynomial 78, [98, 47, 36, 83, 37, 80, 68], ⟨567, true, (82533/500000)⟩⟩, ⟨.polynomial 86, [105, 1, 14, 100, 104, 18, 70], ⟨246, true, (6729/40000)⟩⟩, ⟨.polynomial 30, [105, 75, 31, 95, 17, 79, 60], ⟨47, true, (124349/1000000)⟩⟩, ⟨.polynomial 80, [96, 19, 22, 79, 24, 74, 61], ⟨479, true, (5419/40000)⟩⟩, ⟨.polynomial 32, [85, 38, 33, 84, 12, 47, 73], ⟨168, true, (68867/500000)⟩⟩, ⟨.polynomial 81, [34, 45, 21, 39, 16, 0, 68], ⟨156, true, (76103/500000)⟩⟩]
def state43 : List Endpoint := [⟨156, true, (76103/500000)⟩, ⟨168, true, (68867/500000)⟩, ⟨479, true, (5419/40000)⟩, ⟨47, true, (124349/1000000)⟩, ⟨246, true, (6729/40000)⟩, ⟨567, true, (82533/500000)⟩, ⟨456, true, (5213/25000)⟩, ⟨278, true, (16999/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 82, [89, 76, 78, 85, 16, 77, 57], ⟨178, true, (23513/250000)⟩⟩, ⟨.polynomial 35, [107, 77, 88, 32, 15, 42, 71], ⟨379, true, (95583/500000)⟩⟩, ⟨.polynomial 37, [12, 104, 13], ⟨39, true, (35723/100000)⟩⟩, ⟨.polynomial 38, [108, 107, 9], ⟨45, true, (9863/25000)⟩⟩, ⟨.polynomial 39, [7, 17, 83], ⟨48, true, (370293/1000000)⟩⟩, ⟨.polynomial 40, [45, 25, 6], ⟨18, true, (104359/250000)⟩⟩, ⟨.polynomial 41, [26, 108, 50], ⟨89, true, (210619/500000)⟩⟩, ⟨.polynomial 43, [52, 101, 18], ⟨239, true, (1521/4000)⟩⟩]
def state44 : List Endpoint := [⟨239, true, (1521/4000)⟩, ⟨89, true, (210619/500000)⟩, ⟨18, true, (104359/250000)⟩, ⟨48, true, (370293/1000000)⟩, ⟨45, true, (9863/25000)⟩, ⟨39, true, (35723/100000)⟩, ⟨379, true, (95583/500000)⟩, ⟨178, true, (23513/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 45, [107, 15, 87], ⟨248, true, (40249/125000)⟩⟩, ⟨.polynomial 47, [18, 16, 86], ⟨258, true, (434617/1000000)⟩⟩, ⟨.polynomial 48, [101, 8, 12], ⟨349, true, (419641/1000000)⟩⟩, ⟨.polynomial 85, [63, 88, 10], ⟨158, true, (405349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 30, 116, 22, 115, 28, 90], ⟨169, true, (96767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [87, 99, 53, 23, 46, 2, 93], ⟨469, true, (99189/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 100, 54, 24, 27, 99, 13], ⟨678, true, (101799/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [88, 21, 119, 120, 10, 50], ⟨68, true, (152433/1000000)⟩⟩]
def state45 : List Endpoint := [⟨68, true, (152433/1000000)⟩, ⟨678, true, (101799/1000000)⟩, ⟨469, true, (99189/500000)⟩, ⟨169, true, (96767/1000000)⟩, ⟨158, true, (405349/1000000)⟩, ⟨349, true, (419641/1000000)⟩, ⟨258, true, (434617/1000000)⟩, ⟨248, true, (40249/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [89, 22, 120, 121, 37, 7, 6], ⟨268, true, (188721/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [89, 25, 57, 122, 127, 46, 45], ⟨236, true, (169793/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [90, 26, 58, 123, 68, 117, 57], ⟨267, true, (141573/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [55, 24, 61, 123, 33, 106, 104], ⟨368, true, (16289/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [88, 106, 116, 2, 45, 18, 58], ⟨679, true, (31603/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [89, 107, 117, 3, 45, 33, 36], ⟨689, true, (88483/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [87, 101, 29, 121, 131, 18, 57], ⟨57, true, (14589/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [88, 102, 30, 122, 130, 128, 7], ⟨67, true, (101491/1000000)⟩⟩]
def state46 : List Endpoint := [⟨67, true, (101491/1000000)⟩, ⟨57, true, (14589/40000)⟩, ⟨689, true, (88483/500000)⟩, ⟨679, true, (31603/200000)⟩, ⟨368, true, (16289/125000)⟩, ⟨267, true, (141573/1000000)⟩, ⟨236, true, (169793/1000000)⟩, ⟨268, true, (188721/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨67, true, (101491/1000000)⟩, ⟨57, true, (14589/40000)⟩, ⟨689, true, (88483/500000)⟩, ⟨679, true, (31603/200000)⟩, ⟨368, true, (16289/125000)⟩, ⟨267, true, (141573/1000000)⟩, ⟨236, true, (169793/1000000)⟩, ⟨268, true, (188721/1000000)⟩, ⟨68, true, (152433/1000000)⟩, ⟨678, true, (101799/1000000)⟩, ⟨469, true, (99189/500000)⟩, ⟨169, true, (96767/1000000)⟩, ⟨158, true, (405349/1000000)⟩, ⟨239, true, (1521/4000)⟩, ⟨89, true, (210619/500000)⟩, ⟨18, true, (104359/250000)⟩, ⟨45, true, (9863/25000)⟩, ⟨39, true, (35723/100000)⟩, ⟨156, true, (76103/500000)⟩, ⟨168, true, (68867/500000)⟩, ⟨479, true, (5419/40000)⟩, ⟨47, true, (124349/1000000)⟩, ⟨246, true, (6729/40000)⟩, ⟨278, true, (16999/125000)⟩, ⟨36, true, (18267/125000)⟩, ⟨369, true, (59047/500000)⟩, ⟨38, true, (118643/1000000)⟩, ⟨189, true, (3671/31250)⟩, ⟨139, true, (64081/500000)⟩, ⟨59, true, (71089/500000)⟩, ⟨589, true, (352699/1000000)⟩, ⟨346, true, (344037/1000000)⟩, ⟨259, true, (87837/250000)⟩, ⟨123, true, (88789/250000)⟩, ⟨234, true, (4423/12500)⟩, ⟨58, true, (177511/250000)⟩, ⟨27, true, (147081/1000000)⟩, ⟨467, true, (20009/200000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨158, false, (204706053239/250000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨89, false, (875009/1000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 20, 21, 24, 25, 26, 27, 28, 31, 34, 35, 38, 39, 40, 41, 46, 47, 50, 52, 53, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [51, 65, 23, 85, 32, 67, 30], ⟨579, true, (8351/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [50, 20, 8, 83, 33, 65, 31], ⟨569, true, (5181/31250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [50, 4, 82, 9, 96, 17, 91], ⟨16, true, (127443/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [50, 72, 77, 80, 36, 89, 87], ⟨127, true, (388009/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [48, 67, 75, 78, 32, 68, 31], ⟨179, true, (52417/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [47, 67, 25, 70, 39, 92, 18], ⟨237, true, (42103/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [48, 68, 26, 71, 37, 10, 31], ⟨367, true, (15163/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [47, 69, 6, 70, 99, 33, 24], ⟨37, true, (2067/10000)⟩⟩]
def state47 : List Endpoint := [⟨37, true, (2067/10000)⟩, ⟨367, true, (15163/100000)⟩, ⟨237, true, (42103/250000)⟩, ⟨179, true, (52417/500000)⟩, ⟨127, true, (388009/1000000)⟩, ⟨16, true, (127443/1000000)⟩, ⟨569, true, (5181/31250)⟩, ⟨579, true, (8351/50000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [48, 70, 7, 71, 64, 37], ⟨57, false, (619183/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [49, 71, 8, 72, 44, 23], ⟨78, true, (3059/20000)⟩⟩, ⟨.polynomial 54, [10, 19], ⟨58, true, (35507/50000)⟩⟩, ⟨.polynomial 55, [3, 32, 88], ⟨34, true, (424049/1000000)⟩⟩, ⟨.polynomial 56, [36, 9, 84], ⟨13, true, (366579/1000000)⟩⟩, ⟨.polynomial 57, [34, 3, 78], ⟨48, true, (370299/1000000)⟩⟩, ⟨.polynomial 58, [105, 102, 24], ⟨49, true, (192189/500000)⟩⟩, ⟨.polynomial 59, [12, 23, 34], ⟨18, true, (41761/100000)⟩⟩]
def state48 : List Endpoint := [⟨18, true, (41761/100000)⟩, ⟨49, true, (192189/500000)⟩, ⟨48, true, (370299/1000000)⟩, ⟨13, true, (366579/1000000)⟩, ⟨34, true, (424049/1000000)⟩, ⟨58, true, (35507/50000)⟩, ⟨78, true, (3059/20000)⟩, ⟨57, false, (619183/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 60, [16, 104, 19], ⟨79, true, (176253/500000)⟩⟩, ⟨.polynomial 61, [25, 105, 19], ⟨89, true, (422399/1000000)⟩⟩, ⟨.polynomial 62, [12, 103, 95], ⟨234, true, (88603/250000)⟩⟩, ⟨.polynomial 63, [25, 101, 91], ⟨123, true, (355793/1000000)⟩⟩, ⟨.polynomial 64, [42, 100, 30], ⟨249, true, (459603/1000000)⟩⟩, ⟨.polynomial 65, [104, 101, 19], ⟨259, true, (21987/62500)⟩⟩, ⟨.polynomial 66, [27, 102, 25], ⟨279, true, (98147/250000)⟩⟩, ⟨.polynomial 67, [30, 103, 25], ⟨289, true, (458687/1000000)⟩⟩]
def state49 : List Endpoint := [⟨289, true, (458687/1000000)⟩, ⟨279, true, (98147/250000)⟩, ⟨259, true, (21987/62500)⟩, ⟨249, true, (459603/1000000)⟩, ⟨123, true, (355793/1000000)⟩, ⟨234, true, (88603/250000)⟩, ⟨89, true, (422399/1000000)⟩, ⟨79, true, (176253/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 68, [101, 17, 61], ⟨346, true, (13787/40000)⟩⟩, ⟨.polynomial 70, [88, 24, 87], ⟨589, true, (17651/50000)⟩⟩, ⟨.polynomial 2, [122, 15, 121, 52, 87], ⟨28, true, (114221/1000000)⟩⟩, ⟨.polynomial 4, [118, 16, 13, 117, 86], ⟨68, true, (2382/15625)⟩⟩, ⟨.polynomial 71, [17, 117, 57, 12, 83], ⟨15, true, (143333/1000000)⟩⟩, ⟨.polynomial 6, [10, 104, 9, 108, 75], ⟨235, true, (330033/1000000)⟩⟩, ⟨.polynomial 73, [109, 102, 5, 105, 76], ⟨356, true, (47989/200000)⟩⟩, ⟨.polynomial 74, [2, 5, 20, 95, 72], ⟨59, true, (142451/1000000)⟩⟩]
def state50 : List Endpoint := [⟨59, true, (142451/1000000)⟩, ⟨356, true, (47989/200000)⟩, ⟨235, true, (330033/1000000)⟩, ⟨15, true, (143333/1000000)⟩, ⟨68, true, (2382/15625)⟩, ⟨28, true, (114221/1000000)⟩, ⟨589, true, (17651/50000)⟩, ⟨346, true, (13787/40000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨59, true, (142451/1000000)⟩, ⟨356, true, (47989/200000)⟩, ⟨235, true, (330033/1000000)⟩, ⟨68, true, (2382/15625)⟩, ⟨28, true, (114221/1000000)⟩, ⟨589, true, (17651/50000)⟩, ⟨346, true, (13787/40000)⟩, ⟨289, true, (458687/1000000)⟩, ⟨279, true, (98147/250000)⟩, ⟨259, true, (21987/62500)⟩, ⟨249, true, (459603/1000000)⟩, ⟨123, true, (355793/1000000)⟩, ⟨234, true, (88603/250000)⟩, ⟨89, true, (422399/1000000)⟩, ⟨79, true, (176253/500000)⟩, ⟨18, true, (41761/100000)⟩, ⟨49, true, (192189/500000)⟩, ⟨13, true, (366579/1000000)⟩, ⟨34, true, (424049/1000000)⟩, ⟨58, true, (35507/50000)⟩, ⟨57, false, (619183/1000000)⟩, ⟨237, true, (42103/250000)⟩, ⟨179, true, (52417/500000)⟩, ⟨127, true, (388009/1000000)⟩, ⟨16, true, (127443/1000000)⟩, ⟨579, true, (8351/50000)⟩, ⟨67, true, (101491/1000000)⟩, ⟨57, true, (14589/40000)⟩, ⟨689, true, (88483/500000)⟩, ⟨236, true, (169793/1000000)⟩, ⟨169, true, (96767/1000000)⟩, ⟨158, true, (405349/1000000)⟩, ⟨45, true, (9863/25000)⟩, ⟨156, true, (76103/500000)⟩, ⟨27, true, (147081/1000000)⟩, ⟨467, true, (20009/200000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨158, false, (204706053239/250000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨89, false, (875009/1000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 26, 27, 28, 29, 31, 32, 33, 34, 38, 43, 44, 48, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 11, [17, 62, 87, 73, 55], ⟨139, true, (6413/50000)⟩⟩, ⟨.polynomial 12, [16, 63, 88, 32, 56], ⟨189, true, (58781/500000)⟩⟩, ⟨.polynomial 15, [6, 73, 21, 87, 50], ⟨38, true, (23733/200000)⟩⟩, ⟨.polynomial 16, [22, 63, 16, 64, 41], ⟨78, true, (957/6250)⟩⟩, ⟨.polynomial 17, [89, 9, 11, 75, 52], ⟨389, true, (19489/100000)⟩⟩, ⟨.polynomial 75, [75, 21, 35, 23, 4, 94, 61], ⟨369, true, (29569/250000)⟩⟩, ⟨.polynomial 76, [18, 30, 82, 97, 17, 95, 56], ⟨36, true, (18291/125000)⟩⟩, ⟨.polynomial 22, [84, 30, 75, 28, 80, 90, 51], ⟨257, true, (25729/125000)⟩⟩]
def state51 : List Endpoint := [⟨257, true, (25729/125000)⟩, ⟨36, true, (18291/125000)⟩, ⟨369, true, (29569/250000)⟩, ⟨389, true, (19489/100000)⟩, ⟨78, true, (957/6250)⟩, ⟨38, true, (23733/200000)⟩, ⟨189, true, (58781/500000)⟩, ⟨139, true, (6413/50000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 77, [84, 86, 78, 18, 14, 87, 59], ⟨146, true, (83637/500000)⟩⟩, ⟨.polynomial 87, [69, 21, 16, 84, 17, 83, 52], ⟨278, true, (136373/1000000)⟩⟩, ⟨.polynomial 26, [42, 80, 98, 86, 99, 83, 68], ⟨456, true, (8341/40000)⟩⟩, ⟨.polynomial 78, [99, 48, 37, 84, 38, 81, 69], ⟨567, true, (33023/200000)⟩⟩, ⟨.polynomial 86, [106, 1, 14, 101, 105, 18, 71], ⟨246, true, (16849/100000)⟩⟩, ⟨.polynomial 30, [106, 76, 32, 96, 17, 80, 61], ⟨47, true, (124363/1000000)⟩⟩, ⟨.polynomial 80, [97, 19, 22, 80, 24, 75, 62], ⟨479, true, (135843/1000000)⟩⟩, ⟨.polynomial 32, [86, 39, 34, 85, 12, 48, 74], ⟨168, true, (137857/1000000)⟩⟩]
def state52 : List Endpoint := [⟨168, true, (137857/1000000)⟩, ⟨479, true, (135843/1000000)⟩, ⟨47, true, (124363/1000000)⟩, ⟨246, true, (16849/100000)⟩, ⟨567, true, (33023/200000)⟩, ⟨456, true, (8341/40000)⟩, ⟨278, true, (136373/1000000)⟩, ⟨146, true, (83637/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 81, [35, 46, 21, 40, 16, 0, 69], ⟨156, true, (152393/1000000)⟩⟩, ⟨.polynomial 82, [90, 77, 79, 86, 16, 78, 58], ⟨178, true, (18813/200000)⟩⟩, ⟨.polynomial 35, [108, 78, 89, 32, 15, 43, 72], ⟨379, true, (47881/250000)⟩⟩, ⟨.polynomial 37, [12, 105, 13], ⟨39, true, (89401/250000)⟩⟩, ⟨.polynomial 38, [109, 108, 9], ⟨45, true, (15781/40000)⟩⟩, ⟨.polynomial 39, [7, 17, 84], ⟨48, true, (370483/1000000)⟩⟩, ⟨.polynomial 40, [46, 25, 6], ⟨18, true, (104437/250000)⟩⟩, ⟨.polynomial 41, [26, 109, 51], ⟨89, true, (211207/500000)⟩⟩]
def state53 : List Endpoint := [⟨89, true, (211207/500000)⟩, ⟨18, true, (104437/250000)⟩, ⟨48, true, (370483/1000000)⟩, ⟨45, true, (15781/40000)⟩, ⟨39, true, (89401/250000)⟩, ⟨379, true, (47881/250000)⟩, ⟨178, true, (18813/200000)⟩, ⟨156, true, (152393/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 43, [53, 102, 18], ⟨239, true, (381069/1000000)⟩⟩, ⟨.polynomial 45, [108, 15, 88], ⟨248, true, (322373/1000000)⟩⟩, ⟨.polynomial 47, [18, 16, 87], ⟨258, true, (87041/200000)⟩⟩, ⟨.polynomial 48, [102, 8, 12], ⟨349, true, (420367/1000000)⟩⟩, ⟨.polynomial 85, [64, 89, 10], ⟨158, true, (202681/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 30, 117, 22, 116, 28, 91], ⟨169, true, (96777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [88, 100, 54, 23, 46, 2, 94], ⟨469, true, (198709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [89, 101, 55, 24, 27, 100, 13], ⟨678, true, (101827/1000000)⟩⟩]
def state54 : List Endpoint := [⟨678, true, (101827/1000000)⟩, ⟨469, true, (198709/1000000)⟩, ⟨169, true, (96777/1000000)⟩, ⟨158, true, (202681/500000)⟩, ⟨349, true, (420367/1000000)⟩, ⟨258, true, (87041/200000)⟩, ⟨248, true, (322373/1000000)⟩, ⟨239, true, (381069/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [89, 21, 120, 121, 10, 51], ⟨68, true, (76237/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [90, 22, 121, 122, 37, 7, 6], ⟨268, true, (188881/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [90, 25, 58, 123, 128, 46, 45], ⟨236, true, (42501/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [91, 26, 59, 124, 69, 118, 58], ⟨267, true, (141641/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [56, 24, 62, 124, 33, 107, 105], ⟨368, true, (130331/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [89, 107, 117, 2, 45, 18, 59], ⟨679, true, (6333/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [90, 108, 118, 3, 45, 33, 36], ⟨689, true, (177339/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [88, 102, 29, 122, 132, 18, 58], ⟨57, true, (364807/1000000)⟩⟩]
def state55 : List Endpoint := [⟨57, true, (364807/1000000)⟩, ⟨689, true, (177339/1000000)⟩, ⟨679, true, (6333/40000)⟩, ⟨368, true, (130331/1000000)⟩, ⟨267, true, (141641/1000000)⟩, ⟨236, true, (42501/250000)⟩, ⟨268, true, (188881/1000000)⟩, ⟨68, true, (76237/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨57, true, (364807/1000000)⟩, ⟨689, true, (177339/1000000)⟩, ⟨679, true, (6333/40000)⟩, ⟨368, true, (130331/1000000)⟩, ⟨267, true, (141641/1000000)⟩, ⟨236, true, (42501/250000)⟩, ⟨268, true, (188881/1000000)⟩, ⟨68, true, (76237/500000)⟩, ⟨678, true, (101827/1000000)⟩, ⟨469, true, (198709/1000000)⟩, ⟨169, true, (96777/1000000)⟩, ⟨158, true, (202681/500000)⟩, ⟨239, true, (381069/1000000)⟩, ⟨89, true, (211207/500000)⟩, ⟨18, true, (104437/250000)⟩, ⟨45, true, (15781/40000)⟩, ⟨39, true, (89401/250000)⟩, ⟨156, true, (152393/1000000)⟩, ⟨168, true, (137857/1000000)⟩, ⟨479, true, (135843/1000000)⟩, ⟨47, true, (124363/1000000)⟩, ⟨246, true, (16849/100000)⟩, ⟨278, true, (136373/1000000)⟩, ⟨36, true, (18291/125000)⟩, ⟨369, true, (29569/250000)⟩, ⟨38, true, (23733/200000)⟩, ⟨189, true, (58781/500000)⟩, ⟨139, true, (6413/50000)⟩, ⟨59, true, (142451/1000000)⟩, ⟨589, true, (17651/50000)⟩, ⟨346, true, (13787/40000)⟩, ⟨259, true, (21987/62500)⟩, ⟨123, true, (355793/1000000)⟩, ⟨234, true, (88603/250000)⟩, ⟨58, true, (35507/50000)⟩, ⟨27, true, (147081/1000000)⟩, ⟨467, true, (20009/200000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨158, false, (204706053239/250000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨89, false, (875009/1000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 19, 20, 23, 24, 25, 26, 27, 30, 33, 34, 37, 38, 39, 40, 45, 46, 49, 51, 52, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [50, 64, 22, 84, 92, 90, 7], ⟨67, true, (101497/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [51, 65, 23, 85, 32, 67, 30], ⟨579, true, (167129/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [50, 20, 8, 83, 33, 65, 31], ⟨569, true, (82971/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [50, 4, 82, 9, 96, 17, 91], ⟨16, true, (31869/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [50, 72, 77, 80, 36, 89, 87], ⟨127, true, (77627/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [48, 67, 75, 78, 32, 68, 31], ⟨179, true, (104871/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [47, 67, 25, 70, 39, 92, 18], ⟨237, true, (168603/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [48, 68, 26, 71, 37, 10, 31], ⟨367, true, (151849/1000000)⟩⟩]
def state56 : List Endpoint := [⟨367, true, (151849/1000000)⟩, ⟨237, true, (168603/1000000)⟩, ⟨179, true, (104871/1000000)⟩, ⟨127, true, (77627/200000)⟩, ⟨16, true, (31869/250000)⟩, ⟨569, true, (82971/500000)⟩, ⟨579, true, (167129/1000000)⟩, ⟨67, true, (101497/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [47, 69, 6, 70, 99, 33, 24], ⟨37, true, (206767/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [48, 70, 7, 71, 64, 37], ⟨57, false, (309573/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [49, 71, 8, 72, 44, 23], ⟨78, true, (76561/500000)⟩⟩, ⟨.polynomial 54, [10, 19], ⟨58, true, (355087/500000)⟩⟩, ⟨.polynomial 55, [3, 32, 88], ⟨34, true, (42413/100000)⟩⟩, ⟨.polynomial 56, [36, 9, 84], ⟨13, true, (91701/250000)⟩⟩, ⟨.polynomial 57, [34, 3, 78], ⟨48, true, (74097/200000)⟩⟩, ⟨.polynomial 58, [105, 102, 24], ⟨49, true, (384709/1000000)⟩⟩]
def state57 : List Endpoint := [⟨49, true, (384709/1000000)⟩, ⟨48, true, (74097/200000)⟩, ⟨13, true, (91701/250000)⟩, ⟨34, true, (42413/100000)⟩, ⟨58, true, (355087/500000)⟩, ⟨78, true, (76561/500000)⟩, ⟨57, false, (309573/500000)⟩, ⟨37, true, (206767/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 59, [12, 23, 34], ⟨18, true, (417807/1000000)⟩⟩, ⟨.polynomial 60, [16, 104, 19], ⟨79, true, (176411/500000)⟩⟩, ⟨.polynomial 61, [25, 105, 19], ⟨89, true, (422813/1000000)⟩⟩, ⟨.polynomial 62, [12, 103, 95], ⟨234, true, (354603/1000000)⟩⟩, ⟨.polynomial 63, [25, 101, 91], ⟨123, true, (89001/250000)⟩⟩, ⟨.polynomial 64, [42, 100, 30], ⟨249, true, (460199/1000000)⟩⟩, ⟨.polynomial 65, [104, 101, 19], ⟨259, true, (175971/500000)⟩⟩, ⟨.polynomial 66, [27, 102, 25], ⟨279, true, (196483/500000)⟩⟩]
def state58 : List Endpoint := [⟨279, true, (196483/500000)⟩, ⟨259, true, (175971/500000)⟩, ⟨249, true, (460199/1000000)⟩, ⟨123, true, (89001/250000)⟩, ⟨234, true, (354603/1000000)⟩, ⟨89, true, (422813/1000000)⟩, ⟨79, true, (176411/500000)⟩, ⟨18, true, (417807/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 67, [30, 103, 25], ⟨289, true, (22961/50000)⟩⟩, ⟨.polynomial 68, [101, 17, 61], ⟨346, true, (172447/500000)⟩⟩, ⟨.polynomial 70, [88, 24, 87], ⟨589, true, (353129/1000000)⟩⟩, ⟨.polynomial 2, [122, 15, 121, 52, 87], ⟨28, true, (114231/1000000)⟩⟩, ⟨.polynomial 4, [118, 16, 13, 117, 86], ⟨68, true, (152479/1000000)⟩⟩, ⟨.polynomial 71, [17, 117, 57, 12, 83], ⟨15, true, (143499/1000000)⟩⟩, ⟨.polynomial 6, [10, 104, 9, 108, 75], ⟨235, true, (330217/1000000)⟩⟩, ⟨.polynomial 73, [109, 102, 5, 105, 76], ⟨356, true, (240079/1000000)⟩⟩]
def state59 : List Endpoint := [⟨356, true, (240079/1000000)⟩, ⟨235, true, (330217/1000000)⟩, ⟨15, true, (143499/1000000)⟩, ⟨68, true, (152479/1000000)⟩, ⟨28, true, (114231/1000000)⟩, ⟨589, true, (353129/1000000)⟩, ⟨346, true, (172447/500000)⟩, ⟨289, true, (22961/50000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨356, true, (240079/1000000)⟩, ⟨235, true, (330217/1000000)⟩, ⟨15, true, (143499/1000000)⟩, ⟨68, true, (152479/1000000)⟩, ⟨28, true, (114231/1000000)⟩, ⟨589, true, (353129/1000000)⟩, ⟨346, true, (172447/500000)⟩, ⟨289, true, (22961/50000)⟩, ⟨279, true, (196483/500000)⟩, ⟨259, true, (175971/500000)⟩, ⟨249, true, (460199/1000000)⟩, ⟨123, true, (89001/250000)⟩, ⟨234, true, (354603/1000000)⟩, ⟨89, true, (422813/1000000)⟩, ⟨79, true, (176411/500000)⟩, ⟨18, true, (417807/1000000)⟩, ⟨49, true, (384709/1000000)⟩, ⟨13, true, (91701/250000)⟩, ⟨34, true, (42413/100000)⟩, ⟨58, true, (355087/500000)⟩, ⟨57, false, (309573/500000)⟩, ⟨237, true, (168603/1000000)⟩, ⟨179, true, (104871/1000000)⟩, ⟨127, true, (77627/200000)⟩, ⟨16, true, (31869/250000)⟩, ⟨579, true, (167129/1000000)⟩, ⟨67, true, (101497/1000000)⟩, ⟨57, true, (364807/1000000)⟩, ⟨689, true, (177339/1000000)⟩, ⟨236, true, (42501/250000)⟩, ⟨169, true, (96777/1000000)⟩, ⟨158, true, (202681/500000)⟩, ⟨45, true, (15781/40000)⟩, ⟨156, true, (152393/1000000)⟩, ⟨27, true, (147081/1000000)⟩, ⟨467, true, (20009/200000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨158, false, (204706053239/250000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨89, false, (875009/1000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 25, 26, 27, 28, 30, 31, 32, 33, 37, 42, 43, 47, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 74, [2, 5, 19, 62, 39], ⟨59, true, (28509/200000)⟩⟩, ⟨.polynomial 11, [18, 63, 88, 74, 56], ⟨139, true, (32073/250000)⟩⟩, ⟨.polynomial 12, [17, 64, 89, 33, 57], ⟨189, true, (14699/125000)⟩⟩, ⟨.polynomial 15, [7, 74, 22, 88, 51], ⟨38, true, (7417/62500)⟩⟩, ⟨.polynomial 16, [23, 64, 17, 65, 42], ⟨78, true, (7659/50000)⟩⟩, ⟨.polynomial 17, [90, 10, 12, 76, 53], ⟨389, true, (195083/1000000)⟩⟩, ⟨.polynomial 75, [76, 22, 36, 24, 4, 95, 62], ⟨369, true, (118337/1000000)⟩⟩, ⟨.polynomial 76, [19, 31, 83, 98, 18, 96, 57], ⟨36, true, (18299/125000)⟩⟩]
def state60 : List Endpoint := [⟨36, true, (18299/125000)⟩, ⟨369, true, (118337/1000000)⟩, ⟨389, true, (195083/1000000)⟩, ⟨78, true, (7659/50000)⟩, ⟨38, true, (7417/62500)⟩, ⟨189, true, (14699/125000)⟩, ⟨139, true, (32073/250000)⟩, ⟨59, true, (28509/200000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 22, [85, 31, 76, 29, 81, 91, 52], ⟨257, true, (205901/1000000)⟩⟩, ⟨.polynomial 77, [85, 87, 79, 19, 15, 88, 60], ⟨146, true, (10461/62500)⟩⟩, ⟨.polynomial 87, [70, 22, 17, 85, 18, 84, 53], ⟨278, true, (68249/500000)⟩⟩, ⟨.polynomial 26, [43, 81, 99, 87, 100, 84, 69], ⟨456, true, (104263/500000)⟩⟩, ⟨.polynomial 78, [100, 49, 38, 85, 39, 82, 70], ⟨567, true, (41283/250000)⟩⟩, ⟨.polynomial 86, [107, 1, 14, 102, 106, 19, 72], ⟨246, true, (8429/50000)⟩⟩, ⟨.polynomial 30, [107, 77, 33, 97, 18, 81, 62], ⟨47, true, (7773/62500)⟩⟩, ⟨.polynomial 80, [98, 20, 23, 81, 25, 76, 63], ⟨479, true, (27193/200000)⟩⟩]
def state61 : List Endpoint := [⟨479, true, (27193/200000)⟩, ⟨47, true, (7773/62500)⟩, ⟨246, true, (8429/50000)⟩, ⟨567, true, (41283/250000)⟩, ⟨456, true, (104263/500000)⟩, ⟨278, true, (68249/500000)⟩, ⟨146, true, (10461/62500)⟩, ⟨257, true, (205901/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 32, [87, 40, 35, 86, 12, 49, 75], ⟨168, true, (137899/1000000)⟩⟩, ⟨.polynomial 81, [36, 47, 22, 41, 16, 0, 70], ⟨156, true, (19057/125000)⟩⟩, ⟨.polynomial 82, [91, 78, 80, 87, 16, 79, 59], ⟨178, true, (94069/1000000)⟩⟩, ⟨.polynomial 35, [109, 79, 90, 33, 15, 44, 73], ⟨379, true, (191641/1000000)⟩⟩, ⟨.polynomial 37, [12, 106, 13], ⟨39, true, (357729/1000000)⟩⟩, ⟨.polynomial 38, [110, 109, 9], ⟨45, true, (197263/500000)⟩⟩, ⟨.polynomial 39, [7, 17, 85], ⟨48, true, (92637/250000)⟩⟩, ⟨.polynomial 40, [47, 26, 6], ⟨18, true, (208927/500000)⟩⟩]
def state62 : List Endpoint := [⟨18, true, (208927/500000)⟩, ⟨48, true, (92637/250000)⟩, ⟨45, true, (197263/500000)⟩, ⟨39, true, (357729/1000000)⟩, ⟨379, true, (191641/1000000)⟩, ⟨178, true, (94069/1000000)⟩, ⟨156, true, (19057/125000)⟩, ⟨168, true, (137899/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 41, [27, 110, 52], ⟨89, true, (211409/500000)⟩⟩, ⟨.polynomial 43, [54, 103, 18], ⟨239, true, (381341/1000000)⟩⟩, ⟨.polynomial 45, [109, 15, 89], ⟨248, true, (161249/500000)⟩⟩, ⟨.polynomial 47, [18, 16, 88], ⟨258, true, (435399/1000000)⟩⟩, ⟨.polynomial 48, [103, 8, 12], ⟨349, true, (210303/500000)⟩⟩, ⟨.polynomial 85, [65, 90, 10], ⟨158, true, (202683/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [89, 30, 118, 22, 117, 28, 92], ⟨169, true, (96781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [89, 101, 55, 23, 47, 2, 95], ⟨469, true, (9941/50000)⟩⟩]
def state63 : List Endpoint := [⟨469, true, (9941/50000)⟩, ⟨169, true, (96781/1000000)⟩, ⟨158, true, (202683/500000)⟩, ⟨349, true, (210303/500000)⟩, ⟨258, true, (435399/1000000)⟩, ⟨248, true, (161249/500000)⟩, ⟨239, true, (381341/1000000)⟩, ⟨89, true, (211409/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [90, 102, 56, 24, 27, 101, 13], ⟨678, true, (101837/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [90, 21, 121, 122, 10, 52], ⟨68, true, (19061/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [91, 22, 122, 123, 38, 7, 6], ⟨268, true, (188933/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [91, 25, 59, 124, 129, 47, 46], ⟨236, true, (85037/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [92, 26, 60, 125, 70, 119, 59], ⟨267, true, (4427/31250)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [57, 24, 63, 125, 33, 108, 106], ⟨368, true, (65169/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [90, 108, 118, 2, 46, 18, 60], ⟨679, true, (79211/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [91, 109, 119, 3, 46, 33, 36], ⟨689, true, (35493/200000)⟩⟩]
def state64 : List Endpoint := [⟨689, true, (35493/200000)⟩, ⟨679, true, (79211/500000)⟩, ⟨368, true, (65169/500000)⟩, ⟨267, true, (4427/31250)⟩, ⟨236, true, (85037/500000)⟩, ⟨268, true, (188933/1000000)⟩, ⟨68, true, (19061/125000)⟩, ⟨678, true, (101837/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨689, true, (35493/200000)⟩, ⟨679, true, (79211/500000)⟩, ⟨368, true, (65169/500000)⟩, ⟨267, true, (4427/31250)⟩, ⟨236, true, (85037/500000)⟩, ⟨268, true, (188933/1000000)⟩, ⟨68, true, (19061/125000)⟩, ⟨678, true, (101837/1000000)⟩, ⟨469, true, (9941/50000)⟩, ⟨169, true, (96781/1000000)⟩, ⟨158, true, (202683/500000)⟩, ⟨239, true, (381341/1000000)⟩, ⟨89, true, (211409/500000)⟩, ⟨18, true, (208927/500000)⟩, ⟨45, true, (197263/500000)⟩, ⟨39, true, (357729/1000000)⟩, ⟨156, true, (19057/125000)⟩, ⟨168, true, (137899/1000000)⟩, ⟨479, true, (27193/200000)⟩, ⟨47, true, (7773/62500)⟩, ⟨246, true, (8429/50000)⟩, ⟨456, true, (104263/500000)⟩, ⟨278, true, (68249/500000)⟩, ⟨36, true, (18299/125000)⟩, ⟨369, true, (118337/1000000)⟩, ⟨38, true, (7417/62500)⟩, ⟨189, true, (14699/125000)⟩, ⟨139, true, (32073/250000)⟩, ⟨59, true, (28509/200000)⟩, ⟨589, true, (353129/1000000)⟩, ⟨346, true, (172447/500000)⟩, ⟨259, true, (175971/500000)⟩, ⟨123, true, (89001/250000)⟩, ⟨234, true, (354603/1000000)⟩, ⟨58, true, (355087/500000)⟩, ⟨27, true, (147081/1000000)⟩, ⟨467, true, (20009/200000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨358, false, (23431590651/50000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨345, false, (468731508693/1000000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348241405963/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (135440638649/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 18, 19, 22, 23, 24, 25, 26, 28, 29, 32, 33, 36, 37, 38, 39, 45, 46, 49, 51, 52, 59, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [49, 62, 22, 82, 92, 14, 34], ⟨57, true, (182417/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [50, 63, 23, 83, 91, 89, 7], ⟨67, true, (101499/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [51, 64, 24, 84, 33, 66, 31], ⟨579, true, (83583/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [50, 20, 8, 82, 34, 64, 32], ⟨569, true, (20749/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [50, 4, 81, 9, 95, 17, 90], ⟨16, true, (127487/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [50, 71, 76, 79, 37, 88, 86], ⟨127, true, (388177/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [48, 66, 74, 77, 33, 67, 32], ⟨179, true, (104883/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [47, 66, 25, 69, 40, 91, 18], ⟨237, true, (168667/1000000)⟩⟩]
def state65 : List Endpoint := [⟨237, true, (168667/1000000)⟩, ⟨179, true, (104883/1000000)⟩, ⟨127, true, (388177/1000000)⟩, ⟨16, true, (127487/1000000)⟩, ⟨569, true, (20749/125000)⟩, ⟨579, true, (83583/500000)⟩, ⟨67, true, (101499/1000000)⟩, ⟨57, true, (182417/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [48, 67, 26, 70, 38, 10, 32], ⟨367, true, (151923/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [48, 68, 6, 69, 98, 34, 24], ⟨37, true, (206789/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,5, false⟩, [49, 69, 7, 70, 63, 38], ⟨57, false, (309567/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,8, false⟩, [50, 70, 8, 71, 45, 23], ⟨78, true, (153181/1000000)⟩⟩, ⟨.polynomial 54, [10, 19], ⟨58, true, (355093/500000)⟩⟩, ⟨.polynomial 55, [3, 32, 87], ⟨34, true, (424157/1000000)⟩⟩, ⟨.polynomial 56, [37, 9, 83], ⟨13, true, (366879/1000000)⟩⟩, ⟨.polynomial 57, [34, 3, 77], ⟨48, true, (370549/1000000)⟩⟩]
def state66 : List Endpoint := [⟨48, true, (370549/1000000)⟩, ⟨13, true, (366879/1000000)⟩, ⟨34, true, (424157/1000000)⟩, ⟨58, true, (355093/500000)⟩, ⟨78, true, (153181/1000000)⟩, ⟨57, false, (309567/500000)⟩, ⟨37, true, (206789/1000000)⟩, ⟨367, true, (151923/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 58, [104, 101, 24], ⟨49, true, (19241/50000)⟩⟩, ⟨.polynomial 59, [12, 23, 34], ⟨18, true, (208937/500000)⟩⟩, ⟨.polynomial 60, [16, 103, 19], ⟨79, true, (352921/1000000)⟩⟩, ⟨.polynomial 61, [25, 104, 19], ⟨89, true, (422953/1000000)⟩⟩, ⟨.polynomial 62, [12, 102, 94], ⟨234, true, (354667/1000000)⟩⟩, ⟨.polynomial 63, [25, 100, 90], ⟨123, true, (178037/500000)⟩⟩, ⟨.polynomial 64, [42, 99, 30], ⟨249, true, (1151/2500)⟩⟩, ⟨.polynomial 65, [103, 100, 19], ⟨259, true, (43999/125000)⟩⟩]
def state67 : List Endpoint := [⟨259, true, (43999/125000)⟩, ⟨249, true, (1151/2500)⟩, ⟨123, true, (178037/500000)⟩, ⟨234, true, (354667/1000000)⟩, ⟨89, true, (422953/1000000)⟩, ⟨79, true, (352921/1000000)⟩, ⟨18, true, (208937/500000)⟩, ⟨49, true, (19241/50000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨259, true, (43999/125000)⟩, ⟨249, true, (1151/2500)⟩, ⟨123, true, (178037/500000)⟩, ⟨234, true, (354667/1000000)⟩, ⟨89, true, (422953/1000000)⟩, ⟨79, true, (352921/1000000)⟩, ⟨18, true, (208937/500000)⟩, ⟨49, true, (19241/50000)⟩, ⟨48, true, (370549/1000000)⟩, ⟨13, true, (366879/1000000)⟩, ⟨34, true, (424157/1000000)⟩, ⟨58, true, (355093/500000)⟩, ⟨57, false, (309567/500000)⟩, ⟨367, true, (151923/1000000)⟩, ⟨237, true, (168667/1000000)⟩, ⟨179, true, (104883/1000000)⟩, ⟨127, true, (388177/1000000)⟩, ⟨16, true, (127487/1000000)⟩, ⟨579, true, (83583/500000)⟩, ⟨67, true, (101499/1000000)⟩, ⟨57, true, (182417/500000)⟩, ⟨689, true, (35493/200000)⟩, ⟨679, true, (79211/500000)⟩, ⟨267, true, (4427/31250)⟩, ⟨236, true, (85037/500000)⟩, ⟨268, true, (188933/1000000)⟩, ⟨169, true, (96781/1000000)⟩, ⟨158, true, (202683/500000)⟩, ⟨156, true, (19057/125000)⟩, ⟨456, true, (104263/500000)⟩, ⟨38, true, (7417/62500)⟩, ⟨27, true, (147081/1000000)⟩, ⟨467, true, (20009/200000)⟩, ⟨157, true, (218297/1000000)⟩, ⟨137, true, (211343/1000000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨359, false, (372003/500000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨134, false, (435642764093/500000000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨58, false, (875009/1000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨35, false, (868003/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32178213357/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 33, 34, 40, 45, 49, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 66, [23, 71, 22], ⟨279, true, (196543/500000)⟩⟩, ⟨.polynomial 67, [26, 72, 22], ⟨289, true, (229699/500000)⟩⟩, ⟨.polynomial 68, [70, 15, 34], ⟨346, true, (43121/125000)⟩⟩, ⟨.polynomial 70, [57, 21, 56], ⟨589, true, (176583/500000)⟩⟩, ⟨.polynomial 2, [89, 15, 88, 34, 56], ⟨28, true, (22847/200000)⟩⟩, ⟨.polynomial 4, [85, 16, 13, 84, 55], ⟨68, true, (152489/1000000)⟩⟩, ⟨.polynomial 6, [9, 72, 8, 76, 45], ⟨235, true, (330279/1000000)⟩⟩, ⟨.polynomial 73, [77, 70, 4, 73, 46], ⟨356, true, (60031/250000)⟩⟩]
def state68 : List Endpoint := [⟨356, true, (60031/250000)⟩, ⟨235, true, (330279/1000000)⟩, ⟨68, true, (152489/1000000)⟩, ⟨28, true, (22847/200000)⟩, ⟨589, true, (176583/500000)⟩, ⟨346, true, (43121/125000)⟩, ⟨289, true, (229699/500000)⟩, ⟨279, true, (196543/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 11, [17, 63, 86, 74, 56], ⟨139, true, (128303/1000000)⟩⟩, ⟨.polynomial 12, [15, 64, 87, 36, 57], ⟨189, true, (58801/500000)⟩⟩, ⟨.polynomial 15, [5, 74, 21, 86, 52], ⟨38, true, (59337/500000)⟩⟩, ⟨.polynomial 16, [22, 64, 15, 65, 46], ⟨78, true, (153201/1000000)⟩⟩, ⟨.polynomial 17, [88, 8, 10, 76, 54], ⟨389, true, (195147/1000000)⟩⟩, ⟨.polynomial 75, [76, 20, 39, 23, 4, 93, 62], ⟨369, true, (59179/500000)⟩⟩, ⟨.polynomial 76, [17, 31, 83, 96, 16, 94, 58], ⟨36, true, (146413/1000000)⟩⟩, ⟨.polynomial 22, [85, 31, 76, 29, 81, 90, 54], ⟨257, true, (51481/250000)⟩⟩]
def state69 : List Endpoint := [⟨257, true, (51481/250000)⟩, ⟨36, true, (146413/1000000)⟩, ⟨369, true, (59179/500000)⟩, ⟨389, true, (195147/1000000)⟩, ⟨78, true, (153201/1000000)⟩, ⟨38, true, (59337/500000)⟩, ⟨189, true, (58801/500000)⟩, ⟨139, true, (128303/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 77, [85, 87, 79, 17, 13, 88, 61], ⟨146, true, (16741/100000)⟩⟩, ⟨.polynomial 87, [70, 20, 15, 85, 16, 84, 55], ⟨278, true, (136539/1000000)⟩⟩, ⟨.polynomial 78, [97, 52, 37, 84, 38, 81, 69], ⟨567, true, (165137/1000000)⟩⟩, ⟨.polynomial 86, [104, 48, 12, 99, 103, 16, 71], ⟨246, true, (168611/1000000)⟩⟩, ⟨.polynomial 30, [104, 76, 31, 95, 15, 80, 62], ⟨47, true, (12437/100000)⟩⟩, ⟨.polynomial 80, [96, 17, 20, 80, 22, 75, 63], ⟨479, true, (27201/200000)⟩⟩, ⟨.polynomial 32, [86, 39, 33, 85, 11, 50, 74], ⟨168, true, (17239/125000)⟩⟩, ⟨.polynomial 82, [89, 76, 78, 85, 14, 77, 60], ⟨178, true, (9407/100000)⟩⟩]
def state70 : List Endpoint := [⟨178, true, (9407/100000)⟩, ⟨168, true, (17239/125000)⟩, ⟨479, true, (27201/200000)⟩, ⟨47, true, (12437/100000)⟩, ⟨246, true, (168611/1000000)⟩, ⟨567, true, (165137/1000000)⟩, ⟨278, true, (136539/1000000)⟩, ⟨146, true, (16741/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 35, [105, 77, 88, 29, 13, 42, 71], ⟨379, true, (95839/500000)⟩⟩, ⟨.polynomial 37, [10, 102, 11], ⟨39, true, (357771/1000000)⟩⟩, ⟨.polynomial 39, [5, 14, 82], ⟨48, true, (370571/1000000)⟩⟩, ⟨.polynomial 40, [44, 21, 4], ⟨18, true, (13059/31250)⟩⟩, ⟨.polynomial 43, [52, 99, 14], ⟨239, true, (47679/125000)⟩⟩, ⟨.polynomial 45, [104, 11, 85], ⟨248, true, (322539/1000000)⟩⟩, ⟨.polynomial 47, [14, 12, 84], ⟨258, true, (435463/1000000)⟩⟩, ⟨.polynomial 48, [99, 6, 9], ⟨349, true, (420683/1000000)⟩⟩]
def state71 : List Endpoint := [⟨349, true, (420683/1000000)⟩, ⟨258, true, (435463/1000000)⟩, ⟨248, true, (322539/1000000)⟩, ⟨239, true, (47679/125000)⟩, ⟨18, true, (13059/31250)⟩, ⟨48, true, (370571/1000000)⟩, ⟨39, true, (357771/1000000)⟩, ⟨379, true, (95839/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 85, [65, 86, 8], ⟨158, true, (405367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 25, 112, 18, 111, 24, 88], ⟨169, true, (48391/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [85, 97, 51, 19, 41, 2, 91], ⟨469, true, (24857/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [86, 98, 52, 20, 23, 97, 11], ⟨678, true, (1273/12500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [86, 65, 115, 116, 9, 47], ⟨68, true, (38123/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [87, 66, 116, 117, 32, 7, 6], ⟨268, true, (188951/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [87, 21, 55, 118, 123, 41, 40], ⟨236, true, (85049/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [88, 22, 56, 119, 70, 114, 55], ⟨267, true, (17709/125000)⟩⟩]
def state72 : List Endpoint := [⟨267, true, (17709/125000)⟩, ⟨236, true, (85049/500000)⟩, ⟨268, true, (188951/1000000)⟩, ⟨68, true, (38123/250000)⟩, ⟨678, true, (1273/12500)⟩, ⟨469, true, (24857/125000)⟩, ⟨169, true, (48391/500000)⟩, ⟨158, true, (405367/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨267, true, (17709/125000)⟩, ⟨236, true, (85049/500000)⟩, ⟨268, true, (188951/1000000)⟩, ⟨68, true, (38123/250000)⟩, ⟨678, true, (1273/12500)⟩, ⟨469, true, (24857/125000)⟩, ⟨169, true, (48391/500000)⟩, ⟨158, true, (405367/1000000)⟩, ⟨239, true, (47679/125000)⟩, ⟨18, true, (13059/31250)⟩, ⟨39, true, (357771/1000000)⟩, ⟨379, true, (95839/500000)⟩, ⟨178, true, (9407/100000)⟩, ⟨168, true, (17239/125000)⟩, ⟨479, true, (27201/200000)⟩, ⟨47, true, (12437/100000)⟩, ⟨246, true, (168611/1000000)⟩, ⟨567, true, (165137/1000000)⟩, ⟨278, true, (136539/1000000)⟩, ⟨36, true, (146413/1000000)⟩, ⟨369, true, (59179/500000)⟩, ⟨389, true, (195147/1000000)⟩, ⟨38, true, (59337/500000)⟩, ⟨189, true, (58801/500000)⟩, ⟨589, true, (176583/500000)⟩, ⟨346, true, (43121/125000)⟩, ⟨289, true, (229699/500000)⟩, ⟨279, true, (196543/500000)⟩, ⟨259, true, (43999/125000)⟩, ⟨234, true, (354667/1000000)⟩, ⟨57, false, (309567/500000)⟩, ⟨179, true, (104883/1000000)⟩, ⟨67, true, (101499/1000000)⟩, ⟨456, true, (104263/500000)⟩, ⟨467, true, (20009/200000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨289, false, (876003/1000000)⟩, ⟨128, false, (820625279767/1000000000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (265684197209/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 29, 30, 36, 37, 38, 39, 40, 43, 52, 55, 59, 69, 72, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 96, 98, 99, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [30, 17, 32, 71, 22, 57, 55], ⟨368, true, (6517/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [45, 57, 66, 2, 28, 12, 32], ⟨679, true, (158453/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [46, 58, 67, 3, 28, 23, 25], ⟨689, true, (88753/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [44, 55, 21, 70, 77, 75, 6], ⟨67, true, (203/2000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [45, 56, 22, 71, 32, 57, 28], ⟨579, true, (167179/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [44, 18, 7, 70, 33, 56, 29], ⟨569, true, (166009/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [44, 3, 69, 8, 81, 15, 76], ⟨16, true, (127491/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [43, 56, 21, 59, 36, 75, 15], ⟨237, true, (10543/62500)⟩⟩]
def state73 : List Endpoint := [⟨237, true, (10543/62500)⟩, ⟨16, true, (127491/1000000)⟩, ⟨569, true, (166009/1000000)⟩, ⟨579, true, (167179/1000000)⟩, ⟨67, true, (203/2000)⟩, ⟨689, true, (88753/500000)⟩, ⟨679, true, (158453/1000000)⟩, ⟨368, true, (6517/50000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [44, 57, 22, 60, 33, 7, 28], ⟨367, true, (37987/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [44, 58, 4, 59, 82, 31, 19], ⟨37, true, (51699/250000)⟩⟩, ⟨.polynomial 54, [6, 14], ⟨58, true, (71019/100000)⟩⟩, ⟨.polynomial 55, [1, 26, 72], ⟨34, true, (212083/500000)⟩⟩, ⟨.polynomial 56, [31, 5, 68], ⟨13, true, (45863/125000)⟩⟩, ⟨.polynomial 58, [85, 82, 18], ⟨49, true, (48107/125000)⟩⟩, ⟨.polynomial 59, [7, 17, 27], ⟨18, true, (83579/200000)⟩⟩, ⟨.polynomial 61, [18, 84, 12], ⟨89, true, (211499/500000)⟩⟩]
def state74 : List Endpoint := [⟨89, true, (211499/500000)⟩, ⟨18, true, (83579/200000)⟩, ⟨49, true, (48107/125000)⟩, ⟨13, true, (45863/125000)⟩, ⟨34, true, (212083/500000)⟩, ⟨58, true, (71019/100000)⟩, ⟨37, true, (51699/250000)⟩, ⟨367, true, (37987/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 62, [8, 83, 77], ⟨234, true, (5542/15625)⟩⟩, ⟨.polynomial 63, [18, 82, 73], ⟨123, true, (178049/500000)⟩⟩, ⟨.polynomial 64, [34, 81, 23], ⟨249, true, (460467/1000000)⟩⟩, ⟨.polynomial 65, [85, 82, 13], ⟨259, true, (352009/1000000)⟩⟩, ⟨.polynomial 66, [20, 83, 18], ⟨279, true, (629/1600)⟩⟩, ⟨.polynomial 67, [23, 84, 18], ⟨289, true, (459457/1000000)⟩⟩, ⟨.polynomial 68, [83, 13, 56], ⟨346, true, (344993/1000000)⟩⟩, ⟨.polynomial 70, [73, 18, 72], ⟨589, true, (353179/1000000)⟩⟩]
def state75 : List Endpoint := [⟨589, true, (353179/1000000)⟩, ⟨346, true, (344993/1000000)⟩, ⟨289, true, (459457/1000000)⟩, ⟨279, true, (629/1600)⟩, ⟨259, true, (352009/1000000)⟩, ⟨249, true, (460467/1000000)⟩, ⟨123, true, (178049/500000)⟩, ⟨234, true, (5542/15625)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨589, true, (353179/1000000)⟩, ⟨346, true, (344993/1000000)⟩, ⟨289, true, (459457/1000000)⟩, ⟨279, true, (629/1600)⟩, ⟨259, true, (352009/1000000)⟩, ⟨249, true, (460467/1000000)⟩, ⟨123, true, (178049/500000)⟩, ⟨234, true, (5542/15625)⟩, ⟨89, true, (211499/500000)⟩, ⟨18, true, (83579/200000)⟩, ⟨49, true, (48107/125000)⟩, ⟨13, true, (45863/125000)⟩, ⟨34, true, (212083/500000)⟩, ⟨58, true, (71019/100000)⟩, ⟨16, true, (127491/1000000)⟩, ⟨67, true, (203/2000)⟩, ⟨236, true, (85049/500000)⟩, ⟨169, true, (48391/500000)⟩, ⟨158, true, (405367/1000000)⟩, ⟨178, true, (9407/100000)⟩, ⟨47, true, (12437/100000)⟩, ⟨456, true, (104263/500000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨349, false, (51388619901/62500000000)⟩, ⟨258, false, (825101540169/1000000000000)⟩, ⟨248, false, (162720185259/250000000000)⟩, ⟨124, false, (437070138509/500000000000)⟩, ⟨239, false, (372003/500000)⟩, ⟨123, false, (325505973027/500000000000)⟩, ⟨15, false, (325508937027/500000000000)⟩, ⟨14, false, (375009/500000)⟩, ⟨45, false, (164778734819/250000000000)⟩, ⟨13, false, (325508937027/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (531266872921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (266965235119/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 20, 25, 30, 31, 36, 39, 57, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 100] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 11, [11, 36, 54, 44, 30], ⟨139, true, (64153/500000)⟩⟩, ⟨.polynomial 12, [10, 37, 55, 19, 31], ⟨189, true, (23521/200000)⟩⟩, ⟨.polynomial 16, [15, 36, 10, 37, 24], ⟨78, true, (153207/1000000)⟩⟩, ⟨.polynomial 17, [55, 3, 5, 45, 28], ⟨389, true, (6099/31250)⟩⟩, ⟨.polynomial 75, [45, 14, 21, 16, 3, 60, 35], ⟨369, true, (29591/250000)⟩⟩, ⟨.polynomial 76, [12, 19, 52, 62, 11, 61, 32], ⟨36, true, (7321/50000)⟩⟩, ⟨.polynomial 77, [53, 54, 47, 11, 7, 55, 34], ⟨146, true, (83711/500000)⟩⟩, ⟨.polynomial 87, [41, 14, 9, 53, 10, 52, 31], ⟨278, true, (17069/125000)⟩⟩]
def state76 : List Endpoint := [⟨278, true, (17069/125000)⟩, ⟨146, true, (83711/500000)⟩, ⟨36, true, (7321/50000)⟩, ⟨369, true, (29591/250000)⟩, ⟨389, true, (6099/31250)⟩, ⟨78, true, (153207/1000000)⟩, ⟨189, true, (23521/200000)⟩, ⟨139, true, (64153/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 80, [59, 8, 11, 47, 13, 43, 33], ⟨479, true, (136019/1000000)⟩⟩, ⟨.polynomial 39, [29, 6, 46], ⟨48, true, (370577/1000000)⟩⟩, ⟨.polynomial 43, [26, 58, 5], ⟨239, true, (190731/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [44, 52, 25, 5, 8, 51, 30], ⟨678, true, (101841/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [44, 33, 67, 68, 2, 25], ⟨68, true, (76247/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [44, 6, 27, 69, 71, 20, 19], ⟨236, true, (85053/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [43, 55, 64, 0, 16, 10, 12], ⟨689, true, (2219/12500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [41, 52, 7, 66, 19, 53, 15], ⟨579, true, (167183/1000000)⟩⟩]
def state77 : List Endpoint := [⟨579, true, (167183/1000000)⟩, ⟨689, true, (2219/12500)⟩, ⟨236, true, (85053/500000)⟩, ⟨68, true, (76247/500000)⟩, ⟨678, true, (101841/1000000)⟩, ⟨239, true, (190731/500000)⟩, ⟨48, true, (370577/1000000)⟩, ⟨479, true, (136019/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨579, true, (167183/1000000)⟩, ⟨689, true, (2219/12500)⟩, ⟨68, true, (76247/500000)⟩, ⟨678, true, (101841/1000000)⟩, ⟨239, true, (190731/500000)⟩, ⟨479, true, (136019/1000000)⟩, ⟨234, true, (5542/15625)⟩, ⟨67, true, (203/2000)⟩, ⟨589, false, (687866432433/1000000000000)⟩, ⟨489, false, (168978955011/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 3, 4, 5, 7, 23, 31, 38, 39, 50, 51, 52, 53, 57, 58, 59, 62, 64, 67, 68, 69, 72] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [9, 10, 5, 13, 6, 20, 4], ⟨237, true, (33739/200000)⟩⟩, ⟨.polynomial 54, [8, 4], ⟨58, true, (710191/1000000)⟩⟩, ⟨.polynomial 61, [4, 23, 3], ⟨89, true, (211507/500000)⟩⟩, ⟨.polynomial 62, [2, 22, 20], ⟨234, true, (70939/200000)⟩⟩, ⟨.polynomial 70, [15, 4, 14], ⟨589, true, (353183/1000000)⟩⟩, ⟨.polynomial 16, [3, 15, 2, 16, 13], ⟨78, true, (15321/100000)⟩⟩]
def state78 : List Endpoint := [⟨78, true, (15321/100000)⟩, ⟨589, true, (353183/1000000)⟩, ⟨234, true, (70939/200000)⟩, ⟨89, true, (211507/500000)⟩, ⟨58, true, (710191/1000000)⟩, ⟨237, true, (33739/200000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-710191/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-70939/200000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor3 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-353183/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-15321/100000),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation19
def factor19 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (710191/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((710191/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (70939/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((70939/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (353183/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((353183/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (15321/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((15321/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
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
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((12521/100000),(434391/1000000)), ((124069/1000000),(457903/1000000)), ((13329/25000),(108351/125000)), ((132909/250000),(108351/125000)), ((106319/200000),(108351/125000)), ((551763/1000000),(87479/100000)), ((217057/1000000),(14281/31250)), ((19149/62500),(68561/125000)), ((625131/1000000),(174927/200000)), ((17399/62500),(636749/1000000)), ((811457/1000000),1), ((12521/100000),(54363/125000)), ((124069/1000000),(252733/500000)), ((72289/100000),1)]

def box0 : Box := [((124991/1000000),(217761/500000)), ((123997/1000000),(45937/100000)), ((53263/100000),(433623/500000)), ((531389/1000000),(868003/1000000)), ((265619/500000),(868003/1000000)), ((551123/1000000),(875009/1000000)), ((108477/500000),(458341/1000000)), ((9563/31250),(109857/200000)), ((312137/500000),(43749/50000)), ((276849/1000000),(127721/200000)), ((50689/62500),1), ((124991/1000000),(108811/250000)), ((123997/1000000),(506489/1000000)), ((721977/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(108811/250000)⟩, ⟨1,1,false,(45937/100000)⟩, ⟨1,2,true,(53263/100000)⟩, ⟨2,2,false,(433623/500000)⟩, ⟨2,10,true,(50689/62500)⟩, ⟨3,12,false,(506489/1000000)⟩, ⟨4,13,true,(721977/1000000)⟩, ⟨5,5,true,(551123/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124991/1000000),(108739/250000)), ((123997/1000000),(45937/100000)), ((53263/100000),(433623/500000)), ((531389/1000000),(868003/1000000)), ((265619/500000),(868003/1000000)), ((551123/1000000),(875009/1000000)), ((216997/1000000),(457661/1000000)), ((3827/12500),(548877/1000000)), ((312137/500000),(437417/500000)), ((278201/1000000),(637817/1000000)), ((50689/62500),1), ((124991/1000000),(108811/250000)), ((123997/1000000),(506489/1000000)), ((721977/1000000),1)]
def cutGroup1 : List Cut := [⟨5,6,false,(457661/1000000)⟩, ⟨5,7,false,(548877/1000000)⟩, ⟨6,8,false,(437417/500000)⟩, ⟨7,9,true,(278201/1000000)⟩, ⟨8,0,false,(108739/250000)⟩, ⟨8,7,true,(3827/12500)⟩, ⟨9,9,false,(637817/1000000)⟩, ⟨10,6,true,(216997/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62563/500000),(108739/250000)), ((124041/1000000),(45937/100000)), ((53263/100000),(433623/500000)), ((531389/1000000),(433623/500000)), ((265619/500000),(433623/500000)), ((551123/1000000),(437437/500000)), ((216997/1000000),(457661/1000000)), ((3827/12500),(548877/1000000)), ((312371/500000),(437417/500000)), ((278201/1000000),(637817/1000000)), ((50689/62500),1), ((62563/500000),(108811/250000)), ((124041/1000000),(506489/1000000)), ((721977/1000000),1)]
def cutGroup2 : List Cut := [⟨11,8,true,(312371/500000)⟩, ⟨12,4,false,(433623/500000)⟩, ⟨13,0,true,(62563/500000)⟩, ⟨14,11,true,(62563/500000)⟩, ⟨15,5,false,(437437/500000)⟩, ⟨16,12,true,(124041/1000000)⟩, ⟨17,1,true,(124041/1000000)⟩, ⟨18,3,false,(433623/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62563/500000),(108739/250000)), ((124041/1000000),(28641/62500)), ((533031/1000000),(433503/500000)), ((66443/125000),(433623/500000)), ((531389/1000000),(433623/500000)), ((551123/1000000),(437437/500000)), ((216997/1000000),(457661/1000000)), ((3827/12500),(548877/1000000)), ((312371/500000),(437417/500000)), ((278201/1000000),(637817/1000000)), ((202829/250000),1), ((62563/500000),(435037/1000000)), ((124041/1000000),(252869/500000)), ((721977/1000000),1)]
def cutGroup3 : List Cut := [⟨18,4,true,(531389/1000000)⟩, ⟨19,3,true,(66443/125000)⟩, ⟨0,11,false,(435037/1000000)⟩, ⟨1,1,false,(28641/62500)⟩, ⟨1,2,true,(533031/1000000)⟩, ⟨2,2,false,(433503/500000)⟩, ⟨2,10,true,(202829/250000)⟩, ⟨3,12,false,(252869/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62563/500000),(434609/1000000)), ((124041/1000000),(28641/62500)), ((533031/1000000),(433503/500000)), ((66443/125000),(433623/500000)), ((531389/1000000),(433623/500000)), ((275721/500000),(437437/500000)), ((216997/1000000),(457299/1000000)), ((306317/1000000),(548643/1000000)), ((312371/500000),(218671/250000)), ((4349/15625),(637817/1000000)), ((202829/250000),1), ((62563/500000),(435037/1000000)), ((124041/1000000),(252869/500000)), ((722561/1000000),1)]
def cutGroup4 : List Cut := [⟨4,13,true,(722561/1000000)⟩, ⟨5,5,true,(275721/500000)⟩, ⟨5,6,false,(457299/1000000)⟩, ⟨5,7,false,(548643/1000000)⟩, ⟨6,8,false,(218671/250000)⟩, ⟨7,9,true,(4349/15625)⟩, ⟨8,0,false,(434609/1000000)⟩, ⟨8,7,true,(306317/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62587/500000),(434609/1000000)), ((124041/1000000),(28641/62500)), ((533031/1000000),(433503/500000)), ((66443/125000),(433623/500000)), ((531389/1000000),(433503/500000)), ((275721/500000),(437413/500000)), ((217041/1000000),(457299/1000000)), ((306317/1000000),(548643/1000000)), ((124997/200000),(218671/250000)), ((4349/15625),(39813/62500)), ((202829/250000),1), ((62587/500000),(435037/1000000)), ((124057/1000000),(252869/500000)), ((722561/1000000),1)]
def cutGroup5 : List Cut := [⟨9,9,false,(39813/62500)⟩, ⟨10,6,true,(217041/1000000)⟩, ⟨11,8,true,(124997/200000)⟩, ⟨12,4,false,(433503/500000)⟩, ⟨13,0,true,(62587/500000)⟩, ⟨14,11,true,(62587/500000)⟩, ⟨15,5,false,(437413/500000)⟩, ⟨16,12,true,(124057/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62587/500000),(434609/1000000)), ((124057/1000000),(457903/1000000)), ((13329/25000),(108351/125000)), ((106319/200000),(433503/500000)), ((66443/125000),(433503/500000)), ((275721/500000),(437413/500000)), ((217041/1000000),(457299/1000000)), ((306317/1000000),(548643/1000000)), ((124997/200000),(218671/250000)), ((4349/15625),(39813/62500)), ((202829/250000),1), ((62587/500000),(54363/125000)), ((124057/1000000),(252869/500000)), ((722561/1000000),1)]
def cutGroup6 : List Cut := [⟨17,1,true,(124057/1000000)⟩, ⟨18,3,false,(433503/500000)⟩, ⟨18,4,true,(66443/125000)⟩, ⟨19,3,true,(106319/200000)⟩, ⟨0,11,false,(54363/125000)⟩, ⟨1,1,false,(457903/1000000)⟩, ⟨1,2,true,(13329/25000)⟩, ⟨2,2,false,(108351/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62587/500000),(434609/1000000)), ((124057/1000000),(457903/1000000)), ((13329/25000),(108351/125000)), ((106319/200000),(433503/500000)), ((66443/125000),(433503/500000)), ((551763/1000000),(437413/500000)), ((217041/1000000),(14281/31250)), ((306317/1000000),(68561/125000)), ((124997/200000),(174927/200000)), ((17399/62500),(39813/62500)), ((811457/1000000),1), ((62587/500000),(54363/125000)), ((124057/1000000),(252733/500000)), ((72289/100000),1)]
def cutGroup7 : List Cut := [⟨2,10,true,(811457/1000000)⟩, ⟨3,12,false,(252733/500000)⟩, ⟨4,13,true,(72289/100000)⟩, ⟨5,5,true,(551763/1000000)⟩, ⟨5,6,false,(14281/31250)⟩, ⟨5,7,false,(68561/125000)⟩, ⟨6,8,false,(174927/200000)⟩, ⟨7,9,true,(17399/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((12521/100000),(434391/1000000)), ((124057/1000000),(457903/1000000)), ((13329/25000),(108351/125000)), ((106319/200000),(433503/500000)), ((66443/125000),(108351/125000)), ((551763/1000000),(437413/500000)), ((217057/1000000),(14281/31250)), ((19149/62500),(68561/125000)), ((625131/1000000),(174927/200000)), ((17399/62500),(636749/1000000)), ((811457/1000000),1), ((12521/100000),(54363/125000)), ((124057/1000000),(252733/500000)), ((72289/100000),1)]
def cutGroup8 : List Cut := [⟨8,0,false,(434391/1000000)⟩, ⟨8,7,true,(19149/62500)⟩, ⟨9,9,false,(636749/1000000)⟩, ⟨10,6,true,(217057/1000000)⟩, ⟨11,8,true,(625131/1000000)⟩, ⟨12,4,false,(108351/125000)⟩, ⟨13,0,true,(12521/100000)⟩, ⟨14,11,true,(12521/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨15,5,false,(87479/100000)⟩, ⟨16,12,true,(124069/1000000)⟩, ⟨17,1,true,(124069/1000000)⟩, ⟨18,3,false,(108351/125000)⟩, ⟨18,4,true,(106319/200000)⟩, ⟨19,3,true,(132909/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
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
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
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
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  exact coordinate_bounds p hbox hs hstate78


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpmpmpmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpmpmpmpmm
