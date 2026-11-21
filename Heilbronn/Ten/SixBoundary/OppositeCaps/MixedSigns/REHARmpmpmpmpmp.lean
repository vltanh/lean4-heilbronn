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

/-! The scalar contradiction of the HA/RE route Rmpmpmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmpmpmp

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: tb12
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨189, false, (17081536293/25000000000)⟩, ⟨148, false, (18715026517/25000000000)⟩, ⟨145, false, (29201410063/62500000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨259, false, (748433/1000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨249, false, (876251/1000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨245, false, (132089161717/200000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨235, false, (748433/1000000)⟩, ⟨234, false, (326384895403/500000000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨18, false, (375741/500000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨49, false, (206366187819/250000000000)⟩, ⟨14, false, (375741/500000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨25, false, (2518349557/3906250000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (9975411033/50000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (10975667751/100000000000)⟩, ⟨145, true, (63073556781/500000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (346690546751/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (265259/500000)⟩, ⟨34, true, (42474466371/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (43633812181/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (17081536293/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((17081536293/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (18715026517/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((18715026517/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (29201410063/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((29201410063/62500000000))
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
    cap_seed hs (2,5,9) true (748433/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((748433/1000000))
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
    cap_seed hs (2,4,9) true (876251/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876251/1000000))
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
    cap_seed hs (2,4,5) true (132089161717/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((132089161717/200000000000))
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
    cap_seed hs (0,4,9) true (206366187819/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((206366187819/250000000000))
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
    cap_seed hs (0,2,5) true (2518349557/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((2518349557/3906250000))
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
    floor_seed hs (5,1,7) true (9975411033/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-9975411033/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (33298589937/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmpmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-33298589937/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,2,1,7,9⟩
def clause : Clause := [[(-1,[128, 789]), (1,[278, 189]), (-1,[289, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,2,6,8⟩
def clause : Clause := [[(-1,[29, 689]), (1,[69, 289]), (-1,[89, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 4 5 8
def clause : Clause := [[(-1,[45, 289]), (-1,[458, 29]), (1,[58, 249]), (-1,[48, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(-1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (1,[179, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 6 7 8 9
def clause : Clause := [[(-1,[678, 359]), (-1,[789, 356]), (-1,[689, 357]), (1,[679, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 7 2 5 8 9
def clause : Clause := [[(1,[258, 379]), (-1,[589, 237]), (-1,[289, 357]), (-1,[259, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 7 2 5 8 9
def clause : Clause := [[(1,[258, 479]), (-1,[589, 247]), (-1,[289, 457]), (-1,[259, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 8 4 5 1 9
def clause : Clause := [[(-1,[145, 789]), (-1,[159, 478]), (1,[149, 578]), (-1,[459, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := earSupportTerms (0,2,3,4,5) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [[(-1,[235, 459]), (1,[245, 359]), (-1,[259, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,2,5,8,9⟩
def clause : Clause := [[(-1,[256, 689]), (1,[268, 569]), (-1,[269, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨8,0,5,7,9⟩
def clause : Clause := [[(-1,[58, 789]), (-1,[78, 589]), (1,[89, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 7 2 6 8 9
def clause : Clause := [[(1,[268, 79]), (-1,[689, 27]), (-1,[289, 67]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 6 0 1 8 9
def clause : Clause := [[(-1,[18, 269]), (-1,[189, 26]), (1,[89, 126]), (-1,[19, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (-1,[678, 29]), (-1,[78, 269]), (1,[68, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 6 0 1 8 9
def clause : Clause := [[(-1,[18, 569]), (-1,[189, 56]), (1,[89, 156]), (-1,[19, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 9 0 4 5 8
def clause : Clause := [[(-1,[45, 689]), (-1,[458, 69]), (1,[58, 469]), (-1,[48, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,7,8,9⟩
def clause : Clause := [[(-1,[67, 689]), (1,[68, 679]), (-1,[69, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (1,[278, 179]), (-1,[279, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨8,2,6,7,9⟩
def clause : Clause := [[(-1,[268, 789]), (1,[278, 689]), (-1,[289, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 7 4 5 8 9
def clause : Clause := [[(-1,[458, 279]), (-1,[589, 247]), (1,[489, 257]), (-1,[459, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 5 7 0 2 3 8
def clause : Clause := [[(-1,[23, 578]), (-1,[238, 57]), (1,[38, 257]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (1,[246, 89]), (-1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.supportPent (9,5,4,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (-1,[67, 268]), (1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (-1,[67, 579]), (1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨8,3,6,7,9⟩
def clause : Clause := [[(-1,[368, 789]), (1,[378, 689]), (-1,[389, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 6 2 3 4 9
def clause : Clause := [[(-1,[234, 69]), (-1,[349, 26]), (1,[249, 36]), (-1,[239, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 2 6 0 1 7 9
def clause : Clause := [[(-1,[17, 269]), (-1,[179, 26]), (1,[79, 126]), (-1,[19, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 2 6 3 4 5 9
def clause : Clause := [[(-1,[345, 269]), (-1,[459, 236]), (1,[359, 246]), (-1,[349, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 2 7 3 4 5 9
def clause : Clause := [[(-1,[345, 279]), (-1,[459, 237]), (-1,[359, 247]), (1,[349, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 4 5 0 6 8 9
def clause : Clause := [[(-1,[68, 459]), (-1,[689, 45]), (1,[89, 456]), (-1,[69, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 5 6 0 1 7 9
def clause : Clause := [[(-1,[17, 569]), (-1,[179, 56]), (1,[79, 156]), (-1,[19, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 1 6 2 3 4 9
def clause : Clause := [[(-1,[234, 169]), (-1,[349, 126]), (-1,[249, 136]), (1,[239, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [[(-1,[26, 167]), (1,[16, 267]), (-1,[67, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (1,[278, 679]), (-1,[279, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 0 6 2 3 7 9
def clause : Clause := [[(-1,[237, 69]), (-1,[379, 26]), (1,[279, 36]), (-1,[239, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 2 3 0 6 7 9
def clause : Clause := [[(-1,[67, 239]), (-1,[679, 23]), (1,[79, 236]), (-1,[69, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 2 6 3 5 7 9
def clause : Clause := [[(-1,[357, 269]), (-1,[579, 236]), (-1,[379, 256]), (1,[359, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 2 8 3 5 7 9
def clause : Clause := [[(-1,[357, 289]), (-1,[579, 238]), (1,[379, 258]), (-1,[359, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by simpa [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 0 2 3 4 5 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,7,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 73, 41], ⟨45, true, (73939/250000)⟩⟩, ⟨.polynomial 1, [4, 49, 45], ⟨578, false, (141741/500000)⟩⟩, ⟨.polynomial 2, [38, 36, 34], ⟨158, true, (96377/250000)⟩⟩, ⟨.polynomial 3, [87, 74, 85, 79, 29], ⟨28, true, (83/800)⟩⟩, ⟨.polynomial 4, [85, 69, 0, 71, 24], ⟨29, true, (3949/40000)⟩⟩, ⟨.polynomial 5, [84, 78, 83, 80, 29], ⟨36, true, (122597/1000000)⟩⟩, ⟨.polynomial 6, [81, 77, 80, 79, 30], ⟨68, true, (68531/500000)⟩⟩, ⟨.polynomial 7, [71, 56, 70, 59, 11], ⟨235, true, (258459/1000000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (258459/1000000)⟩, ⟨68, true, (68531/500000)⟩, ⟨36, true, (122597/1000000)⟩, ⟨29, true, (3949/40000)⟩, ⟨28, true, (83/800)⟩, ⟨158, true, (96377/250000)⟩, ⟨578, false, (141741/500000)⟩, ⟨45, true, (73939/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 56, 0, 58, 13], ⟨237, true, (21293/200000)⟩⟩, ⟨.polynomial 9, [72, 56, 71, 58, 26], ⟨138, true, (169927/1000000)⟩⟩, ⟨.polynomial 10, [61, 58, 60, 59, 15], ⟨137, true, (52657/250000)⟩⟩, ⟨.polynomial 11, [72, 61, 71, 62, 29], ⟨147, true, (76411/500000)⟩⟩, ⟨.polynomial 12, [83, 50, 82, 51, 36], ⟨589, true, (110861/1000000)⟩⟩, ⟨.polynomial 13, [65, 48, 62, 51, 15], ⟨359, true, (161133/1000000)⟩⟩, ⟨.polynomial 14, [91, 45, 81, 4, 34], ⟨139, true, (31153/250000)⟩⟩, ⟨.polynomial 15, [76, 61, 71, 66, 31], ⟨146, true, (152201/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (152201/1000000)⟩, ⟨139, true, (31153/250000)⟩, ⟨359, true, (161133/1000000)⟩, ⟨589, true, (110861/1000000)⟩, ⟨147, true, (76411/500000)⟩, ⟨137, true, (52657/250000)⟩, ⟨138, true, (169927/1000000)⟩, ⟨237, true, (21293/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [75, 62, 72, 65, 32], ⟨156, true, (124467/1000000)⟩⟩, ⟨.polynomial 17, [13, 64, 88, 79, 26], ⟨38, true, (56611/500000)⟩⟩, ⟨.polynomial 18, [86, 46, 83, 50, 18], ⟨78, true, (33109/250000)⟩⟩, ⟨.polynomial 19, [74, 47, 72, 51, 19], ⟨278, true, (33109/250000)⟩⟩, ⟨.polynomial 20, [15, 51, 87, 73, 39], ⟨129, true, (1643/15625)⟩⟩, ⟨.polynomial 21, [16, 50, 86, 75, 27], ⟨69, true, (105091/1000000)⟩⟩, ⟨.polynomial 22, [85, 97, 68, 105, 78, 101, 45], ⟨236, true, (98179/1000000)⟩⟩, ⟨.polynomial 23, [72, 16, 6, 5, 69, 94, 43], ⟨356, true, (201399/1000000)⟩⟩]
def state2 : List Endpoint := [⟨356, true, (201399/1000000)⟩, ⟨236, true, (98179/1000000)⟩, ⟨69, true, (105091/1000000)⟩, ⟨129, true, (1643/15625)⟩, ⟨278, true, (33109/250000)⟩, ⟨78, true, (33109/250000)⟩, ⟨38, true, (56611/500000)⟩, ⟨156, true, (124467/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [23, 77, 63, 19, 98, 81, 45], ⟨249, true, (83437/250000)⟩⟩, ⟨.polynomial 25, [74, 79, 71, 82, 1, 4, 40], ⟨156, true, (64443/500000)⟩⟩, ⟨.polynomial 26, [58, 12, 54, 75, 57, 74, 29], ⟨179, true, (48069/250000)⟩⟩, ⟨.polynomial 27, [57, 13, 55, 3, 56, 75, 30], ⟨679, true, (127081/1000000)⟩⟩, ⟨.polynomial 28, [111, 74, 103, 91, 108, 79, 53], ⟨246, true, (139949/1000000)⟩⟩, ⟨.polynomial 29, [28, 75, 102, 80, 104, 78, 54], ⟨456, true, (96419/500000)⟩⟩, ⟨.polynomial 30, [103, 19, 96, 79, 102, 76, 55], ⟨567, true, (579/4000)⟩⟩, ⟨.polynomial 31, [2, 16, 85, 82, 6, 77, 47], ⟨469, true, (149559/1000000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (149559/1000000)⟩, ⟨567, true, (579/4000)⟩, ⟨456, true, (96419/500000)⟩, ⟨246, true, (139949/1000000)⟩, ⟨679, true, (127081/1000000)⟩, ⟨179, true, (48069/250000)⟩, ⟨156, true, (64443/500000)⟩, ⟨249, true, (83437/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [90, 17, 86, 81, 89, 78, 48], ⟨569, true, (2071/15625)⟩⟩, ⟨.polynomial 33, [64, 27, 98, 79, 100, 78, 53], ⟨369, true, (142911/1000000)⟩⟩, ⟨.polynomial 34, [21, 25, 87, 82, 91, 78, 43], ⟨379, true, (30971/250000)⟩⟩, ⟨.polynomial 35, [117, 72, 106, 95, 31, 75, 44], ⟨47, true, (4851/40000)⟩⟩, ⟨.polynomial 36, [23, 96, 89, 76, 93, 73, 45], ⟨479, true, (30519/250000)⟩⟩, ⟨.polynomial 37, [99, 70, 80, 93, 90, 83, 52], ⟨168, true, (6623/50000)⟩⟩, ⟨.polynomial 38, [80, 66, 73, 75, 76, 70, 36], ⟨149, true, (102403/1000000)⟩⟩, ⟨.polynomial 39, [114, 112, 9], ⟨45, true, (189419/500000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (189419/500000)⟩, ⟨149, true, (102403/1000000)⟩, ⟨168, true, (6623/50000)⟩, ⟨479, true, (30519/250000)⟩, ⟨47, true, (4851/40000)⟩, ⟨379, true, (30971/250000)⟩, ⟨369, true, (142911/1000000)⟩, ⟨569, true, (2071/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨45, true, (189419/500000)⟩, ⟨149, true, (102403/1000000)⟩, ⟨168, true, (6623/50000)⟩, ⟨479, true, (30519/250000)⟩, ⟨47, true, (4851/40000)⟩, ⟨379, true, (30971/250000)⟩, ⟨369, true, (142911/1000000)⟩, ⟨569, true, (2071/15625)⟩, ⟨469, true, (149559/1000000)⟩, ⟨567, true, (579/4000)⟩, ⟨456, true, (96419/500000)⟩, ⟨679, true, (127081/1000000)⟩, ⟨179, true, (48069/250000)⟩, ⟨156, true, (64443/500000)⟩, ⟨236, true, (98179/1000000)⟩, ⟨69, true, (105091/1000000)⟩, ⟨129, true, (1643/15625)⟩, ⟨278, true, (33109/250000)⟩, ⟨78, true, (33109/250000)⟩, ⟨38, true, (56611/500000)⟩, ⟨146, true, (152201/1000000)⟩, ⟨359, true, (161133/1000000)⟩, ⟨589, true, (110861/1000000)⟩, ⟨147, true, (76411/500000)⟩, ⟨237, true, (21293/200000)⟩, ⟨68, true, (68531/500000)⟩, ⟨36, true, (122597/1000000)⟩, ⟨28, true, (83/800)⟩, ⟨158, true, (96377/250000)⟩, ⟨189, false, (17081536293/25000000000)⟩, ⟨148, false, (18715026517/25000000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨259, false, (748433/1000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨249, false, (876251/1000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨245, false, (132089161717/200000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨234, false, (326384895403/500000000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨18, false, (375741/500000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨49, false, (206366187819/250000000000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨25, false, (2518349557/3906250000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (43633812181/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 31, 33, 34, 36, 37, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 72, 74, 75, 77, 78, 79, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 100, 101, 102, 105, 106, 107, 109, 111, 113, 115, 120, 121, 122, 123, 124] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [82, 15, 8], ⟨49, true, (6953/20000)⟩⟩, ⟨.polynomial 41, [5, 19, 59], ⟨48, true, (346711/1000000)⟩⟩, ⟨.polynomial 42, [83, 79, 11], ⟨57, true, (1323/4000)⟩⟩, ⟨.polynomial 43, [82, 28, 5], ⟨18, true, (181261/500000)⟩⟩, ⟨.polynomial 44, [81, 19, 15], ⟨79, true, (81293/250000)⟩⟩, ⟨.polynomial 45, [29, 78, 71], ⟨234, true, (58493/200000)⟩⟩, ⟨.polynomial 46, [20, 76, 12], ⟨239, true, (33409/100000)⟩⟩, ⟨.polynomial 47, [80, 24, 65], ⟨248, true, (79609/250000)⟩⟩]
def state5 : List Endpoint := [⟨248, true, (79609/250000)⟩, ⟨239, true, (33409/100000)⟩, ⟨234, true, (58493/200000)⟩, ⟨79, true, (81293/250000)⟩, ⟨18, true, (181261/500000)⟩, ⟨57, true, (1323/4000)⟩, ⟨48, true, (346711/1000000)⟩, ⟨49, true, (6953/20000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [80, 78, 15], ⟨259, true, (19909/62500)⟩⟩, ⟨.polynomial 49, [75, 14, 12], ⟨349, true, (4237/12500)⟩⟩, ⟨.polynomial 50, [71, 15, 64], ⟨389, true, (77471/250000)⟩⟩, ⟨.polynomial 51, [66, 23, 65], ⟨189, true, (94569/250000)⟩⟩, ⟨.polynomial 52, [3, 65], ⟨59, true, (29449/250000)⟩⟩, ⟨.polynomial 53, [7], ⟨123, true, (58493/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [65, 76, 93, 40, 13, 4, 15], ⟨469, true, (170767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [66, 77, 94, 41, 95, 78, 43], ⟨568, true, (357807/1000000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (357807/1000000)⟩, ⟨469, true, (170767/1000000)⟩, ⟨123, true, (58493/200000)⟩, ⟨59, true, (29449/250000)⟩, ⟨189, true, (94569/250000)⟩, ⟨389, true, (77471/250000)⟩, ⟨349, true, (4237/12500)⟩, ⟨259, true, (19909/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 78, 95, 42, 34, 77, 71], ⟨678, true, (19719/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [68, 79, 96, 43, 93, 6, 5], ⟨689, true, (377179/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [68, 28, 99, 100, 16, 98], ⟨68, true, (733/5000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [68, 4, 34, 101, 106, 13, 12], ⟨236, true, (36389/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,8, false⟩, [69, 5, 35, 102, 47, 12, 89], ⟨268, true, (197581/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [69, 5, 2, 102, 99, 78, 9], ⟨169, true, (24659/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 78, 40, 19, 100, 79, 10], ⟨179, true, (200743/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [69, 5, 38, 4, 23, 83, 82], ⟨456, true, (216109/1000000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (216109/1000000)⟩, ⟨179, true, (200743/1000000)⟩, ⟨169, true, (24659/200000)⟩, ⟨268, true, (197581/1000000)⟩, ⟨236, true, (36389/250000)⟩, ⟨68, true, (733/5000)⟩, ⟨689, true, (377179/1000000)⟩, ⟨678, true, (19719/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [70, 78, 19, 42, 111, 99, 17], ⟨237, true, (129459/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [71, 79, 20, 43, 25, 85, 84], ⟨457, true, (61677/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [71, 92, 99, 1, 17, 47, 85], ⟨579, true, (3371/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [71, 89, 98, 7, 18, 48, 84], ⟨569, true, (13467/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [72, 90, 99, 8, 97, 17, 16], ⟨689, true, (189787/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [69, 87, 46, 102, 114, 29, 109], ⟨57, true, (71613/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [70, 88, 47, 103, 113, 112, 11], ⟨67, true, (50303/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [69, 44, 102, 103, 25, 99, 98], ⟨346, true, (309829/1000000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (309829/1000000)⟩, ⟨67, true, (50303/500000)⟩, ⟨57, true, (71613/200000)⟩, ⟨689, true, (189787/500000)⟩, ⟨569, true, (13467/100000)⟩, ⟨579, true, (3371/25000)⟩, ⟨457, true, (61677/500000)⟩, ⟨237, true, (129459/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨346, true, (309829/1000000)⟩, ⟨67, true, (50303/500000)⟩, ⟨57, true, (71613/200000)⟩, ⟨689, true, (189787/500000)⟩, ⟨569, true, (13467/100000)⟩, ⟨579, true, (3371/25000)⟩, ⟨457, true, (61677/500000)⟩, ⟨456, true, (216109/1000000)⟩, ⟨179, true, (200743/1000000)⟩, ⟨169, true, (24659/200000)⟩, ⟨268, true, (197581/1000000)⟩, ⟨236, true, (36389/250000)⟩, ⟨68, true, (733/5000)⟩, ⟨678, true, (19719/200000)⟩, ⟨568, true, (357807/1000000)⟩, ⟨123, true, (58493/200000)⟩, ⟨59, true, (29449/250000)⟩, ⟨389, true, (77471/250000)⟩, ⟨259, true, (19909/62500)⟩, ⟨239, true, (33409/100000)⟩, ⟨18, true, (181261/500000)⟩, ⟨168, true, (6623/50000)⟩, ⟨47, true, (4851/40000)⟩, ⟨369, true, (142911/1000000)⟩, ⟨156, true, (64443/500000)⟩, ⟨129, true, (1643/15625)⟩, ⟨38, true, (56611/500000)⟩, ⟨146, true, (152201/1000000)⟩, ⟨589, true, (110861/1000000)⟩, ⟨147, true, (76411/500000)⟩, ⟨189, false, (17081536293/25000000000)⟩, ⟨148, false, (18715026517/25000000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨259, false, (748433/1000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨249, false, (876251/1000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨245, false, (132089161717/200000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨234, false, (326384895403/500000000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨18, false, (375741/500000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨49, false, (206366187819/250000000000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (43633812181/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 23, 25, 28, 34, 36, 38, 45, 48, 51, 52, 54, 55, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110, 113, 114, 115, 116, 117, 118, 119] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [39, 24, 70, 71, 72, 6, 29], ⟨467, true, (25801/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [38, 5, 70, 72, 75, 64, 18], ⟨368, true, (71531/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [37, 5, 71, 12, 82, 22, 78], ⟨16, true, (24321/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [38, 6, 72, 13, 38], ⟨268, false, (403677/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,9, false⟩, [39, 7, 73, 14, 22, 32], ⟨569, true, (18719/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [40, 8, 74, 15, 40], ⟨689, false, (58567/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [40, 12, 70, 72, 89, 88, 87], ⟨27, true, (36499/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [41, 13, 71, 73, 69, 34, 31], ⟨167, true, (22367/200000)⟩⟩]
def state9 : List Endpoint := [⟨167, true, (22367/200000)⟩, ⟨27, true, (36499/250000)⟩, ⟨689, false, (58567/100000)⟩, ⟨569, true, (18719/125000)⟩, ⟨268, false, (403677/1000000)⟩, ⟨16, true, (24321/200000)⟩, ⟨368, true, (71531/500000)⟩, ⟨467, true, (25801/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [40, 64, 69, 72, 19, 79, 18], ⟨267, true, (124127/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [41, 65, 70, 73, 32, 4, 12], ⟨679, true, (95573/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [41, 65, 68, 39, 10, 72, 8], ⟨367, true, (32539/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [41, 65, 19, 66, 31, 86], ⟨78, true, (28761/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,9, false⟩, [42, 66, 20, 67, 88, 59], ⟨79, false, (312343/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [43, 67, 21, 68, 28, 87, 32], ⟨237, true, (38241/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,9, false⟩, [44, 68, 22, 69, 39, 49], ⟨279, false, (623403/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, false⟩, [9, 69, 5, 28, 25, 83], ⟨278, true, (74103/500000)⟩⟩]
def state10 : List Endpoint := [⟨278, true, (74103/500000)⟩, ⟨279, false, (623403/1000000)⟩, ⟨237, true, (38241/250000)⟩, ⟨79, false, (312343/500000)⟩, ⟨78, true, (28761/200000)⟩, ⟨367, true, (32539/250000)⟩, ⟨679, true, (95573/500000)⟩, ⟨267, true, (124127/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [97, 67], ⟨24, true, (44853/250000)⟩⟩, ⟨.polynomial 55, [18, 30], ⟨58, true, (706051/1000000)⟩⟩, ⟨.polynomial 56, [19, 31], ⟨89, true, (706051/1000000)⟩⟩, ⟨.polynomial 57, [10, 32], ⟨289, true, (182393/250000)⟩⟩, ⟨.polynomial 0, [98, 97, 27], ⟨45, true, (402109/1000000)⟩⟩, ⟨.polynomial 58, [43, 9, 79], ⟨48, true, (1119/3125)⟩⟩, ⟨.polynomial 59, [19, 23, 14], ⟨17, true, (167023/500000)⟩⟩, ⟨.polynomial 60, [20, 35, 44], ⟨18, true, (80133/200000)⟩⟩]
def state11 : List Endpoint := [⟨18, true, (80133/200000)⟩, ⟨17, true, (167023/500000)⟩, ⟨48, true, (1119/3125)⟩, ⟨45, true, (402109/1000000)⟩, ⟨289, true, (182393/250000)⟩, ⟨89, true, (706051/1000000)⟩, ⟨58, true, (706051/1000000)⟩, ⟨24, true, (44853/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [10, 96, 90], ⟨234, true, (84741/250000)⟩⟩, ⟨.polynomial 62, [36, 95, 87], ⟨123, true, (82889/250000)⟩⟩, ⟨.polynomial 63, [98, 10, 84], ⟨248, true, (167103/500000)⟩⟩, ⟨.polynomial 64, [98, 96, 22], ⟨259, true, (41969/125000)⟩⟩, ⟨.polynomial 65, [98, 38, 49], ⟨128, true, (423041/1000000)⟩⟩, ⟨.polynomial 66, [20, 98, 19], ⟨279, true, (408273/1000000)⟩⟩, ⟨.polynomial 67, [96, 94, 36], ⟨345, true, (154677/500000)⟩⟩, ⟨.polynomial 68, [97, 20, 30], ⟨346, true, (8159/25000)⟩⟩]
def state12 : List Endpoint := [⟨346, true, (8159/25000)⟩, ⟨345, true, (154677/500000)⟩, ⟨279, true, (408273/1000000)⟩, ⟨128, true, (423041/1000000)⟩, ⟨259, true, (41969/125000)⟩, ⟨248, true, (167103/500000)⟩, ⟨123, true, (82889/250000)⟩, ⟨234, true, (84741/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨346, true, (8159/25000)⟩, ⟨345, true, (154677/500000)⟩, ⟨279, true, (408273/1000000)⟩, ⟨128, true, (423041/1000000)⟩, ⟨259, true, (41969/125000)⟩, ⟨248, true, (167103/500000)⟩, ⟨123, true, (82889/250000)⟩, ⟨234, true, (84741/250000)⟩, ⟨18, true, (80133/200000)⟩, ⟨17, true, (167023/500000)⟩, ⟨48, true, (1119/3125)⟩, ⟨45, true, (402109/1000000)⟩, ⟨289, true, (182393/250000)⟩, ⟨89, true, (706051/1000000)⟩, ⟨58, true, (706051/1000000)⟩, ⟨24, true, (44853/250000)⟩, ⟨279, false, (623403/1000000)⟩, ⟨237, true, (38241/250000)⟩, ⟨79, false, (312343/500000)⟩, ⟨78, true, (28761/200000)⟩, ⟨679, true, (95573/500000)⟩, ⟨27, true, (36499/250000)⟩, ⟨268, false, (403677/1000000)⟩, ⟨16, true, (24321/200000)⟩, ⟨368, true, (71531/500000)⟩, ⟨67, true, (50303/500000)⟩, ⟨57, true, (71613/200000)⟩, ⟨579, true, (3371/25000)⟩, ⟨457, true, (61677/500000)⟩, ⟨179, true, (200743/1000000)⟩, ⟨169, true, (24659/200000)⟩, ⟨236, true, (36389/250000)⟩, ⟨678, true, (19719/200000)⟩, ⟨568, true, (357807/1000000)⟩, ⟨59, true, (29449/250000)⟩, ⟨389, true, (77471/250000)⟩, ⟨38, true, (56611/500000)⟩, ⟨189, false, (17081536293/25000000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨134, false, (436926443219/500000000000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨249, false, (876251/1000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨245, false, (132089161717/200000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨234, false, (326384895403/500000000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨18, false, (375741/500000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨49, false, (206366187819/250000000000)⟩, ⟨45, false, (82525533629/125000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (265259/500000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 25, 28, 29, 30, 33, 34, 37, 38, 40, 41, 43, 45, 46, 48, 49, 58, 62, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [60, 29, 59], ⟨189, true, (386743/1000000)⟩⟩, ⟨.polynomial 70, [33, 21, 60], ⟨689, true, (382741/1000000)⟩⟩, ⟨.polynomial 3, [85, 16, 84, 38, 60], ⟨28, true, (111503/1000000)⟩⟩, ⟨.polynomial 4, [84, 16, 0, 80, 56], ⟨29, true, (12647/125000)⟩⟩, ⟨.polynomial 6, [83, 18, 14, 82, 60], ⟨68, true, (149899/1000000)⟩⟩, ⟨.polynomial 7, [12, 74, 11, 6, 44], ⟨235, true, (8079/25000)⟩⟩, ⟨.polynomial 12, [20, 69, 40, 70, 62], ⟨589, true, (116051/1000000)⟩⟩, ⟨.polynomial 71, [1, 70, 11, 8, 55], ⟨359, true, (50693/250000)⟩⟩]
def state13 : List Endpoint := [⟨359, true, (50693/250000)⟩, ⟨589, true, (116051/1000000)⟩, ⟨235, true, (8079/25000)⟩, ⟨68, true, (149899/1000000)⟩, ⟨29, true, (12647/125000)⟩, ⟨28, true, (111503/1000000)⟩, ⟨689, true, (382741/1000000)⟩, ⟨189, true, (386743/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [88, 6, 3, 80, 30], ⟨69, true, (12271/100000)⟩⟩, ⟨.polynomial 73, [82, 7, 81, 42, 31], ⟨569, true, (170609/1000000)⟩⟩, ⟨.polynomial 17, [7, 77, 24, 86, 53], ⟨38, true, (117199/1000000)⟩⟩, ⟨.polynomial 74, [25, 70, 30, 4, 63], ⟨578, true, (23509/250000)⟩⟩, ⟨.polynomial 18, [20, 71, 25, 72, 49], ⟨78, true, (150637/1000000)⟩⟩, ⟨.polynomial 75, [18, 6, 25, 77, 56], ⟨489, true, (16143/125000)⟩⟩, ⟨.polynomial 19, [17, 73, 26, 74, 51], ⟨278, true, (39221/250000)⟩⟩, ⟨.polynomial 20, [11, 14, 92, 27, 67], ⟨129, true, (61079/500000)⟩⟩]
def state14 : List Endpoint := [⟨129, true, (61079/500000)⟩, ⟨278, true, (39221/250000)⟩, ⟨489, true, (16143/125000)⟩, ⟨78, true, (150637/1000000)⟩, ⟨578, true, (23509/250000)⟩, ⟨38, true, (117199/1000000)⟩, ⟨569, true, (170609/1000000)⟩, ⟨69, true, (12271/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [20, 2, 28, 79, 61], ⟨589, true, (31729/250000)⟩⟩, ⟨.polynomial 77, [24, 40, 88, 97, 23, 96, 64], ⟨36, true, (69463/500000)⟩⟩, ⟨.polynomial 78, [16, 39, 30, 43, 90, 5, 36], ⟨268, true, (114687/500000)⟩⟩, ⟨.polynomial 79, [27, 91, 18, 99, 96, 0, 71], ⟨126, true, (107977/1000000)⟩⟩, ⟨.polynomial 24, [31, 32, 84, 16, 30, 24, 74], ⟨249, true, (241511/500000)⟩⟩, ⟨.polynomial 80, [46, 33, 53, 17, 8, 93, 37], ⟨68, true, (156213/1000000)⟩⟩, ⟨.polynomial 81, [93, 94, 88, 1, 22, 6, 71], ⟨146, true, (17949/100000)⟩⟩, ⟨.polynomial 26, [83, 15, 82, 92, 22, 91, 61], ⟨179, true, (55467/250000)⟩⟩]
def state15 : List Endpoint := [⟨179, true, (55467/250000)⟩, ⟨146, true, (17949/100000)⟩, ⟨68, true, (156213/1000000)⟩, ⟨249, true, (241511/500000)⟩, ⟨126, true, (107977/1000000)⟩, ⟨268, true, (114687/500000)⟩, ⟨36, true, (69463/500000)⟩, ⟨589, true, (31729/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 33, [23, 6, 37, 90, 101, 48, 77], ⟨369, true, (176579/1000000)⟩⟩, ⟨.polynomial 34, [8, 42, 37, 93, 29, 90, 68], ⟨379, true, (143499/1000000)⟩⟩, ⟨.polynomial 35, [108, 88, 40, 100, 23, 54, 69], ⟨47, true, (31901/250000)⟩⟩, ⟨.polynomial 82, [35, 17, 26, 105, 104, 60, 79], ⟨156, true, (39281/250000)⟩⟩, ⟨.polynomial 83, [36, 55, 27, 54, 105, 16, 80], ⟨157, true, (45961/200000)⟩⟩, ⟨.polynomial 37, [105, 59, 64, 9, 41, 95, 78], ⟨168, true, (37671/250000)⟩⟩, ⟨.polynomial 84, [41, 28, 94, 21, 40, 20, 84], ⟨469, true, (64633/250000)⟩⟩, ⟨.polynomial 44, [56, 22, 51], ⟨79, true, (207231/500000)⟩⟩]
def state16 : List Endpoint := [⟨79, true, (207231/500000)⟩, ⟨469, true, (64633/250000)⟩, ⟨168, true, (37671/250000)⟩, ⟨157, true, (45961/200000)⟩, ⟨156, true, (39281/250000)⟩, ⟨47, true, (31901/250000)⟩, ⟨379, true, (143499/1000000)⟩, ⟨369, true, (176579/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨79, true, (207231/500000)⟩, ⟨469, true, (64633/250000)⟩, ⟨168, true, (37671/250000)⟩, ⟨157, true, (45961/200000)⟩, ⟨156, true, (39281/250000)⟩, ⟨47, true, (31901/250000)⟩, ⟨379, true, (143499/1000000)⟩, ⟨369, true, (176579/1000000)⟩, ⟨179, true, (55467/250000)⟩, ⟨146, true, (17949/100000)⟩, ⟨68, true, (156213/1000000)⟩, ⟨126, true, (107977/1000000)⟩, ⟨268, true, (114687/500000)⟩, ⟨36, true, (69463/500000)⟩, ⟨589, true, (31729/250000)⟩, ⟨129, true, (61079/500000)⟩, ⟨278, true, (39221/250000)⟩, ⟨78, true, (150637/1000000)⟩, ⟨578, true, (23509/250000)⟩, ⟨38, true, (117199/1000000)⟩, ⟨569, true, (170609/1000000)⟩, ⟨69, true, (12271/100000)⟩, ⟨359, true, (50693/250000)⟩, ⟨29, true, (12647/125000)⟩, ⟨345, true, (154677/500000)⟩, ⟨279, true, (408273/1000000)⟩, ⟨234, true, (84741/250000)⟩, ⟨17, true, (167023/500000)⟩, ⟨45, true, (402109/1000000)⟩, ⟨289, true, (182393/250000)⟩, ⟨89, true, (706051/1000000)⟩, ⟨58, true, (706051/1000000)⟩, ⟨24, true, (44853/250000)⟩, ⟨237, true, (38241/250000)⟩, ⟨27, true, (36499/250000)⟩, ⟨16, true, (24321/200000)⟩, ⟨236, true, (36389/250000)⟩, ⟨189, false, (17081536293/25000000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨125, false, (102729155909/125000000000)⟩, ⟨249, false, (876251/1000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨234, false, (326384895403/500000000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨18, false, (375741/500000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨49, false, (206366187819/250000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 28, 33, 34, 39, 41, 43, 44, 45, 46, 47, 49, 53, 55, 63, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 85, [36, 11, 63], ⟨123, true, (346533/1000000)⟩⟩, ⟨.polynomial 46, [37, 68, 8], ⟨239, true, (83027/200000)⟩⟩, ⟨.polynomial 86, [70, 13, 6], ⟨125, true, (358101/1000000)⟩⟩, ⟨.polynomial 48, [71, 70, 23], ⟨259, true, (356609/1000000)⟩⟩, ⟨.polynomial 87, [16, 71, 44], ⟨689, false, (553877/1000000)⟩⟩, ⟨.polynomial 88, [69, 67, 23], ⟨358, true, (70009/250000)⟩⟩, ⟨.polynomial 50, [68, 12, 62], ⟨389, true, (329499/1000000)⟩⟩, ⟨.polynomial 89, [10, 25, 64], ⟨158, true, (416841/1000000)⟩⟩]
def state17 : List Endpoint := [⟨158, true, (416841/1000000)⟩, ⟨389, true, (329499/1000000)⟩, ⟨358, true, (70009/250000)⟩, ⟨689, false, (553877/1000000)⟩, ⟨259, true, (356609/1000000)⟩, ⟨125, true, (358101/1000000)⟩, ⟨239, true, (83027/200000)⟩, ⟨123, true, (346533/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [65, 16, 64], ⟨189, true, (101967/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [63, 72, 44, 22, 40, 3, 1], ⟨568, true, (369481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [64, 73, 45, 23, 40, 3, 1], ⟨689, true, (399539/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [64, 12, 32, 85, 89, 37, 9], ⟨236, true, (5183/31250)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [65, 13, 33, 86, 46, 81, 37], ⟨267, true, (145117/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [63, 2, 34, 23, 63], ⟨69, false, (319989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [64, 3, 35, 24, 42, 75, 74], ⟨456, true, (29253/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,9, false⟩, [65, 71, 15, 32, 38, 55], ⟨279, false, (19429/31250)⟩⟩]
def state18 : List Endpoint := [⟨279, false, (19429/31250)⟩, ⟨456, true, (29253/125000)⟩, ⟨69, false, (319989/1000000)⟩, ⟨267, true, (145117/1000000)⟩, ⟨236, true, (5183/31250)⟩, ⟨689, true, (399539/1000000)⟩, ⟨568, true, (369481/1000000)⟩, ⟨189, true, (101967/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [66, 72, 16, 33, 44, 77, 76], ⟨457, true, (62913/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [67, 73, 17, 34, 48, 31], ⟨578, true, (9681/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [67, 83, 87, 51, 14, 40, 78], ⟨579, true, (29239/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [67, 82, 30, 7, 35, 81, 76], ⟨678, true, (6379/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 83, 31, 8, 45, 26, 28], ⟨679, true, (200899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [69, 84, 32, 9, 50, 14, 12], ⟨689, true, (25381/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [67, 81, 38, 91, 99, 50, 53], ⟨57, true, (36907/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [68, 82, 39, 92, 98, 97, 33], ⟨67, true, (10197/100000)⟩⟩]
def state19 : List Endpoint := [⟨67, true, (10197/100000)⟩, ⟨57, true, (36907/100000)⟩, ⟨689, true, (25381/62500)⟩, ⟨679, true, (200899/1000000)⟩, ⟨678, true, (6379/62500)⟩, ⟨579, true, (29239/200000)⟩, ⟨578, true, (9681/100000)⟩, ⟨457, true, (62913/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [67, 28, 35, 92, 50, 48, 90], ⟨346, true, (170149/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [9, 4, 92, 12, 101, 52, 97], ⟨16, true, (4033/31250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [10, 5, 93, 13, 97, 88, 19], ⟨368, true, (148201/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [67, 5, 94, 39, 67], ⟨268, false, (75431/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [68, 6, 95, 40, 68], ⟨269, false, (240781/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,9, false⟩, [69, 7, 96, 41, 25, 43], ⟨569, true, (178739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [69, 13, 94, 95, 108, 62, 107], ⟨27, true, (73481/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [70, 14, 95, 96, 30, 101, 28], ⟨127, true, (3097/8000)⟩⟩]
def state20 : List Endpoint := [⟨127, true, (3097/8000)⟩, ⟨27, true, (73481/500000)⟩, ⟨569, true, (178739/1000000)⟩, ⟨269, false, (240781/1000000)⟩, ⟨268, false, (75431/200000)⟩, ⟨368, true, (148201/1000000)⟩, ⟨16, true, (4033/31250)⟩, ⟨346, true, (170149/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [71, 15, 96, 97, 95, 41, 36], ⟨167, true, (24567/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [71, 15, 95, 97, 40, 3, 11], ⟨679, true, (27809/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [71, 90, 42, 91, 33, 105, 32], ⟨237, true, (34271/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, false⟩, [30, 91, 1, 15, 45, 65], ⟨78, true, (78167/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, false⟩, [31, 92, 2, 16, 22, 86], ⟨79, false, (155263/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,5, false⟩, [32, 93, 3, 17, 105, 79, 33], ⟨257, false, (226791/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, false⟩, [33, 94, 4, 18, 50, 67], ⟨278, true, (172953/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, false⟩, [34, 95, 5, 19, 10, 79], ⟨279, false, (608083/1000000)⟩⟩]
def state21 : List Endpoint := [⟨279, false, (608083/1000000)⟩, ⟨278, true, (172953/1000000)⟩, ⟨257, false, (226791/500000)⟩, ⟨79, false, (155263/250000)⟩, ⟨78, true, (78167/500000)⟩, ⟨237, true, (34271/200000)⟩, ⟨679, true, (27809/125000)⟩, ⟨167, true, (24567/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨279, false, (608083/1000000)⟩, ⟨278, true, (172953/1000000)⟩, ⟨257, false, (226791/500000)⟩, ⟨79, false, (155263/250000)⟩, ⟨78, true, (78167/500000)⟩, ⟨237, true, (34271/200000)⟩, ⟨679, true, (27809/125000)⟩, ⟨167, true, (24567/200000)⟩, ⟨127, true, (3097/8000)⟩, ⟨27, true, (73481/500000)⟩, ⟨569, true, (178739/1000000)⟩, ⟨268, false, (75431/200000)⟩, ⟨368, true, (148201/1000000)⟩, ⟨16, true, (4033/31250)⟩, ⟨346, true, (170149/500000)⟩, ⟨67, true, (10197/100000)⟩, ⟨57, true, (36907/100000)⟩, ⟨678, true, (6379/62500)⟩, ⟨579, true, (29239/200000)⟩, ⟨457, true, (62913/500000)⟩, ⟨456, true, (29253/125000)⟩, ⟨267, true, (145117/1000000)⟩, ⟨236, true, (5183/31250)⟩, ⟨568, true, (369481/1000000)⟩, ⟨189, true, (101967/250000)⟩, ⟨689, false, (553877/1000000)⟩, ⟨168, true, (37671/250000)⟩, ⟨47, true, (31901/250000)⟩, ⟨68, true, (156213/1000000)⟩, ⟨126, true, (107977/1000000)⟩, ⟨268, true, (114687/500000)⟩, ⟨589, true, (31729/250000)⟩, ⟨129, true, (61079/500000)⟩, ⟨38, true, (117199/1000000)⟩, ⟨24, true, (44853/250000)⟩, ⟨189, false, (17081536293/25000000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨249, false, (876251/1000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨124, false, (875300577309/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨18, false, (375741/500000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨49, false, (206366187819/250000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33298589937/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 21, 23, 25, 27, 28, 30, 31, 35, 42, 45, 50, 51, 52, 54, 55, 59, 72, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 6,9, false⟩, [25, 52, 6, 17, 25], ⟨679, false, (358813/1000000)⟩⟩, ⟨.polynomial 55, [16, 18], ⟨58, true, (177721/250000)⟩⟩, ⟨.polynomial 56, [17, 19], ⟨89, true, (177721/250000)⟩⟩, ⟨.polynomial 57, [24, 20], ⟨289, true, (754031/1000000)⟩⟩, ⟨.polynomial 0, [74, 73, 24], ⟨45, true, (52503/125000)⟩⟩, ⟨.polynomial 58, [32, 9, 60], ⟨48, true, (188469/500000)⟩⟩, ⟨.polynomial 59, [19, 21, 13], ⟨17, true, (353861/1000000)⟩⟩, ⟨.polynomial 60, [20, 35, 33], ⟨18, true, (435953/1000000)⟩⟩]
def state22 : List Endpoint := [⟨18, true, (435953/1000000)⟩, ⟨17, true, (353861/1000000)⟩, ⟨48, true, (188469/500000)⟩, ⟨45, true, (52503/125000)⟩, ⟨289, true, (754031/1000000)⟩, ⟨89, true, (177721/250000)⟩, ⟨58, true, (177721/250000)⟩, ⟨679, false, (358813/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 61, [13, 73, 69], ⟨234, true, (71471/200000)⟩⟩, ⟨.polynomial 62, [31, 38, 68], ⟨123, true, (366833/1000000)⟩⟩, ⟨.polynomial 63, [75, 11, 65], ⟨248, true, (358953/1000000)⟩⟩, ⟨.polynomial 64, [75, 74, 21], ⟨259, true, (364739/1000000)⟩⟩, ⟨.polynomial 66, [33, 75, 18], ⟨279, true, (460589/1000000)⟩⟩, ⟨.polynomial 90, [51, 0, 65], ⟨278, false, (161331/500000)⟩⟩, ⟨.polynomial 70, [31, 20, 66], ⟨689, true, (6524/15625)⟩⟩, ⟨.polynomial 3, [89, 13, 88, 48, 66], ⟨28, true, (113291/1000000)⟩⟩]
def state23 : List Endpoint := [⟨28, true, (113291/1000000)⟩, ⟨689, true, (6524/15625)⟩, ⟨278, false, (161331/500000)⟩, ⟨279, true, (460589/1000000)⟩, ⟨259, true, (364739/1000000)⟩, ⟨248, true, (358953/1000000)⟩, ⟨123, true, (366833/1000000)⟩, ⟨234, true, (71471/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 91, [88, 12, 0, 48, 55], ⟨29, true, (102131/1000000)⟩⟩, ⟨.polynomial 72, [88, 2, 45, 80, 28], ⟨69, true, (35369/250000)⟩⟩, ⟨.polynomial 92, [33, 3, 0, 35, 17], ⟨68, true, (158901/1000000)⟩⟩, ⟨.polynomial 73, [83, 4, 82, 42, 30], ⟨569, true, (12129/62500)⟩⟩, ⟨.polynomial 93, [28, 72, 7, 73, 6], ⟨179, true, (122167/500000)⟩⟩, ⟨.polynomial 74, [19, 73, 25, 52, 67], ⟨578, true, (98149/1000000)⟩⟩, ⟨.polynomial 94, [3, 74, 19, 39, 47], ⟨78, true, (39419/250000)⟩⟩, ⟨.polynomial 75, [12, 54, 19, 80, 63], ⟨489, true, (1401/10000)⟩⟩]
def state24 : List Endpoint := [⟨489, true, (1401/10000)⟩, ⟨78, true, (39419/250000)⟩, ⟨578, true, (98149/1000000)⟩, ⟨179, true, (122167/500000)⟩, ⟨569, true, (12129/62500)⟩, ⟨68, true, (158901/1000000)⟩, ⟨69, true, (35369/250000)⟩, ⟨29, true, (102131/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 95, [54, 76, 20, 41, 49], ⟨278, true, (8873/50000)⟩⟩, ⟨.polynomial 20, [8, 49, 93, 21, 71], ⟨129, true, (127641/1000000)⟩⟩, ⟨.polynomial 76, [14, 2, 22, 82, 67], ⟨589, true, (17293/125000)⟩⟩, ⟨.polynomial 77, [18, 40, 89, 98, 17, 97, 70], ⟨36, true, (9267/62500)⟩⟩, ⟨.polynomial 78, [13, 37, 24, 43, 91, 5, 31], ⟨268, true, (123109/500000)⟩⟩, ⟨.polynomial 79, [21, 92, 53, 100, 97, 0, 75], ⟨126, true, (115757/1000000)⟩⟩, ⟨.polynomial 96, [87, 17, 3, 95, 86, 5, 32], ⟨489, true, (159187/1000000)⟩⟩, ⟨.polynomial 24, [26, 27, 88, 14, 25, 19, 79], ⟨249, true, (264743/500000)⟩⟩]
def state25 : List Endpoint := [⟨249, true, (264743/500000)⟩, ⟨489, true, (159187/1000000)⟩, ⟨126, true, (115757/1000000)⟩, ⟨268, true, (123109/500000)⟩, ⟨36, true, (9267/62500)⟩, ⟨589, true, (17293/125000)⟩, ⟨129, true, (127641/1000000)⟩, ⟨278, true, (8873/50000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 80, [47, 28, 49, 15, 9, 95, 32], ⟨68, true, (167701/1000000)⟩⟩, ⟨.polynomial 81, [95, 96, 92, 1, 47, 7, 77], ⟨146, true, (11877/62500)⟩⟩, ⟨.polynomial 97, [58, 56, 30, 93, 8, 46, 73], ⟨369, true, (190591/1000000)⟩⟩, ⟨.polynomial 34, [8, 40, 31, 95, 23, 93, 75], ⟨379, true, (154717/1000000)⟩⟩, ⟨.polynomial 35, [109, 91, 34, 101, 20, 55, 76], ⟨47, true, (25751/200000)⟩⟩, ⟨.polynomial 36, [10, 102, 33, 56, 25, 92, 77], ⟨479, true, (85783/500000)⟩⟩, ⟨.polynomial 82, [30, 18, 62, 107, 106, 61, 84], ⟨156, true, (89579/500000)⟩⟩, ⟨.polynomial 98, [113, 17, 106, 55, 23, 99, 41], ⟨38, true, (7439/62500)⟩⟩]
def state26 : List Endpoint := [⟨38, true, (7439/62500)⟩, ⟨156, true, (89579/500000)⟩, ⟨479, true, (85783/500000)⟩, ⟨47, true, (25751/200000)⟩, ⟨379, true, (154717/1000000)⟩, ⟨369, true, (190591/1000000)⟩, ⟨146, true, (11877/62500)⟩, ⟨68, true, (167701/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨38, true, (7439/62500)⟩, ⟨156, true, (89579/500000)⟩, ⟨479, true, (85783/500000)⟩, ⟨47, true, (25751/200000)⟩, ⟨379, true, (154717/1000000)⟩, ⟨369, true, (190591/1000000)⟩, ⟨146, true, (11877/62500)⟩, ⟨68, true, (167701/1000000)⟩, ⟨489, true, (159187/1000000)⟩, ⟨126, true, (115757/1000000)⟩, ⟨268, true, (123109/500000)⟩, ⟨36, true, (9267/62500)⟩, ⟨589, true, (17293/125000)⟩, ⟨278, true, (8873/50000)⟩, ⟨78, true, (39419/250000)⟩, ⟨578, true, (98149/1000000)⟩, ⟨179, true, (122167/500000)⟩, ⟨569, true, (12129/62500)⟩, ⟨69, true, (35369/250000)⟩, ⟨689, true, (6524/15625)⟩, ⟨279, true, (460589/1000000)⟩, ⟨234, true, (71471/200000)⟩, ⟨18, true, (435953/1000000)⟩, ⟨17, true, (353861/1000000)⟩, ⟨48, true, (188469/500000)⟩, ⟨45, true, (52503/125000)⟩, ⟨289, true, (754031/1000000)⟩, ⟨58, true, (177721/250000)⟩, ⟨679, true, (27809/125000)⟩, ⟨27, true, (73481/500000)⟩, ⟨16, true, (4033/31250)⟩, ⟨67, true, (10197/100000)⟩, ⟨57, true, (36907/100000)⟩, ⟨579, true, (29239/200000)⟩, ⟨236, true, (5183/31250)⟩, ⟨189, true, (101967/250000)⟩, ⟨24, true, (44853/250000)⟩, ⟨189, false, (17081536293/25000000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨249, false, (876251/1000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨18, false, (375741/500000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨49, false, (206366187819/250000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 25, 27, 31, 32, 33, 34, 35, 36, 38, 46, 49, 53, 55, 56, 58, 62, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 83, [22, 33, 35, 32, 68, 15, 47], ⟨157, true, (255091/1000000)⟩⟩, ⟨.polynomial 84, [26, 20, 59, 19, 25, 18, 50], ⟨469, true, (74703/250000)⟩⟩, ⟨.polynomial 99, [38, 21, 72, 28, 73, 10, 49], ⟨246, true, (182519/1000000)⟩⟩, ⟨.polynomial 44, [34, 21, 31], ⟨79, true, (232959/500000)⟩⟩, ⟨.polynomial 100, [11, 22, 23], ⟨89, true, (726713/1000000)⟩⟩, ⟨.polynomial 100, [12, 52, 24], ⟨69, false, (36313/125000)⟩⟩, ⟨.polynomial 85, [40, 15, 66], ⟨123, true, (374613/1000000)⟩⟩, ⟨.polynomial 46, [41, 70, 12], ⟨239, true, (449447/1000000)⟩⟩]
def state27 : List Endpoint := [⟨239, true, (449447/1000000)⟩, ⟨123, true, (374613/1000000)⟩, ⟨69, false, (36313/125000)⟩, ⟨89, true, (726713/1000000)⟩, ⟨79, true, (232959/500000)⟩, ⟨246, true, (182519/1000000)⟩, ⟨469, true, (74703/250000)⟩, ⟨157, true, (255091/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 101, [5, 71, 6], ⟨249, true, (574331/1000000)⟩⟩, ⟨.polynomial 47, [74, 22, 65], ⟨248, true, (18173/50000)⟩⟩, ⟨.polynomial 86, [74, 19, 11], ⟨125, true, (77583/200000)⟩⟩, ⟨.polynomial 48, [75, 74, 28], ⟨259, true, (11877/31250)⟩⟩, ⟨.polynomial 87, [22, 75, 31], ⟨289, true, (378377/500000)⟩⟩, ⟨.polynomial 87, [23, 76, 53], ⟨689, false, (537033/1000000)⟩⟩, ⟨.polynomial 102, [27, 54, 67], ⟨279, false, (605791/1000000)⟩⟩, ⟨.polynomial 49, [77, 19, 17], ⟨349, true, (419283/1000000)⟩⟩]
def state28 : List Endpoint := [⟨349, true, (419283/1000000)⟩, ⟨279, false, (605791/1000000)⟩, ⟨689, false, (537033/1000000)⟩, ⟨289, true, (378377/500000)⟩, ⟨259, true, (11877/31250)⟩, ⟨125, true, (77583/200000)⟩, ⟨248, true, (18173/50000)⟩, ⟨249, true, (574331/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 88, [77, 75, 31], ⟨358, true, (284149/1000000)⟩⟩, ⟨.polynomial 50, [76, 21, 70], ⟨389, true, (340717/1000000)⟩⟩, ⟨.polynomial 89, [17, 33, 72], ⟨158, true, (2789/6250)⟩⟩, ⟨.polynomial 51, [73, 35, 72], ⟨189, true, (215167/500000)⟩⟩, ⟨.polynomial 103, [8, 5], ⟨579, true, (155001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [72, 81, 51, 32, 48, 4, 2], ⟨568, true, (381367/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [72, 20, 40, 92, 96, 43, 14], ⟨236, true, (89233/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [73, 21, 41, 93, 52, 88, 43], ⟨267, true, (153947/1000000)⟩⟩]
def state29 : List Endpoint := [⟨267, true, (153947/1000000)⟩, ⟨236, true, (89233/500000)⟩, ⟨568, true, (381367/1000000)⟩, ⟨579, true, (155001/1000000)⟩, ⟨189, true, (215167/500000)⟩, ⟨158, true, (2789/6250)⟩, ⟨389, true, (340717/1000000)⟩, ⟨358, true, (284149/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [73, 2, 31, 93, 92, 79, 4], ⟨169, true, (128823/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [72, 44, 43, 32, 50, 83, 82], ⟨456, true, (124459/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [73, 79, 22, 40, 51, 84, 83], ⟨457, true, (7983/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [74, 80, 23, 41, 54, 39], ⟨578, true, (100401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [74, 88, 37, 5, 41, 87, 82], ⟨678, true, (13123/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 89, 38, 6, 49, 33, 45], ⟨679, true, (111259/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [76, 90, 39, 7, 17, 12, 10], ⟨689, true, (8483/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [75, 87, 44, 96, 104, 56, 58], ⟨57, true, (47309/125000)⟩⟩]
def state30 : List Endpoint := [⟨57, true, (47309/125000)⟩, ⟨689, true, (8483/20000)⟩, ⟨679, true, (111259/500000)⟩, ⟨678, true, (13123/125000)⟩, ⟨578, true, (100401/1000000)⟩, ⟨457, true, (7983/62500)⟩, ⟨456, true, (124459/500000)⟩, ⟨169, true, (128823/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [76, 88, 45, 97, 103, 102, 39], ⟨67, true, (259/2500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [77, 89, 46, 98, 97, 7, 11], ⟨567, true, (8807/50000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [19, 4, 97, 10, 106, 57, 102], ⟨16, true, (66523/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [20, 5, 98, 11, 102, 94, 17], ⟨368, true, (155951/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,4, true⟩, [76, 5, 99, 46, 26, 79], ⟨246, false, (160263/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [77, 6, 100, 47, 77], ⟨268, false, (359101/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [78, 7, 101, 48, 78], ⟨269, false, (205883/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,9, false⟩, [79, 8, 102, 49, 27, 51], ⟨569, true, (198653/1000000)⟩⟩]
def state31 : List Endpoint := [⟨569, true, (198653/1000000)⟩, ⟨269, false, (205883/1000000)⟩, ⟨268, false, (359101/1000000)⟩, ⟨246, false, (160263/500000)⟩, ⟨368, true, (155951/1000000)⟩, ⟨16, true, (66523/500000)⟩, ⟨567, true, (8807/50000)⟩, ⟨67, true, (259/2500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨569, true, (198653/1000000)⟩, ⟨269, false, (205883/1000000)⟩, ⟨268, false, (359101/1000000)⟩, ⟨246, false, (160263/500000)⟩, ⟨368, true, (155951/1000000)⟩, ⟨16, true, (66523/500000)⟩, ⟨567, true, (8807/50000)⟩, ⟨67, true, (259/2500)⟩, ⟨57, true, (47309/125000)⟩, ⟨689, true, (8483/20000)⟩, ⟨678, true, (13123/125000)⟩, ⟨578, true, (100401/1000000)⟩, ⟨457, true, (7983/62500)⟩, ⟨456, true, (124459/500000)⟩, ⟨169, true, (128823/1000000)⟩, ⟨267, true, (153947/1000000)⟩, ⟨236, true, (89233/500000)⟩, ⟨579, true, (155001/1000000)⟩, ⟨189, true, (215167/500000)⟩, ⟨389, true, (340717/1000000)⟩, ⟨349, true, (419283/1000000)⟩, ⟨689, false, (537033/1000000)⟩, ⟨289, true, (378377/500000)⟩, ⟨259, true, (11877/31250)⟩, ⟨125, true, (77583/200000)⟩, ⟨249, true, (574331/1000000)⟩, ⟨239, true, (449447/1000000)⟩, ⟨123, true, (374613/1000000)⟩, ⟨69, false, (36313/125000)⟩, ⟨89, true, (726713/1000000)⟩, ⟨38, true, (7439/62500)⟩, ⟨156, true, (89579/500000)⟩, ⟨47, true, (25751/200000)⟩, ⟨379, true, (154717/1000000)⟩, ⟨369, true, (190591/1000000)⟩, ⟨146, true, (11877/62500)⟩, ⟨68, true, (167701/1000000)⟩, ⟨489, true, (159187/1000000)⟩, ⟨268, true, (123109/500000)⟩, ⟨179, true, (122167/500000)⟩, ⟨69, true, (35369/250000)⟩, ⟨27, true, (73481/500000)⟩, ⟨189, false, (17081536293/25000000000)⟩, ⟨358, false, (234741/500000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨249, false, (876251/1000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨18, false, (375741/500000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨49, false, (206366187819/250000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨35, false, (436091/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (6748576593/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 40, 41, 43, 44, 45, 46, 47, 48, 50, 56, 58, 69, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [44, 12, 65, 66, 27, 70, 24], ⟨127, true, (409987/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [45, 13, 66, 67, 65, 36, 32], ⟨167, true, (16161/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [45, 13, 65, 67, 36, 2, 11], ⟨679, true, (238453/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [45, 61, 42, 62, 30, 74, 29], ⟨237, true, (179847/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, false⟩, [25, 62, 1, 14, 40, 33], ⟨78, true, (34221/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, false⟩, [26, 63, 2, 15, 33, 57], ⟨79, false, (150799/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,5, false⟩, [27, 64, 3, 16, 74, 53, 29], ⟨257, false, (26931/62500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,6, false⟩, [28, 65, 4, 17, 9, 74], ⟨267, false, (104267/500000)⟩⟩]
def state32 : List Endpoint := [⟨267, false, (104267/500000)⟩, ⟨257, false, (26931/62500)⟩, ⟨79, false, (150799/250000)⟩, ⟨78, true, (34221/200000)⟩, ⟨237, true, (179847/1000000)⟩, ⟨679, true, (238453/1000000)⟩, ⟨167, true, (16161/125000)⟩, ⟨127, true, (409987/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,8, false⟩, [29, 66, 5, 18, 46, 30], ⟨278, true, (7623/40000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, false⟩, [30, 67, 6, 19, 10, 54], ⟨279, false, (9201/15625)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 3,8, false⟩, [31, 68, 7, 20, 14, 29], ⟨378, true, (93613/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 6,9, false⟩, [32, 69, 8, 21, 32], ⟨679, false, (339049/1000000)⟩⟩, ⟨.polynomial 55, [19, 22], ⟨58, true, (357717/500000)⟩⟩, ⟨.polynomial 0, [87, 86, 26], ⟨45, true, (217459/500000)⟩⟩, ⟨.polynomial 58, [46, 9, 74], ⟨48, true, (19643/50000)⟩⟩, ⟨.polynomial 59, [20, 22, 13], ⟨17, true, (182967/500000)⟩⟩]
def state33 : List Endpoint := [⟨17, true, (182967/500000)⟩, ⟨48, true, (19643/50000)⟩, ⟨45, true, (217459/500000)⟩, ⟨58, true, (357717/500000)⟩, ⟨679, false, (339049/1000000)⟩, ⟨378, true, (93613/1000000)⟩, ⟨279, false, (9201/15625)⟩, ⟨278, true, (7623/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 104, [23, 56, 13], ⟨79, true, (483529/1000000)⟩⟩, ⟨.polynomial 105, [12, 0, 75], ⟨89, true, (373817/500000)⟩⟩, ⟨.polynomial 61, [14, 87, 84], ⟨234, true, (365847/1000000)⟩⟩, ⟨.polynomial 106, [35, 86, 53], ⟨239, true, (462057/1000000)⟩⟩, ⟨.polynomial 64, [88, 87, 20], ⟨259, true, (384653/1000000)⟩⟩, ⟨.polynomial 66, [36, 88, 18], ⟨279, true, (2427/5000)⟩⟩, ⟨.polynomial 90, [13, 0, 80], ⟨289, true, (30759/40000)⟩⟩, ⟨.polynomial 90, [68, 1, 81], ⟨278, false, (297851/1000000)⟩⟩]
def state34 : List Endpoint := [⟨278, false, (297851/1000000)⟩, ⟨289, true, (30759/40000)⟩, ⟨279, true, (2427/5000)⟩, ⟨259, true, (384653/1000000)⟩, ⟨239, true, (462057/1000000)⟩, ⟨234, true, (365847/1000000)⟩, ⟨89, true, (373817/500000)⟩, ⟨79, true, (483529/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 67, [90, 89, 36], ⟨345, true, (4902/15625)⟩⟩, ⟨.polynomial 107, [14, 58, 83], ⟨389, true, (34133/100000)⟩⟩, ⟨.polynomial 108, [32, 37, 36], ⟨568, true, (15261/40000)⟩⟩, ⟨.polynomial 70, [37, 24, 85], ⟨689, true, (436437/1000000)⟩⟩, ⟨.polynomial 3, [106, 15, 105, 58, 85], ⟨28, true, (2859/25000)⟩⟩, ⟨.polynomial 4, [105, 11, 0, 101, 82], ⟨29, true, (26669/250000)⟩⟩, ⟨.polynomial 109, [105, 40, 37, 68, 22], ⟨68, true, (169141/1000000)⟩⟩, ⟨.polynomial 72, [106, 3, 0, 98, 33], ⟨69, true, (4901/31250)⟩⟩]
def state35 : List Endpoint := [⟨69, true, (4901/31250)⟩, ⟨68, true, (169141/1000000)⟩, ⟨29, true, (26669/250000)⟩, ⟨28, true, (2859/25000)⟩, ⟨689, true, (436437/1000000)⟩, ⟨568, true, (15261/40000)⟩, ⟨389, true, (34133/100000)⟩, ⟨345, true, (4902/15625)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨69, true, (4901/31250)⟩, ⟨29, true, (26669/250000)⟩, ⟨689, true, (436437/1000000)⟩, ⟨568, true, (15261/40000)⟩, ⟨389, true, (34133/100000)⟩, ⟨345, true, (4902/15625)⟩, ⟨278, false, (297851/1000000)⟩, ⟨289, true, (30759/40000)⟩, ⟨279, true, (2427/5000)⟩, ⟨259, true, (384653/1000000)⟩, ⟨239, true, (462057/1000000)⟩, ⟨234, true, (365847/1000000)⟩, ⟨79, true, (483529/1000000)⟩, ⟨17, true, (182967/500000)⟩, ⟨48, true, (19643/50000)⟩, ⟨45, true, (217459/500000)⟩, ⟨58, true, (357717/500000)⟩, ⟨679, false, (339049/1000000)⟩, ⟨279, false, (9201/15625)⟩, ⟨257, false, (26931/62500)⟩, ⟨79, false, (150799/250000)⟩, ⟨237, true, (179847/1000000)⟩, ⟨679, true, (238453/1000000)⟩, ⟨127, true, (409987/1000000)⟩, ⟨268, false, (359101/1000000)⟩, ⟨246, false, (160263/500000)⟩, ⟨368, true, (155951/1000000)⟩, ⟨16, true, (66523/500000)⟩, ⟨67, true, (259/2500)⟩, ⟨57, true, (47309/125000)⟩, ⟨678, true, (13123/125000)⟩, ⟨169, true, (128823/1000000)⟩, ⟨267, true, (153947/1000000)⟩, ⟨236, true, (89233/500000)⟩, ⟨579, true, (155001/1000000)⟩, ⟨189, true, (215167/500000)⟩, ⟨349, true, (419283/1000000)⟩, ⟨689, false, (537033/1000000)⟩, ⟨249, true, (574331/1000000)⟩, ⟨489, true, (159187/1000000)⟩, ⟨268, true, (123109/500000)⟩, ⟨27, true, (73481/500000)⟩, ⟨358, false, (234741/500000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨128, false, (822120187053/1000000000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨249, false, (876251/1000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨239, false, (748433/1000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨58, false, (875741/1000000)⟩, ⟨49, false, (206366187819/250000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 25, 26, 28, 29, 31, 34, 35, 36, 37, 39, 40, 42, 46, 47, 48, 49, 50, 52, 53, 57, 69, 70, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 110] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 73, [64, 2, 63, 3, 24], ⟨569, true, (42367/200000)⟩⟩, ⟨.polynomial 110, [30, 23, 29, 35, 21], ⟨567, true, (176237/1000000)⟩⟩, ⟨.polynomial 111, [30, 57, 14, 32, 19], ⟨78, true, (89069/500000)⟩⟩, ⟨.polynomial 112, [24, 37, 11, 64, 22], ⟨379, true, (169457/1000000)⟩⟩, ⟨.polynomial 93, [27, 59, 12, 60, 10], ⟨179, true, (69893/250000)⟩⟩, ⟨.polynomial 95, [45, 60, 12, 35, 42], ⟨278, true, (48241/250000)⟩⟩, ⟨.polynomial 113, [32, 61, 10, 36, 43], ⟨378, true, (23433/250000)⟩⟩, ⟨.polynomial 20, [8, 42, 74, 14, 58], ⟨129, true, (134081/1000000)⟩⟩]
def state36 : List Endpoint := [⟨129, true, (134081/1000000)⟩, ⟨378, true, (23433/250000)⟩, ⟨278, true, (48241/250000)⟩, ⟨179, true, (69893/250000)⟩, ⟨379, true, (169457/1000000)⟩, ⟨78, true, (89069/500000)⟩, ⟨567, true, (176237/1000000)⟩, ⟨569, true, (42367/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 76, [17, 47, 15, 66, 55], ⟨589, true, (151493/1000000)⟩⟩, ⟨.polynomial 114, [20, 9, 45, 79, 19, 78, 56], ⟨36, true, (159019/1000000)⟩⟩, ⟨.polynomial 78, [12, 51, 17, 38, 73, 7, 30], ⟨268, true, (26587/100000)⟩⟩, ⟨.polynomial 115, [24, 74, 6, 81, 78, 43, 31], ⟨126, true, (61629/500000)⟩⟩, ⟨.polynomial 116, [17, 75, 70, 45, 48, 76, 37], ⟨359, true, (264463/1000000)⟩⟩, ⟨.polynomial 117, [18, 21, 71, 34, 0, 78, 32], ⟨349, true, (224653/500000)⟩⟩, ⟨.polynomial 80, [42, 21, 44, 15, 11, 77, 32], ⟨68, true, (182439/1000000)⟩⟩, ⟨.polynomial 97, [50, 48, 22, 75, 7, 41, 60], ⟨369, true, (205839/1000000)⟩⟩]
def state37 : List Endpoint := [⟨369, true, (205839/1000000)⟩, ⟨68, true, (182439/1000000)⟩, ⟨349, true, (224653/500000)⟩, ⟨359, true, (264463/1000000)⟩, ⟨126, true, (61629/500000)⟩, ⟨268, true, (26587/100000)⟩, ⟨36, true, (159019/1000000)⟩, ⟨589, true, (151493/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 118, [1, 74, 18, 31, 16, 75, 67], ⟨456, true, (31597/125000)⟩⟩, ⟨.polynomial 119, [30, 16, 12, 85, 84, 15, 37], ⟨156, true, (198787/1000000)⟩⟩, ⟨.polynomial 120, [29, 49, 4, 6, 56, 78, 67], ⟨146, true, (52083/250000)⟩⟩, ⟨.polynomial 37, [85, 50, 23, 7, 26, 79, 68], ⟨168, true, (167773/1000000)⟩⟩, ⟨.polynomial 84, [35, 22, 79, 20, 34, 19, 72], ⟨469, true, (328431/1000000)⟩⟩, ⟨.polynomial 39, [90, 89, 4], ⟨45, true, (54847/125000)⟩⟩, ⟨.polynomial 44, [50, 22, 44], ⟨79, true, (99777/200000)⟩⟩, ⟨.polynomial 100, [8, 23, 25], ⟨89, true, (193927/250000)⟩⟩]
def state38 : List Endpoint := [⟨89, true, (193927/250000)⟩, ⟨79, true, (99777/200000)⟩, ⟨45, true, (54847/125000)⟩, ⟨469, true, (328431/1000000)⟩, ⟨168, true, (167773/1000000)⟩, ⟨146, true, (52083/250000)⟩, ⟨156, true, (198787/1000000)⟩, ⟨456, true, (31597/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨89, true, (193927/250000)⟩, ⟨79, true, (99777/200000)⟩, ⟨45, true, (54847/125000)⟩, ⟨469, true, (328431/1000000)⟩, ⟨168, true, (167773/1000000)⟩, ⟨146, true, (52083/250000)⟩, ⟨156, true, (198787/1000000)⟩, ⟨369, true, (205839/1000000)⟩, ⟨68, true, (182439/1000000)⟩, ⟨126, true, (61629/500000)⟩, ⟨268, true, (26587/100000)⟩, ⟨36, true, (159019/1000000)⟩, ⟨589, true, (151493/1000000)⟩, ⟨378, true, (23433/250000)⟩, ⟨278, true, (48241/250000)⟩, ⟨179, true, (69893/250000)⟩, ⟨379, true, (169457/1000000)⟩, ⟨78, true, (89069/500000)⟩, ⟨569, true, (42367/200000)⟩, ⟨69, true, (4901/31250)⟩, ⟨689, true, (436437/1000000)⟩, ⟨279, true, (2427/5000)⟩, ⟨234, true, (365847/1000000)⟩, ⟨58, true, (357717/500000)⟩, ⟨279, false, (9201/15625)⟩, ⟨16, true, (66523/500000)⟩, ⟨236, true, (89233/500000)⟩, ⟨27, true, (73481/500000)⟩, ⟨358, false, (234741/500000)⟩, ⟨345, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨248, false, (655368276673/1000000000000)⟩, ⟨123, false, (655433463853/1000000000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨49, false, (206366187819/250000000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 26, 32, 35, 40, 42, 51, 57, 65, 66, 67, 68, 70, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 93, 94, 95] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 85, [26, 9, 42], ⟨123, true, (98681/250000)⟩⟩, ⟨.polynomial 46, [27, 46, 8], ⟨239, true, (95461/200000)⟩⟩, ⟨.polynomial 86, [48, 11, 8], ⟨125, true, (83009/200000)⟩⟩, ⟨.polynomial 48, [49, 48, 21], ⟨259, true, (79567/200000)⟩⟩, ⟨.polynomial 121, [13, 14, 8], ⟨128, true, (556901/1000000)⟩⟩, ⟨.polynomial 87, [15, 50, 25], ⟨289, true, (795307/1000000)⟩⟩, ⟨.polynomial 87, [16, 51, 36], ⟨689, false, (517381/1000000)⟩⟩, ⟨.polynomial 50, [20, 23, 44], ⟨389, true, (356189/1000000)⟩⟩]
def state39 : List Endpoint := [⟨389, true, (356189/1000000)⟩, ⟨689, false, (517381/1000000)⟩, ⟨289, true, (795307/1000000)⟩, ⟨128, true, (556901/1000000)⟩, ⟨259, true, (79567/200000)⟩, ⟨125, true, (83009/200000)⟩, ⟨239, true, (95461/200000)⟩, ⟨123, true, (98681/250000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 51, [46, 23, 45], ⟨189, true, (116393/250000)⟩⟩, ⟨.polynomial 103, [5, 33], ⟨579, true, (168831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [46, 52, 35, 21, 10, 2, 1], ⟨689, true, (442253/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [46, 14, 30, 60, 62, 33, 9], ⟨236, true, (23517/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [47, 15, 31, 61, 39, 59, 33], ⟨267, true, (158679/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [47, 2, 32, 21, 47], ⟨69, false, (251049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [48, 51, 15, 31, 16, 55, 54], ⟨457, true, (129719/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 5,8, true⟩, [49, 52, 16, 32, 38, 27], ⟨578, true, (106791/1000000)⟩⟩]
def state40 : List Endpoint := [⟨578, true, (106791/1000000)⟩, ⟨457, true, (129719/1000000)⟩, ⟨69, false, (251049/1000000)⟩, ⟨267, true, (158679/1000000)⟩, ⟨236, true, (23517/125000)⟩, ⟨689, true, (442253/1000000)⟩, ⟨579, true, (168831/1000000)⟩, ⟨189, true, (116393/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [49, 58, 25, 4, 30, 29, 54], ⟨678, true, (107321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [50, 59, 26, 5, 11, 9, 8], ⟨689, true, (449893/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [50, 57, 32, 65, 68, 67, 26], ⟨67, true, (105691/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [49, 1, 64, 29, 49], ⟨268, false, (166679/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [50, 2, 65, 30, 50], ⟨269, false, (20061/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,9, false⟩, [51, 3, 66, 31, 17, 33], ⟨569, true, (110169/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [51, 7, 65, 66, 64, 27, 28], ⟨167, true, (136801/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,1, true⟩, [51, 7, 36, 66, 22, 20, 18], ⟨127, true, (215453/500000)⟩⟩]
def state41 : List Endpoint := [⟨127, true, (215453/500000)⟩, ⟨167, true, (136801/1000000)⟩, ⟨569, true, (110169/500000)⟩, ⟨269, false, (20061/125000)⟩, ⟨268, false, (166679/500000)⟩, ⟨67, true, (105691/1000000)⟩, ⟨689, true, (449893/1000000)⟩, ⟨678, true, (107321/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨127, true, (215453/500000)⟩, ⟨167, true, (136801/1000000)⟩, ⟨569, true, (110169/500000)⟩, ⟨269, false, (20061/125000)⟩, ⟨268, false, (166679/500000)⟩, ⟨67, true, (105691/1000000)⟩, ⟨689, true, (449893/1000000)⟩, ⟨678, true, (107321/1000000)⟩, ⟨578, true, (106791/1000000)⟩, ⟨69, false, (251049/1000000)⟩, ⟨267, true, (158679/1000000)⟩, ⟨236, true, (23517/125000)⟩, ⟨579, true, (168831/1000000)⟩, ⟨689, false, (517381/1000000)⟩, ⟨289, true, (795307/1000000)⟩, ⟨259, true, (79567/200000)⟩, ⟨239, true, (95461/200000)⟩, ⟨369, true, (205839/1000000)⟩, ⟨126, true, (61629/500000)⟩, ⟨268, true, (26587/100000)⟩, ⟨378, true, (23433/250000)⟩, ⟨358, false, (234741/500000)⟩, ⟨289, false, (876251/1000000)⟩, ⟨258, false, (825706290829/1000000000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 17, 18, 20, 22, 31, 33, 34, 37, 52, 54, 55, 58, 60, 61, 62, 66, 67, 69, 70, 72, 74, 75] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [21, 8, 20, 29, 17, 2, 6], ⟨679, true, (128539/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, false⟩, [14, 27, 0, 8, 10, 25], ⟨79, false, (145449/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [15, 28, 1, 9, 13, 34, 18], ⟨237, true, (189817/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,5, false⟩, [16, 29, 2, 10, 34, 26, 18], ⟨257, false, (406767/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,6, false⟩, [17, 30, 3, 11, 8, 34], ⟨267, false, (184997/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, false⟩, [18, 31, 4, 12, 24, 19], ⟨278, true, (106381/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, false⟩, [19, 32, 5, 13, 9, 28], ⟨279, false, (56583/100000)⟩⟩, ⟨.polynomial 106, [18, 37, 24], ⟨239, true, (19479/40000)⟩⟩]
def state42 : List Endpoint := [⟨239, true, (19479/40000)⟩, ⟨279, false, (56583/100000)⟩, ⟨278, true, (106381/500000)⟩, ⟨267, false, (184997/1000000)⟩, ⟨257, false, (406767/1000000)⟩, ⟨237, true, (189817/1000000)⟩, ⟨79, false, (145449/250000)⟩, ⟨679, true, (128539/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 66, [18, 38, 7], ⟨279, true, (508757/1000000)⟩⟩, ⟨.polynomial 66, [2, 19, 39], ⟨679, false, (314151/1000000)⟩⟩, ⟨.polynomial 90, [4, 1, 36], ⟨289, true, (814519/1000000)⟩⟩, ⟨.polynomial 90, [33, 2, 37], ⟨278, false, (137247/500000)⟩⟩, ⟨.polynomial 70, [19, 11, 38], ⟨689, true, (457399/1000000)⟩⟩, ⟨.polynomial 122, [46, 14, 18, 31, 8], ⟨16, true, (13919/100000)⟩⟩, ⟨.polynomial 109, [47, 21, 19, 33, 9], ⟨68, true, (102923/500000)⟩⟩, ⟨.polynomial 72, [48, 2, 0, 45, 19], ⟨69, true, (185031/1000000)⟩⟩]
def state43 : List Endpoint := [⟨69, true, (185031/1000000)⟩, ⟨68, true, (102923/500000)⟩, ⟨16, true, (13919/100000)⟩, ⟨689, true, (457399/1000000)⟩, ⟨278, false, (137247/500000)⟩, ⟨289, true, (814519/1000000)⟩, ⟨679, false, (314151/1000000)⟩, ⟨279, true, (508757/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 92, [21, 3, 0, 23, 6], ⟨68, true, (43419/200000)⟩⟩, ⟨.polynomial 112, [14, 29, 8, 46, 13], ⟨379, true, (97551/500000)⟩⟩, ⟨.polynomial 93, [18, 44, 9, 45, 6], ⟨179, true, (159181/500000)⟩⟩, ⟨.polynomial 123, [29, 45, 10, 26, 9], ⟨278, true, (220777/1000000)⟩⟩, ⟨.polynomial 124, [17, 4, 2, 53, 12, 25, 13], ⟨36, true, (1851/10000)⟩⟩, ⟨.polynomial 125, [26, 13, 20, 55, 5, 18, 19], ⟨236, true, (189927/1000000)⟩⟩, ⟨.polynomial 126, [51, 52, 34, 0, 4, 53, 17], ⟨359, true, (159081/500000)⟩⟩, ⟨.polynomial 127, [52, 12, 35, 55, 0, 3, 46], ⟨379, true, (7833/40000)⟩⟩]
def state44 : List Endpoint := [⟨379, true, (7833/40000)⟩, ⟨359, true, (159081/500000)⟩, ⟨236, true, (189927/1000000)⟩, ⟨36, true, (1851/10000)⟩, ⟨278, true, (220777/1000000)⟩, ⟨179, true, (159181/500000)⟩, ⟨379, true, (97551/500000)⟩, ⟨68, true, (43419/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨379, true, (7833/40000)⟩, ⟨36, true, (1851/10000)⟩, ⟨179, true, (159181/500000)⟩, ⟨68, true, (43419/200000)⟩, ⟨69, true, (185031/1000000)⟩, ⟨16, true, (13919/100000)⟩, ⟨679, true, (128539/500000)⟩, ⟨67, true, (105691/1000000)⟩, ⟨678, true, (107321/1000000)⟩, ⟨89, false, (875741/1000000)⟩, ⟨13, false, (163857268431/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 3, 5, 7, 8, 10, 23, 29, 31, 48, 49, 50, 52] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 44, [7, 4, 6], ⟨79, true, (2739/5000)⟩⟩, ⟨.polynomial 100, [4, 5, 10], ⟨689, false, (94723/200000)⟩⟩, ⟨.polynomial 128, [10, 0, 13], ⟨679, false, (136647/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [13, 15, 8, 4, 2, 3, 5], ⟨679, true, (280373/1000000)⟩⟩]
def state45 : List Endpoint := [⟨679, true, (280373/1000000)⟩, ⟨679, false, (136647/500000)⟩, ⟨689, false, (94723/200000)⟩, ⟨79, true, (2739/5000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS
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
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  exact false_of_endpoints (index := areaIndex (6,7,9))
    (l := 0) (u := 1) (low := (280373/1000000)) (high := (136647/500000))
    hstate45 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmpmpmpmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmpmpmp
