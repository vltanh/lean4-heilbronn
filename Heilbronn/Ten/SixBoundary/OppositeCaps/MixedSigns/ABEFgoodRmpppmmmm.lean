module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFRegion
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFgoodBoundsRmpppm

/-! The scalar contradiction of the AB/EF route Rmpppmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpppmmmm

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

open MixedSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-22569931299/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1980448521/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((18722066861317/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-39529749649/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((115572478346679/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((495925237/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-4136103889/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-54160471369/687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-557795736327/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((38891559321/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (1,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((20081805597/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht11 (by rfl)
  let tb20 := (Bracket.fact (7,9,3) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht19 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨149, false, (7126648369/13750000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (16851021447/125000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (1606366247781/5500000000000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (7126648369/13750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((7126648369/13750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (34352161759/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((34352161759/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (1802093053/3437500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((1802093053/3437500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (8621013733/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((8621013733/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (313422289171/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((313422289171/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (174973/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((174973/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (17376174817/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((17376174817/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (315593869227/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((315593869227/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (1119471389853/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((1119471389853/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (151673124789/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((151673124789/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (212327/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((212327/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (98002058953/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((98002058953/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (60450853487/110000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((60450853487/110000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (55082897207/110000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((55082897207/110000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (32305247539/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((32305247539/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (16851021447/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-16851021447/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (13937993079/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-13937993079/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (28147838241/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-28147838241/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (12170008683/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-12170008683/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (1606366247781/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-1606366247781/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (3073649763/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-3073649763/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(-1,[125, 579]), (-1,[257, 159]), (1,[259, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(-1,[135, 579]), (-1,[357, 159]), (1,[359, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 8 0 3 4 9
def clause : Clause := [[(1,[34, 289]), (-1,[349, 28]), (-1,[49, 238]), (-1,[39, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(-1,[357, 149]), (-1,[579, 134]), (1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (2,3,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [[(1,[259, 179]), (-1,[129, 579]), (-1,[279, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 4 1 0 3 8 9
def clause : Clause := [[(-1,[38, 149]), (-1,[389, 14]), (1,[89, 134]), (-1,[39, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 6 0 3 8 9
def clause : Clause := [[(-1,[38, 269]), (-1,[389, 26]), (-1,[89, 236]), (1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (1,[134, 57]), (-1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,4,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.2
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [40, 38, 20], ⟨125, true, (40101/125000)⟩⟩, ⟨.polynomial 1, [6, 32, 29], ⟨347, false, (73149/200000)⟩⟩, ⟨.polynomial 2, [3, 30, 27], ⟨157, false, (72727/200000)⟩⟩, ⟨.polynomial 3, [3, 28, 24], ⟨179, false, (166151/500000)⟩⟩, ⟨.polynomial 4, [63, 56, 61, 57, 17], ⟨18, true, (25299/200000)⟩⟩, ⟨.polynomial 5, [52, 42, 51, 46, 13], ⟨239, true, (5973/50000)⟩⟩, ⟨.polynomial 6, [52, 40, 50, 41, 9], ⟨234, true, (19661/200000)⟩⟩, ⟨.polynomial 7, [50, 28, 48, 32, 7], ⟨247, true, (137409/1000000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (137409/1000000)⟩, ⟨234, true, (19661/200000)⟩, ⟨239, true, (5973/50000)⟩, ⟨18, true, (25299/200000)⟩, ⟨179, false, (166151/500000)⟩, ⟨157, false, (72727/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨125, true, (40101/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [43, 30, 42, 33, 6], ⟨148, true, (34541/250000)⟩⟩, ⟨.polynomial 9, [44, 30, 42, 34, 9], ⟨347, true, (130871/1000000)⟩⟩, ⟨.polynomial 10, [9, 28, 49, 29, 7], ⟨259, true, (105831/1000000)⟩⟩, ⟨.polynomial 11, [43, 39, 42, 40, 16], ⟨157, true, (24441/200000)⟩⟩, ⟨.polynomial 12, [44, 30, 43, 31, 9], ⟨359, true, (137853/1000000)⟩⟩, ⟨.polynomial 13, [72, 32, 63, 45, 15], ⟨15, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [60, 38, 51, 49, 22], ⟨139, true, (11711/50000)⟩⟩, ⟨.polynomial 15, [72, 42, 67, 49, 19], ⟨48, true, (50653/500000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (50653/500000)⟩, ⟨139, true, (11711/50000)⟩, ⟨15, true, (97719/1000000)⟩, ⟨359, true, (137853/1000000)⟩, ⟨157, true, (24441/200000)⟩, ⟨259, true, (105831/1000000)⟩, ⟨347, true, (130871/1000000)⟩, ⟨148, true, (34541/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [40, 77, 53, 0, 57, 11, 24], ⟨89, true, (40687/250000)⟩⟩, ⟨.polynomial 17, [55, 0, 53, 12, 54, 66, 33], ⟨169, true, (52767/500000)⟩⟩, ⟨.polynomial 18, [53, 54, 42, 63, 51, 56, 20], ⟨246, true, (13591/100000)⟩⟩, ⟨.polynomial 19, [52, 80, 73, 63, 75, 61, 33], ⟨289, true, (82737/500000)⟩⟩, ⟨.polynomial 20, [78, 0, 69, 14, 77, 56, 35], ⟨368, true, (95433/1000000)⟩⟩, ⟨.polynomial 21, [46, 8, 42, 53, 45, 52, 26], ⟨179, true, (145441/1000000)⟩⟩, ⟨.polynomial 22, [61, 46, 40, 65, 11, 47, 23], ⟨279, true, (73741/500000)⟩⟩, ⟨.polynomial 23, [54, 47, 41, 58, 10, 48, 24], ⟨379, true, (9171/62500)⟩⟩]
def state2 : List Endpoint := [⟨379, true, (9171/62500)⟩, ⟨279, true, (73741/500000)⟩, ⟨179, true, (145441/1000000)⟩, ⟨368, true, (95433/1000000)⟩, ⟨289, true, (82737/500000)⟩, ⟨246, true, (13591/100000)⟩, ⟨169, true, (52767/500000)⟩, ⟨89, true, (40687/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [17, 6, 59, 60, 70, 47, 32], ⟨369, true, (9359/62500)⟩⟩, ⟨.polynomial 25, [83, 74, 4], ⟨38, true, (281433/1000000)⟩⟩, ⟨.polynomial 26, [84, 74, 1], ⟨39, true, (5246/15625)⟩⟩, ⟨.polynomial 27, [19, 4, 48], ⟨249, true, (377891/1000000)⟩⟩, ⟨.polynomial 28, [66, 64, 10], ⟨129, true, (145767/500000)⟩⟩, ⟨.polynomial 29, [19, 60, 57], ⟨345, true, (316871/1000000)⟩⟩, ⟨.polynomial 30, [20, 6, 51], ⟨349, true, (370607/1000000)⟩⟩, ⟨.polynomial 31, [59, 56, 19], ⟨145, true, (61641/200000)⟩⟩]
def state3 : List Endpoint := [⟨145, true, (61641/200000)⟩, ⟨349, true, (370607/1000000)⟩, ⟨345, true, (316871/1000000)⟩, ⟨129, true, (145767/500000)⟩, ⟨249, true, (377891/1000000)⟩, ⟨39, true, (5246/15625)⟩, ⟨38, true, (281433/1000000)⟩, ⟨369, true, (9359/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨145, true, (61641/200000)⟩, ⟨349, true, (370607/1000000)⟩, ⟨345, true, (316871/1000000)⟩, ⟨129, true, (145767/500000)⟩, ⟨249, true, (377891/1000000)⟩, ⟨39, true, (5246/15625)⟩, ⟨38, true, (281433/1000000)⟩, ⟨369, true, (9359/62500)⟩, ⟨379, true, (9171/62500)⟩, ⟨179, true, (145441/1000000)⟩, ⟨246, true, (13591/100000)⟩, ⟨139, true, (11711/50000)⟩, ⟨15, true, (97719/1000000)⟩, ⟨359, true, (137853/1000000)⟩, ⟨259, true, (105831/1000000)⟩, ⟨347, true, (130871/1000000)⟩, ⟨148, true, (34541/250000)⟩, ⟨247, true, (137409/1000000)⟩, ⟨234, true, (19661/200000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 17, 18, 19, 21, 22, 23, 24, 25, 28, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 49, 50, 51, 53, 54, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 70, 75, 76, 77, 78, 81, 82, 83, 87, 90, 91, 92, 94, 95] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [39, 37, 9], ⟨149, true, (331441/1000000)⟩⟩, ⟨.polynomial 33, [54, 26], ⟨239, true, (123583/1000000)⟩⟩, ⟨.polynomial 34, [2], ⟨134, false, (138359/200000)⟩⟩, ⟨.polynomial 35, [5], ⟨135, false, (683129/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [38, 14, 61, 65, 10, 55, 50], ⟨368, true, (132637/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [39, 15, 62, 66, 60, 8, 4], ⟨169, true, (155897/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [35, 49, 55, 58, 23, 21, 45], ⟨467, true, (105123/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [36, 50, 56, 59, 11, 8, 6], ⟨469, true, (68811/200000)⟩⟩]
def state4 : List Endpoint := [⟨469, true, (68811/200000)⟩, ⟨467, true, (105123/1000000)⟩, ⟨169, true, (155897/1000000)⟩, ⟨368, true, (132637/1000000)⟩, ⟨135, false, (683129/1000000)⟩, ⟨134, false, (138359/200000)⟩, ⟨239, true, (123583/1000000)⟩, ⟨149, true, (331441/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [37, 51, 57, 60, 22, 21, 44], ⟨569, true, (101499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [33, 51, 53, 24, 7, 13, 23], ⟨279, true, (3867/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [34, 52, 54, 25, 55, 10], ⟨157, true, (15891/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [35, 53, 55, 26, 22, 10, 47], ⟨179, true, (78497/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [36, 54, 56, 27, 19, 4, 3], ⟨679, true, (30103/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [33, 1, 50, 52, 63, 17], ⟨247, true, (155153/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [34, 2, 51, 53, 61, 15], ⟨347, true, (36827/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [35, 3, 52, 54, 36, 51], ⟨157, false, (41963/125000)⟩⟩]
def state5 : List Endpoint := [⟨157, false, (41963/125000)⟩, ⟨347, true, (36827/250000)⟩, ⟨247, true, (155153/1000000)⟩, ⟨679, true, (30103/200000)⟩, ⟨179, true, (78497/500000)⟩, ⟨157, true, (15891/125000)⟩, ⟨279, true, (3867/25000)⟩, ⟨569, true, (101499/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 36, [69, 41], ⟨239, true, (2413/12500)⟩⟩, ⟨.polynomial 37, [75, 71, 12], ⟨38, true, (318637/1000000)⟩⟩, ⟨.polynomial 38, [4, 8, 55], ⟨249, true, (402833/1000000)⟩⟩, ⟨.polynomial 39, [68, 67, 13], ⟨129, true, (341897/1000000)⟩⟩, ⟨.polynomial 1, [5, 64, 62], ⟨345, true, (83327/250000)⟩⟩, ⟨.polynomial 40, [6, 29, 58], ⟨349, true, (96761/250000)⟩⟩, ⟨.polynomial 2, [64, 61, 11], ⟨145, true, (39141/125000)⟩⟩, ⟨.polynomial 3, [62, 60, 11], ⟨149, true, (171497/500000)⟩⟩]
def state6 : List Endpoint := [⟨149, true, (171497/500000)⟩, ⟨145, true, (39141/125000)⟩, ⟨349, true, (96761/250000)⟩, ⟨345, true, (83327/250000)⟩, ⟨129, true, (341897/1000000)⟩, ⟨249, true, (402833/1000000)⟩, ⟨38, true, (318637/1000000)⟩, ⟨239, true, (2413/12500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 41, [17, 61, 11], ⟨469, true, (174319/500000)⟩⟩, ⟨.polynomial 42, [7, 3, 30, 71, 57], ⟨389, true, (98563/500000)⟩⟩, ⟨.polynomial 7, [76, 63, 7, 65, 46], ⟨247, true, (39907/250000)⟩⟩, ⟨.polynomial 9, [74, 64, 5, 66, 47], ⟨347, true, (75129/500000)⟩⟩, ⟨.polynomial 11, [73, 70, 72, 5, 52], ⟨157, true, (63979/500000)⟩⟩, ⟨.polynomial 12, [74, 64, 73, 65, 13], ⟨359, true, (149323/1000000)⟩⟩, ⟨.polynomial 14, [83, 6, 10, 77, 57], ⟨139, true, (143687/500000)⟩⟩, ⟨.polynomial 43, [11, 66, 21, 67, 50], ⟨259, true, (69487/500000)⟩⟩]
def state7 : List Endpoint := [⟨259, true, (69487/500000)⟩, ⟨139, true, (143687/500000)⟩, ⟨359, true, (149323/1000000)⟩, ⟨157, true, (63979/500000)⟩, ⟨347, true, (75129/500000)⟩, ⟨247, true, (39907/250000)⟩, ⟨389, true, (98563/500000)⟩, ⟨469, true, (174319/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 44, [11, 88, 9, 90, 77, 89, 29], ⟨56, true, (146861/1000000)⟩⟩, ⟨.polynomial 45, [12, 87, 74, 91, 79, 0, 56], ⟨46, true, (50839/500000)⟩⟩, ⟨.polynomial 46, [10, 92, 3, 0, 12, 90, 31], ⟨69, true, (70189/500000)⟩⟩, ⟨.polynomial 18, [82, 83, 11, 87, 13, 84, 57], ⟨246, true, (159097/1000000)⟩⟩, ⟨.polynomial 21, [75, 6, 73, 81, 12, 80, 60], ⟨179, true, (158161/1000000)⟩⟩, ⟨.polynomial 23, [81, 13, 72, 84, 7, 76, 58], ⟨379, true, (9969/62500)⟩⟩, ⟨.polynomial 47, [98, 77, 50, 10, 97, 80, 34], ⟨47, true, (126427/1000000)⟩⟩, ⟨.polynomial 48, [57, 10, 89, 83, 92, 81, 36], ⟨257, true, (121131/1000000)⟩⟩]
def state8 : List Endpoint := [⟨257, true, (121131/1000000)⟩, ⟨47, true, (126427/1000000)⟩, ⟨379, true, (9969/62500)⟩, ⟨179, true, (158161/1000000)⟩, ⟨246, true, (159097/1000000)⟩, ⟨69, true, (70189/500000)⟩, ⟨46, true, (50839/500000)⟩, ⟨56, true, (146861/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨257, true, (121131/1000000)⟩, ⟨47, true, (126427/1000000)⟩, ⟨379, true, (9969/62500)⟩, ⟨179, true, (158161/1000000)⟩, ⟨246, true, (159097/1000000)⟩, ⟨69, true, (70189/500000)⟩, ⟨46, true, (50839/500000)⟩, ⟨259, true, (69487/500000)⟩, ⟨139, true, (143687/500000)⟩, ⟨359, true, (149323/1000000)⟩, ⟨347, true, (75129/500000)⟩, ⟨247, true, (39907/250000)⟩, ⟨389, true, (98563/500000)⟩, ⟨469, true, (174319/500000)⟩, ⟨149, true, (171497/500000)⟩, ⟨129, true, (341897/1000000)⟩, ⟨38, true, (318637/1000000)⟩, ⟨239, true, (2413/12500)⟩, ⟨169, true, (155897/1000000)⟩, ⟨134, false, (138359/200000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 20, 22, 23, 34, 37, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 101, 102] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [53, 38, 14, 0, 15, 45, 29], ⟨157, true, (67791/500000)⟩⟩, ⟨.polynomial 24, [22, 19, 51, 52, 57, 14, 31], ⟨369, true, (88903/500000)⟩⟩, ⟨.polynomial 50, [23, 5, 55, 4, 58, 42, 21], ⟨279, true, (8611/50000)⟩⟩, ⟨.polynomial 26, [63, 8, 1], ⟨39, true, (25699/62500)⟩⟩, ⟨.polynomial 27, [15, 1, 44], ⟨249, true, (26553/62500)⟩⟩, ⟨.polynomial 30, [15, 7, 45], ⟨349, true, (201381/500000)⟩⟩, ⟨.polynomial 31, [51, 48, 5], ⟨145, true, (160791/500000)⟩⟩, ⟨.polynomial 32, [49, 47, 10], ⟨149, true, (344161/1000000)⟩⟩]
def state9 : List Endpoint := [⟨149, true, (344161/1000000)⟩, ⟨145, true, (160791/500000)⟩, ⟨349, true, (201381/500000)⟩, ⟨249, true, (26553/62500)⟩, ⟨39, true, (25699/62500)⟩, ⟨279, true, (8611/50000)⟩, ⟨369, true, (88903/500000)⟩, ⟨157, true, (67791/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 34, [1], ⟨134, false, (339209/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [46, 13, 15, 71, 67, 24, 1], ⟨169, true, (168321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [46, 61, 15, 72, 26, 64, 22], ⟨368, true, (29761/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [45, 0, 68, 71, 12, 21, 52], ⟨467, true, (111673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [44, 58, 64, 67, 7, 6, 4], ⟨469, true, (364683/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [45, 59, 65, 68, 20, 22, 52], ⟨569, true, (13509/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [45, 59, 14, 25, 29, 6, 53], ⟨179, true, (85319/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [42, 60, 62, 25, 32, 10, 22], ⟨279, true, (12267/62500)⟩⟩]
def state10 : List Endpoint := [⟨279, true, (12267/62500)⟩, ⟨179, true, (85319/500000)⟩, ⟨569, true, (13509/125000)⟩, ⟨469, true, (364683/1000000)⟩, ⟨467, true, (111673/1000000)⟩, ⟨368, true, (29761/200000)⟩, ⟨169, true, (168321/1000000)⟩, ⟨134, false, (339209/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [43, 61, 63, 26, 14, 3, 2], ⟨679, true, (163079/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [40, 2, 57, 59, 70, 12], ⟨247, true, (163579/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [41, 3, 58, 60, 68, 12], ⟨347, true, (76539/500000)⟩⟩, ⟨.polynomial 37, [79, 76, 8], ⟨38, true, (66961/200000)⟩⟩, ⟨.polynomial 38, [2, 4, 60], ⟨249, true, (452851/1000000)⟩⟩, ⟨.polynomial 39, [73, 72, 11], ⟨129, true, (354321/1000000)⟩⟩, ⟨.polynomial 1, [3, 69, 67], ⟨345, true, (169539/500000)⟩⟩, ⟨.polynomial 40, [4, 25, 63], ⟨349, true, (202791/500000)⟩⟩]
def state11 : List Endpoint := [⟨349, true, (202791/500000)⟩, ⟨345, true, (169539/500000)⟩, ⟨129, true, (354321/1000000)⟩, ⟨249, true, (452851/1000000)⟩, ⟨38, true, (66961/200000)⟩, ⟨347, true, (76539/500000)⟩, ⟨247, true, (163579/1000000)⟩, ⟨679, true, (163079/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 3, [66, 64, 9], ⟨149, true, (178319/500000)⟩⟩, ⟨.polynomial 41, [13, 65, 8], ⟨469, true, (45969/125000)⟩⟩, ⟨.polynomial 42, [6, 2, 22, 75, 61], ⟨389, true, (221973/1000000)⟩⟩, ⟨.polynomial 51, [48, 35, 83, 3, 18], ⟨239, true, (208437/1000000)⟩⟩, ⟨.polynomial 7, [81, 68, 7, 70, 51], ⟨247, true, (168603/1000000)⟩⟩, ⟨.polynomial 9, [79, 69, 5, 71, 52], ⟨347, true, (9599/62500)⟩⟩, ⟨.polynomial 14, [86, 5, 8, 80, 60], ⟨139, true, (74549/250000)⟩⟩, ⟨.polynomial 43, [9, 69, 15, 70, 53], ⟨259, true, (38523/250000)⟩⟩]
def state12 : List Endpoint := [⟨259, true, (38523/250000)⟩, ⟨139, true, (74549/250000)⟩, ⟨347, true, (9599/62500)⟩, ⟨247, true, (168603/1000000)⟩, ⟨239, true, (208437/1000000)⟩, ⟨389, true, (221973/1000000)⟩, ⟨469, true, (45969/125000)⟩, ⟨149, true, (178319/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨259, true, (38523/250000)⟩, ⟨139, true, (74549/250000)⟩, ⟨347, true, (9599/62500)⟩, ⟨247, true, (168603/1000000)⟩, ⟨239, true, (208437/1000000)⟩, ⟨389, true, (221973/1000000)⟩, ⟨469, true, (45969/125000)⟩, ⟨149, true, (178319/500000)⟩, ⟨349, true, (202791/500000)⟩, ⟨345, true, (169539/500000)⟩, ⟨129, true, (354321/1000000)⟩, ⟨38, true, (66961/200000)⟩, ⟨279, true, (12267/62500)⟩, ⟨169, true, (168321/1000000)⟩, ⟨134, false, (339209/500000)⟩, ⟨145, true, (160791/500000)⟩, ⟨157, true, (67791/500000)⟩, ⟨46, true, (50839/500000)⟩, ⟨359, true, (149323/1000000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 22, 23, 25, 31, 38, 41, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 44, [9, 57, 15, 58, 46, 17, 14], ⟨56, true, (39353/250000)⟩⟩, ⟨.polynomial 45, [10, 56, 43, 59, 48, 0, 26], ⟨46, true, (52287/500000)⟩⟩, ⟨.polynomial 46, [9, 60, 3, 0, 10, 59, 16], ⟨69, true, (37613/250000)⟩⟩, ⟨.polynomial 18, [51, 52, 10, 56, 11, 53, 27], ⟨246, true, (32687/200000)⟩⟩, ⟨.polynomial 23, [49, 11, 40, 52, 22, 44, 27], ⟨379, true, (161813/1000000)⟩⟩, ⟨.polynomial 48, [25, 21, 56, 50, 59, 48, 19], ⟨257, true, (7789/62500)⟩⟩, ⟨.polynomial 49, [57, 42, 13, 0, 16, 49, 34], ⟨157, true, (28043/200000)⟩⟩, ⟨.polynomial 24, [27, 20, 55, 56, 61, 13, 36], ⟨369, true, (185349/1000000)⟩⟩]
def state13 : List Endpoint := [⟨369, true, (185349/1000000)⟩, ⟨157, true, (28043/200000)⟩, ⟨257, true, (7789/62500)⟩, ⟨379, true, (161813/1000000)⟩, ⟨246, true, (32687/200000)⟩, ⟨69, true, (37613/250000)⟩, ⟨46, true, (52287/500000)⟩, ⟨56, true, (39353/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [66, 5, 0], ⟨39, true, (428801/1000000)⟩⟩, ⟨.polynomial 27, [12, 21, 47], ⟨249, true, (3663/8000)⟩⟩, ⟨.polynomial 30, [12, 5, 48], ⟨349, true, (408397/1000000)⟩⟩, ⟨.polynomial 31, [54, 51, 4], ⟨145, true, (65243/200000)⟩⟩, ⟨.polynomial 34, [0], ⟨134, false, (134757/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [48, 9, 11, 73, 69, 23, 20], ⟨169, true, (173243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [48, 63, 11, 74, 25, 66, 19], ⟨368, true, (77873/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [46, 59, 65, 68, 5, 4, 22], ⟨469, true, (18959/50000)⟩⟩]
def state14 : List Endpoint := [⟨469, true, (18959/50000)⟩, ⟨368, true, (77873/500000)⟩, ⟨169, true, (173243/1000000)⟩, ⟨134, false, (134757/200000)⟩, ⟨145, true, (65243/200000)⟩, ⟨349, true, (408397/1000000)⟩, ⟨249, true, (3663/8000)⟩, ⟨39, true, (428801/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [46, 59, 10, 19, 26, 23, 53], ⟨179, true, (87919/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [43, 60, 62, 19, 21, 7, 17], ⟨279, true, (26807/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [40, 1, 56, 58, 69, 8], ⟨247, true, (33901/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [41, 2, 57, 59, 67, 8], ⟨347, true, (154089/1000000)⟩⟩, ⟨.polynomial 37, [78, 75, 5], ⟨38, true, (170873/500000)⟩⟩, ⟨.polynomial 38, [2, 3, 59], ⟨249, true, (476961/1000000)⟩⟩, ⟨.polynomial 39, [72, 71, 8], ⟨129, true, (359243/1000000)⟩⟩, ⟨.polynomial 1, [3, 68, 66], ⟨345, true, (340089/1000000)⟩⟩]
def state15 : List Endpoint := [⟨345, true, (340089/1000000)⟩, ⟨129, true, (359243/1000000)⟩, ⟨249, true, (476961/1000000)⟩, ⟨38, true, (170873/500000)⟩, ⟨347, true, (154089/1000000)⟩, ⟨247, true, (33901/200000)⟩, ⟨279, true, (26807/125000)⟩, ⟨179, true, (87919/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [4, 19, 62], ⟨349, true, (204451/500000)⟩⟩, ⟨.polynomial 3, [65, 63, 8], ⟨149, true, (180919/500000)⟩⟩, ⟨.polynomial 42, [5, 1, 17, 73, 59], ⟨389, true, (229101/1000000)⟩⟩, ⟨.polynomial 51, [47, 28, 81, 2, 14], ⟨239, true, (26603/125000)⟩⟩, ⟨.polynomial 7, [79, 66, 6, 68, 50], ⟨247, true, (172929/1000000)⟩⟩, ⟨.polynomial 9, [77, 67, 4, 69, 51], ⟨347, true, (7709/50000)⟩⟩, ⟨.polynomial 14, [84, 4, 7, 78, 59], ⟨139, true, (151209/500000)⟩⟩, ⟨.polynomial 43, [8, 67, 13, 68, 52], ⟨259, true, (80279/500000)⟩⟩]
def state16 : List Endpoint := [⟨259, true, (80279/500000)⟩, ⟨139, true, (151209/500000)⟩, ⟨347, true, (7709/50000)⟩, ⟨247, true, (172929/1000000)⟩, ⟨239, true, (26603/125000)⟩, ⟨389, true, (229101/1000000)⟩, ⟨149, true, (180919/500000)⟩, ⟨349, true, (204451/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨259, true, (80279/500000)⟩, ⟨139, true, (151209/500000)⟩, ⟨347, true, (7709/50000)⟩, ⟨247, true, (172929/1000000)⟩, ⟨239, true, (26603/125000)⟩, ⟨389, true, (229101/1000000)⟩, ⟨149, true, (180919/500000)⟩, ⟨349, true, (204451/500000)⟩, ⟨345, true, (340089/1000000)⟩, ⟨129, true, (359243/1000000)⟩, ⟨38, true, (170873/500000)⟩, ⟨279, true, (26807/125000)⟩, ⟨469, true, (18959/50000)⟩, ⟨169, true, (173243/1000000)⟩, ⟨134, false, (134757/200000)⟩, ⟨145, true, (65243/200000)⟩, ⟨157, true, (28043/200000)⟩, ⟨46, true, (52287/500000)⟩, ⟨359, true, (149323/1000000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 16, 18, 19, 20, 25, 30, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [8, 57, 15, 58, 46, 17, 14], ⟨56, true, (16119/100000)⟩⟩, ⟨.polynomial 45, [9, 56, 43, 59, 48, 0, 26], ⟨46, true, (105423/1000000)⟩⟩, ⟨.polynomial 46, [8, 60, 3, 0, 9, 59, 16], ⟨69, true, (153699/1000000)⟩⟩, ⟨.polynomial 18, [51, 52, 9, 56, 10, 53, 27], ⟨246, true, (164583/1000000)⟩⟩, ⟨.polynomial 52, [19, 53, 41, 0, 45, 54, 26], ⟨256, true, (6547/62500)⟩⟩, ⟨.polynomial 23, [50, 11, 41, 53, 23, 45, 28], ⟨379, true, (162693/1000000)⟩⟩, ⟨.polynomial 48, [26, 22, 57, 51, 60, 49, 20], ⟨257, true, (126157/1000000)⟩⟩, ⟨.polynomial 49, [58, 43, 13, 0, 16, 50, 35], ⟨157, true, (142113/1000000)⟩⟩]
def state17 : List Endpoint := [⟨157, true, (142113/1000000)⟩, ⟨257, true, (126157/1000000)⟩, ⟨379, true, (162693/1000000)⟩, ⟨256, true, (6547/62500)⟩, ⟨246, true, (164583/1000000)⟩, ⟨69, true, (153699/1000000)⟩, ⟨46, true, (105423/1000000)⟩, ⟨56, true, (16119/100000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [28, 21, 56, 57, 62, 20, 37], ⟨369, true, (23697/125000)⟩⟩, ⟨.polynomial 26, [67, 6, 0], ⟨39, true, (17451/40000)⟩⟩, ⟨.polynomial 27, [13, 21, 48], ⟨249, true, (96077/200000)⟩⟩, ⟨.polynomial 29, [13, 56, 54], ⟨345, true, (17009/50000)⟩⟩, ⟨.polynomial 30, [14, 6, 50], ⟨349, true, (409873/1000000)⟩⟩, ⟨.polynomial 31, [56, 53, 5], ⟨145, true, (328113/1000000)⟩⟩, ⟨.polynomial 34, [0], ⟨134, false, (671887/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (32991/50000)⟩⟩]
def state18 : List Endpoint := [⟨135, false, (32991/50000)⟩, ⟨134, false, (671887/1000000)⟩, ⟨145, true, (328113/1000000)⟩, ⟨349, true, (409873/1000000)⟩, ⟨345, true, (17009/50000)⟩, ⟨249, true, (96077/200000)⟩, ⟨39, true, (17451/40000)⟩, ⟨369, true, (23697/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [51, 12, 14, 76, 72, 25, 22], ⟨169, true, (87569/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [51, 66, 14, 77, 27, 69, 22], ⟨368, true, (158127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [49, 62, 68, 71, 7, 5, 24], ⟨469, true, (193191/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [49, 62, 12, 22, 28, 25, 56], ⟨179, true, (89019/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [46, 63, 65, 22, 24, 9, 20], ⟨279, true, (55819/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [43, 1, 59, 61, 72, 10], ⟨247, true, (21693/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [44, 2, 60, 62, 70, 9], ⟨347, true, (77177/500000)⟩⟩, ⟨.polynomial 37, [81, 78, 5], ⟨38, true, (344127/1000000)⟩⟩]
def state19 : List Endpoint := [⟨38, true, (344127/1000000)⟩, ⟨347, true, (77177/500000)⟩, ⟨247, true, (21693/125000)⟩, ⟨279, true, (55819/250000)⟩, ⟨179, true, (89019/500000)⟩, ⟨469, true, (193191/500000)⟩, ⟨368, true, (158127/1000000)⟩, ⟨169, true, (87569/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 38, [2, 3, 62], ⟨249, true, (24491/50000)⟩⟩, ⟨.polynomial 39, [75, 74, 8], ⟨129, true, (180569/500000)⟩⟩, ⟨.polynomial 1, [3, 71, 69], ⟨345, true, (170177/500000)⟩⟩, ⟨.polynomial 40, [4, 21, 65], ⟨349, true, (410047/1000000)⟩⟩, ⟨.polynomial 3, [68, 66, 8], ⟨149, true, (182019/500000)⟩⟩, ⟨.polynomial 42, [5, 1, 19, 76, 62], ⟨389, true, (57933/250000)⟩⟩, ⟨.polynomial 51, [50, 31, 84, 2, 15], ⟨239, true, (107259/500000)⟩⟩, ⟨.polynomial 7, [82, 69, 6, 71, 53], ⟨247, true, (175237/1000000)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (175237/1000000)⟩, ⟨239, true, (107259/500000)⟩, ⟨389, true, (57933/250000)⟩, ⟨149, true, (182019/500000)⟩, ⟨349, true, (410047/1000000)⟩, ⟨345, true, (170177/500000)⟩, ⟨129, true, (180569/500000)⟩, ⟨249, true, (24491/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨247, true, (175237/1000000)⟩, ⟨239, true, (107259/500000)⟩, ⟨389, true, (57933/250000)⟩, ⟨149, true, (182019/500000)⟩, ⟨349, true, (410047/1000000)⟩, ⟨345, true, (170177/500000)⟩, ⟨129, true, (180569/500000)⟩, ⟨38, true, (344127/1000000)⟩, ⟨279, true, (55819/250000)⟩, ⟨469, true, (193191/500000)⟩, ⟨169, true, (87569/500000)⟩, ⟨135, false, (32991/50000)⟩, ⟨134, false, (671887/1000000)⟩, ⟨145, true, (328113/1000000)⟩, ⟨157, true, (142113/1000000)⟩, ⟨256, true, (6547/62500)⟩, ⟨46, true, (105423/1000000)⟩, ⟨359, true, (149323/1000000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 11, 13, 15, 16, 17, 18, 24, 27, 30, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 9, [47, 37, 4, 39, 21], ⟨347, true, (30877/200000)⟩⟩, ⟨.polynomial 14, [54, 4, 7, 48, 29], ⟨139, true, (152053/500000)⟩⟩, ⟨.polynomial 43, [8, 37, 10, 38, 22], ⟨259, true, (163557/1000000)⟩⟩, ⟨.polynomial 44, [8, 59, 16, 60, 48, 19, 15], ⟨56, true, (162509/1000000)⟩⟩, ⟨.polynomial 45, [9, 58, 45, 61, 50, 0, 28], ⟨46, true, (13213/125000)⟩⟩, ⟨.polynomial 46, [8, 62, 3, 0, 9, 61, 17], ⟨69, true, (154989/1000000)⟩⟩, ⟨.polynomial 53, [11, 55, 19, 58, 53, 21, 17], ⟨246, true, (82859/500000)⟩⟩, ⟨.polynomial 52, [20, 55, 43, 0, 47, 56, 28], ⟨256, true, (6581/62500)⟩⟩]
def state21 : List Endpoint := [⟨256, true, (6581/62500)⟩, ⟨246, true, (82859/500000)⟩, ⟨69, true, (154989/1000000)⟩, ⟨46, true, (13213/125000)⟩, ⟨56, true, (162509/1000000)⟩, ⟨259, true, (163557/1000000)⟩, ⟨139, true, (152053/500000)⟩, ⟨347, true, (30877/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 23, [52, 11, 43, 55, 25, 47, 30], ⟨379, true, (32613/200000)⟩⟩, ⟨.polynomial 48, [28, 23, 59, 53, 62, 51, 21], ⟨257, true, (126791/1000000)⟩⟩, ⟨.polynomial 49, [60, 45, 13, 0, 16, 52, 37], ⟨157, true, (8931/62500)⟩⟩, ⟨.polynomial 24, [30, 21, 58, 59, 64, 20, 39], ⟨369, true, (192103/1000000)⟩⟩, ⟨.polynomial 26, [69, 6, 0], ⟨39, true, (110023/250000)⟩⟩, ⟨.polynomial 27, [13, 21, 50], ⟨249, true, (491513/1000000)⟩⟩, ⟨.polynomial 29, [13, 58, 56], ⟨345, true, (68077/200000)⟩⟩, ⟨.polynomial 30, [14, 6, 52], ⟨349, true, (8209/20000)⟩⟩]
def state22 : List Endpoint := [⟨349, true, (8209/20000)⟩, ⟨345, true, (68077/200000)⟩, ⟨249, true, (491513/1000000)⟩, ⟨39, true, (110023/250000)⟩, ⟨369, true, (192103/1000000)⟩, ⟨157, true, (8931/62500)⟩, ⟨257, true, (126791/1000000)⟩, ⟨379, true, (32613/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [58, 55, 5], ⟨145, true, (5139/15625)⟩⟩, ⟨.polynomial 34, [0], ⟨134, false, (10486/15625)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (131923/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [53, 12, 14, 78, 74, 25, 22], ⟨169, true, (4397/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [53, 68, 14, 79, 27, 71, 22], ⟨368, true, (6359/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [51, 64, 70, 73, 7, 5, 24], ⟨469, true, (194829/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [51, 64, 12, 22, 28, 25, 58], ⟨179, true, (2796/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [48, 65, 67, 22, 24, 9, 20], ⟨279, true, (9097/40000)⟩⟩]
def state23 : List Endpoint := [⟨279, true, (9097/40000)⟩, ⟨179, true, (2796/15625)⟩, ⟨469, true, (194829/500000)⟩, ⟨368, true, (6359/40000)⟩, ⟨169, true, (4397/25000)⟩, ⟨135, false, (131923/200000)⟩, ⟨134, false, (10486/15625)⟩, ⟨145, true, (5139/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [45, 1, 61, 63, 74, 10], ⟨247, true, (8777/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [46, 2, 62, 64, 72, 9], ⟨347, true, (154457/1000000)⟩⟩, ⟨.polynomial 37, [83, 80, 5], ⟨38, true, (13799/40000)⟩⟩, ⟨.polynomial 38, [2, 3, 64], ⟨249, true, (99193/200000)⟩⟩, ⟨.polynomial 39, [77, 76, 8], ⟨129, true, (9047/25000)⟩⟩, ⟨.polynomial 1, [3, 73, 71], ⟨345, true, (340457/1000000)⟩⟩, ⟨.polynomial 40, [4, 21, 67], ⟨349, true, (205261/500000)⟩⟩, ⟨.polynomial 3, [70, 68, 8], ⟨149, true, (22809/62500)⟩⟩]
def state24 : List Endpoint := [⟨149, true, (22809/62500)⟩, ⟨349, true, (205261/500000)⟩, ⟨345, true, (340457/1000000)⟩, ⟨129, true, (9047/25000)⟩, ⟨249, true, (99193/200000)⟩, ⟨38, true, (13799/40000)⟩, ⟨347, true, (154457/1000000)⟩, ⟨247, true, (8777/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨149, true, (22809/62500)⟩, ⟨349, true, (205261/500000)⟩, ⟨345, true, (340457/1000000)⟩, ⟨129, true, (9047/25000)⟩, ⟨249, true, (99193/200000)⟩, ⟨38, true, (13799/40000)⟩, ⟨279, true, (9097/40000)⟩, ⟨469, true, (194829/500000)⟩, ⟨169, true, (4397/25000)⟩, ⟨135, false, (131923/200000)⟩, ⟨134, false, (10486/15625)⟩, ⟨145, true, (5139/15625)⟩, ⟨39, true, (110023/250000)⟩, ⟨157, true, (8931/62500)⟩, ⟨256, true, (6581/62500)⟩, ⟨46, true, (13213/125000)⟩, ⟨139, true, (152053/500000)⟩, ⟨359, true, (149323/1000000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 8, 10, 12, 13, 14, 15, 19, 21, 24, 27, 30, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 42, [5, 1, 12, 46, 32], ⟨389, true, (232837/1000000)⟩⟩, ⟨.polynomial 51, [20, 17, 54, 2, 11], ⟨239, true, (215213/1000000)⟩⟩, ⟨.polynomial 7, [52, 39, 6, 41, 23], ⟨247, true, (176339/1000000)⟩⟩, ⟨.polynomial 9, [50, 40, 4, 42, 24], ⟨347, true, (15447/100000)⟩⟩, ⟨.polynomial 14, [57, 4, 7, 51, 32], ⟨139, true, (152391/500000)⟩⟩, ⟨.polynomial 43, [8, 40, 11, 41, 25], ⟨259, true, (82463/500000)⟩⟩, ⟨.polynomial 44, [8, 62, 17, 63, 51, 21, 16], ⟨56, true, (2547/15625)⟩⟩, ⟨.polynomial 45, [9, 61, 48, 64, 53, 0, 31], ⟨46, true, (105811/1000000)⟩⟩]
def state25 : List Endpoint := [⟨46, true, (105811/1000000)⟩, ⟨56, true, (2547/15625)⟩, ⟨259, true, (82463/500000)⟩, ⟨139, true, (152391/500000)⟩, ⟨347, true, (15447/100000)⟩, ⟨247, true, (176339/1000000)⟩, ⟨239, true, (215213/1000000)⟩, ⟨389, true, (232837/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 46, [8, 65, 3, 0, 9, 64, 18], ⟨69, true, (38879/250000)⟩⟩, ⟨.polynomial 53, [11, 58, 20, 61, 56, 23, 18], ⟨246, true, (33253/200000)⟩⟩, ⟨.polynomial 52, [21, 58, 46, 0, 50, 59, 31], ⟨256, true, (21107/200000)⟩⟩, ⟨.polynomial 23, [55, 11, 46, 58, 28, 50, 33], ⟨379, true, (163219/1000000)⟩⟩, ⟨.polynomial 48, [31, 25, 62, 56, 65, 54, 22], ⟨257, true, (63527/500000)⟩⟩, ⟨.polynomial 49, [63, 48, 13, 0, 16, 55, 40], ⟨157, true, (8951/62500)⟩⟩, ⟨.polynomial 24, [33, 22, 61, 62, 67, 21, 42], ⟨369, true, (193239/1000000)⟩⟩, ⟨.polynomial 26, [72, 6, 0], ⟨39, true, (88351/200000)⟩⟩]
def state26 : List Endpoint := [⟨39, true, (88351/200000)⟩, ⟨369, true, (193239/1000000)⟩, ⟨157, true, (8951/62500)⟩, ⟨257, true, (63527/500000)⟩, ⟨379, true, (163219/1000000)⟩, ⟨256, true, (21107/200000)⟩, ⟨246, true, (33253/200000)⟩, ⟨69, true, (38879/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 27, [13, 22, 53], ⟨249, true, (124191/250000)⟩⟩, ⟨.polynomial 29, [13, 61, 59], ⟨345, true, (34047/100000)⟩⟩, ⟨.polynomial 30, [14, 6, 55], ⟨349, true, (410689/1000000)⟩⟩, ⟨.polynomial 31, [61, 58, 5], ⟨145, true, (5144/15625)⟩⟩, ⟨.polynomial 34, [0], ⟨134, false, (10481/15625)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (65953/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [56, 12, 14, 81, 77, 25, 22], ⟨169, true, (176177/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [56, 71, 14, 82, 28, 74, 22], ⟨368, true, (31861/200000)⟩⟩]
def state27 : List Endpoint := [⟨368, true, (31861/200000)⟩, ⟨169, true, (176177/1000000)⟩, ⟨135, false, (65953/100000)⟩, ⟨134, false, (10481/15625)⟩, ⟨145, true, (5144/15625)⟩, ⟨349, true, (410689/1000000)⟩, ⟨345, true, (34047/100000)⟩, ⟨249, true, (124191/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [54, 67, 73, 76, 7, 5, 24], ⟨469, true, (195553/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [54, 67, 12, 22, 28, 25, 61], ⟨179, true, (35863/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [51, 68, 70, 22, 24, 9, 20], ⟨279, true, (45867/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [48, 1, 64, 66, 77, 10], ⟨247, true, (176483/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [49, 2, 65, 67, 75, 9], ⟨347, true, (309/2000)⟩⟩, ⟨.polynomial 37, [86, 83, 5], ⟨38, true, (69061/200000)⟩⟩, ⟨.polynomial 38, [2, 3, 67], ⟨249, true, (249409/500000)⟩⟩, ⟨.polynomial 39, [80, 79, 8], ⟨129, true, (362177/1000000)⟩⟩]
def state28 : List Endpoint := [⟨129, true, (362177/1000000)⟩, ⟨249, true, (249409/500000)⟩, ⟨38, true, (69061/200000)⟩, ⟨347, true, (309/2000)⟩, ⟨247, true, (176483/1000000)⟩, ⟨279, true, (45867/200000)⟩, ⟨179, true, (35863/200000)⟩, ⟨469, true, (195553/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨129, true, (362177/1000000)⟩, ⟨249, true, (249409/500000)⟩, ⟨38, true, (69061/200000)⟩, ⟨347, true, (309/2000)⟩, ⟨279, true, (45867/200000)⟩, ⟨179, true, (35863/200000)⟩, ⟨469, true, (195553/500000)⟩, ⟨169, true, (176177/1000000)⟩, ⟨135, false, (65953/100000)⟩, ⟨134, false, (10481/15625)⟩, ⟨145, true, (5144/15625)⟩, ⟨39, true, (88351/200000)⟩, ⟨157, true, (8951/62500)⟩, ⟨379, true, (163219/1000000)⟩, ⟨256, true, (21107/200000)⟩, ⟨46, true, (105811/1000000)⟩, ⟨139, true, (152391/500000)⟩, ⟨359, true, (149323/1000000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 16, 18, 20, 21, 24, 27, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 1, [3, 44, 42], ⟨345, true, (681/2000)⟩⟩, ⟨.polynomial 40, [4, 14, 38], ⟨349, true, (410719/1000000)⟩⟩, ⟨.polynomial 3, [41, 39, 7], ⟨149, true, (73063/200000)⟩⟩, ⟨.polynomial 42, [5, 1, 14, 49, 35], ⟨389, true, (116647/500000)⟩⟩, ⟨.polynomial 51, [23, 20, 57, 2, 13], ⟨239, true, (215497/1000000)⟩⟩, ⟨.polynomial 7, [55, 42, 6, 44, 26], ⟨247, true, (176851/1000000)⟩⟩, ⟨.polynomial 9, [53, 43, 4, 45, 27], ⟨347, true, (77253/500000)⟩⟩, ⟨.polynomial 14, [60, 4, 7, 54, 35], ⟨139, true, (61011/200000)⟩⟩]
def state29 : List Endpoint := [⟨139, true, (61011/200000)⟩, ⟨347, true, (77253/500000)⟩, ⟨247, true, (176851/1000000)⟩, ⟨239, true, (215497/1000000)⟩, ⟨389, true, (116647/500000)⟩, ⟨149, true, (73063/200000)⟩, ⟨349, true, (410719/1000000)⟩, ⟨345, true, (681/2000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 43, [8, 43, 12, 44, 28], ⟨259, true, (20693/125000)⟩⟩, ⟨.polynomial 44, [8, 65, 19, 66, 54, 24, 18], ⟨56, true, (163207/1000000)⟩⟩, ⟨.polynomial 45, [9, 64, 51, 67, 56, 0, 34], ⟨46, true, (52927/500000)⟩⟩, ⟨.polynomial 46, [8, 68, 3, 0, 9, 67, 20], ⟨69, true, (155731/1000000)⟩⟩, ⟨.polynomial 53, [11, 61, 22, 64, 59, 26, 20], ⟨246, true, (166501/1000000)⟩⟩, ⟨.polynomial 52, [23, 61, 49, 0, 53, 62, 34], ⟨256, true, (52817/500000)⟩⟩, ⟨.polynomial 23, [58, 11, 49, 61, 31, 53, 36], ⟨379, true, (163281/1000000)⟩⟩, ⟨.polynomial 48, [34, 27, 65, 59, 68, 57, 24], ⟨257, true, (63581/500000)⟩⟩]
def state30 : List Endpoint := [⟨257, true, (63581/500000)⟩, ⟨379, true, (163281/1000000)⟩, ⟨256, true, (52817/500000)⟩, ⟨246, true, (166501/1000000)⟩, ⟨69, true, (155731/1000000)⟩, ⟨46, true, (52927/500000)⟩, ⟨56, true, (163207/1000000)⟩, ⟨259, true, (20693/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 49, [66, 51, 13, 0, 16, 58, 43], ⟨157, true, (71673/500000)⟩⟩, ⟨.polynomial 24, [36, 24, 64, 65, 70, 23, 45], ⟨369, true, (96869/500000)⟩⟩, ⟨.polynomial 26, [75, 6, 0], ⟨39, true, (442469/1000000)⟩⟩, ⟨.polynomial 27, [13, 23, 56], ⟨249, true, (249593/500000)⟩⟩, ⟨.polynomial 29, [13, 64, 62], ⟨345, true, (170253/500000)⟩⟩, ⟨.polynomial 30, [14, 6, 58], ⟨349, true, (410787/1000000)⟩⟩, ⟨.polynomial 31, [64, 61, 5], ⟨145, true, (164673/500000)⟩⟩, ⟨.polynomial 34, [0], ⟨134, false, (335327/500000)⟩⟩]
def state31 : List Endpoint := [⟨134, false, (335327/500000)⟩, ⟨145, true, (164673/500000)⟩, ⟨349, true, (410787/1000000)⟩, ⟨345, true, (170253/500000)⟩, ⟨249, true, (249593/500000)⟩, ⟨39, true, (442469/1000000)⟩, ⟨369, true, (96869/500000)⟩, ⟨157, true, (71673/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 35, [3], ⟨135, false, (329747/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [59, 12, 14, 84, 80, 25, 22], ⟨169, true, (176297/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [59, 74, 14, 85, 28, 77, 22], ⟨368, true, (79719/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [57, 70, 76, 79, 7, 5, 24], ⟨469, true, (391739/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [57, 70, 12, 22, 28, 25, 64], ⟨179, true, (89733/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [54, 71, 73, 22, 24, 9, 20], ⟨279, true, (230201/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [51, 1, 67, 69, 80, 10], ⟨247, true, (176917/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [52, 2, 68, 70, 78, 9], ⟨347, true, (77259/500000)⟩⟩]
def state32 : List Endpoint := [⟨347, true, (77259/500000)⟩, ⟨247, true, (176917/1000000)⟩, ⟨279, true, (230201/1000000)⟩, ⟨179, true, (89733/500000)⟩, ⟨469, true, (391739/1000000)⟩, ⟨368, true, (79719/500000)⟩, ⟨169, true, (176297/1000000)⟩, ⟨135, false, (329747/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨347, true, (77259/500000)⟩, ⟨247, true, (176917/1000000)⟩, ⟨279, true, (230201/1000000)⟩, ⟨179, true, (89733/500000)⟩, ⟨469, true, (391739/1000000)⟩, ⟨368, true, (79719/500000)⟩, ⟨169, true, (176297/1000000)⟩, ⟨135, false, (329747/500000)⟩, ⟨134, false, (335327/500000)⟩, ⟨145, true, (164673/500000)⟩, ⟨39, true, (442469/1000000)⟩, ⟨157, true, (71673/500000)⟩, ⟨379, true, (163281/1000000)⟩, ⟨256, true, (52817/500000)⟩, ⟨46, true, (52927/500000)⟩, ⟨139, true, (61011/200000)⟩, ⟨359, true, (149323/1000000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 17, 18, 21, 24, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 37, [56, 53, 5], ⟨38, true, (172719/500000)⟩⟩, ⟨.polynomial 38, [2, 3, 37], ⟨249, true, (250059/500000)⟩⟩, ⟨.polynomial 39, [50, 49, 8], ⟨129, true, (362297/1000000)⟩⟩, ⟨.polynomial 1, [3, 46, 44], ⟨345, true, (170259/500000)⟩⟩, ⟨.polynomial 40, [4, 16, 40], ⟨349, true, (410799/1000000)⟩⟩, ⟨.polynomial 3, [43, 41, 8], ⟨149, true, (182733/500000)⟩⟩, ⟨.polynomial 42, [5, 1, 16, 51, 37], ⟨389, true, (233483/1000000)⟩⟩, ⟨.polynomial 51, [25, 22, 59, 2, 15], ⟨239, true, (53903/250000)⟩⟩]
def state33 : List Endpoint := [⟨239, true, (53903/250000)⟩, ⟨389, true, (233483/1000000)⟩, ⟨149, true, (182733/500000)⟩, ⟨349, true, (410799/1000000)⟩, ⟨345, true, (170259/500000)⟩, ⟨129, true, (362297/1000000)⟩, ⟨249, true, (250059/500000)⟩, ⟨38, true, (172719/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 7, [57, 44, 6, 46, 28], ⟨247, true, (44271/250000)⟩⟩, ⟨.polynomial 9, [55, 45, 4, 47, 29], ⟨347, true, (3863/25000)⟩⟩, ⟨.polynomial 14, [62, 4, 7, 56, 37], ⟨139, true, (152583/500000)⟩⟩, ⟨.polynomial 43, [8, 45, 13, 46, 30], ⟨259, true, (165819/1000000)⟩⟩, ⟨.polynomial 44, [8, 67, 21, 68, 56, 26, 20], ⟨56, true, (20411/125000)⟩⟩, ⟨.polynomial 45, [9, 66, 53, 69, 58, 0, 36], ⟨46, true, (6617/62500)⟩⟩, ⟨.polynomial 46, [8, 70, 3, 0, 9, 69, 22], ⟨69, true, (155819/1000000)⟩⟩, ⟨.polynomial 53, [11, 63, 24, 66, 61, 28, 22], ⟨246, true, (166599/1000000)⟩⟩]
def state34 : List Endpoint := [⟨246, true, (166599/1000000)⟩, ⟨69, true, (155819/1000000)⟩, ⟨46, true, (6617/62500)⟩, ⟨56, true, (20411/125000)⟩, ⟨259, true, (165819/1000000)⟩, ⟨139, true, (152583/500000)⟩, ⟨347, true, (3863/25000)⟩, ⟨247, true, (44271/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 52, [25, 63, 51, 0, 55, 64, 36], ⟨256, true, (4227/40000)⟩⟩, ⟨.polynomial 23, [60, 11, 51, 63, 33, 55, 38], ⟨379, true, (163307/1000000)⟩⟩, ⟨.polynomial 48, [36, 29, 67, 61, 70, 59, 26], ⟨257, true, (25441/200000)⟩⟩, ⟨.polynomial 49, [68, 53, 13, 0, 16, 60, 45], ⟨157, true, (143399/1000000)⟩⟩, ⟨.polynomial 24, [38, 26, 66, 67, 72, 24, 47], ⟨369, true, (38791/200000)⟩⟩, ⟨.polynomial 26, [77, 6, 0], ⟨39, true, (221387/500000)⟩⟩, ⟨.polynomial 27, [13, 24, 58], ⟨249, true, (100057/200000)⟩⟩, ⟨.polynomial 29, [13, 66, 64], ⟨345, true, (8513/25000)⟩⟩]
def state35 : List Endpoint := [⟨345, true, (8513/25000)⟩, ⟨249, true, (100057/200000)⟩, ⟨39, true, (221387/500000)⟩, ⟨369, true, (38791/200000)⟩, ⟨157, true, (143399/1000000)⟩, ⟨257, true, (25441/200000)⟩, ⟨379, true, (163307/1000000)⟩, ⟨256, true, (4227/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 30, [14, 6, 60], ⟨349, true, (410827/1000000)⟩⟩, ⟨.polynomial 31, [66, 63, 5], ⟨145, true, (329399/1000000)⟩⟩, ⟨.polynomial 34, [0], ⟨134, false, (670601/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (16487/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [61, 12, 14, 86, 82, 25, 22], ⟨169, true, (88173/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [61, 76, 14, 87, 28, 79, 22], ⟨368, true, (159493/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [59, 72, 78, 81, 7, 5, 24], ⟨469, true, (392013/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [59, 72, 12, 22, 28, 25, 66], ⟨179, true, (179527/1000000)⟩⟩]
def state36 : List Endpoint := [⟨179, true, (179527/1000000)⟩, ⟨469, true, (392013/1000000)⟩, ⟨368, true, (159493/1000000)⟩, ⟨169, true, (88173/500000)⟩, ⟨135, false, (16487/25000)⟩, ⟨134, false, (670601/1000000)⟩, ⟨145, true, (329399/1000000)⟩, ⟨349, true, (410827/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨179, true, (179527/1000000)⟩, ⟨469, true, (392013/1000000)⟩, ⟨368, true, (159493/1000000)⟩, ⟨169, true, (88173/500000)⟩, ⟨135, false, (16487/25000)⟩, ⟨134, false, (670601/1000000)⟩, ⟨145, true, (329399/1000000)⟩, ⟨349, true, (410827/1000000)⟩, ⟨249, true, (100057/200000)⟩, ⟨39, true, (221387/500000)⟩, ⟨157, true, (143399/1000000)⟩, ⟨379, true, (163307/1000000)⟩, ⟨256, true, (4227/40000)⟩, ⟨46, true, (6617/62500)⟩, ⟨259, true, (165819/1000000)⟩, ⟨347, true, (3863/25000)⟩, ⟨239, true, (53903/250000)⟩, ⟨359, true, (149323/1000000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 18, 20, 22, 24, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [24, 40, 41, 15, 16, 8, 14], ⟨279, true, (57647/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [21, 1, 36, 38, 48, 9], ⟨247, true, (88557/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [22, 2, 37, 39, 46, 9], ⟨347, true, (6181/40000)⟩⟩, ⟨.polynomial 37, [57, 54, 5], ⟨38, true, (345493/1000000)⟩⟩, ⟨.polynomial 38, [2, 3, 39], ⟨249, true, (250351/500000)⟩⟩, ⟨.polynomial 39, [51, 50, 8], ⟨129, true, (181173/500000)⟩⟩, ⟨.polynomial 1, [3, 47, 46], ⟨345, true, (13621/40000)⟩⟩, ⟨.polynomial 40, [4, 18, 42], ⟨349, true, (25677/62500)⟩⟩]
def state37 : List Endpoint := [⟨349, true, (25677/62500)⟩, ⟨345, true, (13621/40000)⟩, ⟨129, true, (181173/500000)⟩, ⟨249, true, (250351/500000)⟩, ⟨38, true, (345493/1000000)⟩, ⟨347, true, (6181/40000)⟩, ⟨247, true, (88557/500000)⟩, ⟨279, true, (57647/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 3, [45, 43, 8], ⟨149, true, (365527/1000000)⟩⟩, ⟨.polynomial 42, [5, 1, 18, 52, 39], ⟨389, true, (233563/1000000)⟩⟩, ⟨.polynomial 7, [57, 45, 5, 47, 30], ⟨247, true, (177189/1000000)⟩⟩, ⟨.polynomial 9, [55, 46, 3, 48, 31], ⟨347, true, (77263/500000)⟩⟩, ⟨.polynomial 54, [67, 3, 64, 56, 34], ⟨14, true, (208501/1000000)⟩⟩, ⟨.polynomial 14, [63, 4, 7, 57, 40], ⟨139, true, (305211/1000000)⟩⟩, ⟨.polynomial 44, [7, 67, 20, 68, 56, 27, 19], ⟨56, true, (163321/1000000)⟩⟩, ⟨.polynomial 45, [8, 66, 54, 69, 58, 0, 38], ⟨46, true, (105879/1000000)⟩⟩]
def state38 : List Endpoint := [⟨46, true, (105879/1000000)⟩, ⟨56, true, (163321/1000000)⟩, ⟨139, true, (305211/1000000)⟩, ⟨14, true, (208501/1000000)⟩, ⟨347, true, (77263/500000)⟩, ⟨247, true, (177189/1000000)⟩, ⟨389, true, (233563/1000000)⟩, ⟨149, true, (365527/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 46, [7, 70, 2, 0, 8, 69, 21], ⟨69, true, (31171/200000)⟩⟩, ⟨.polynomial 53, [10, 63, 23, 66, 61, 29, 21], ⟨246, true, (166639/1000000)⟩⟩, ⟨.polynomial 52, [24, 63, 52, 0, 56, 64, 38], ⟨256, true, (26423/250000)⟩⟩, ⟨.polynomial 55, [15, 10, 9, 6, 28, 37, 24], ⟨89, true, (176081/500000)⟩⟩, ⟨.polynomial 23, [61, 11, 53, 64, 37, 57, 41], ⟨379, true, (163317/1000000)⟩⟩, ⟨.polynomial 48, [40, 31, 68, 62, 71, 61, 26], ⟨257, true, (127223/1000000)⟩⟩, ⟨.polynomial 49, [69, 55, 13, 0, 16, 62, 48], ⟨157, true, (143421/1000000)⟩⟩, ⟨.polynomial 24, [42, 26, 67, 68, 73, 24, 50], ⟨369, true, (3032/15625)⟩⟩]
def state39 : List Endpoint := [⟨369, true, (3032/15625)⟩, ⟨157, true, (143421/1000000)⟩, ⟨257, true, (127223/1000000)⟩, ⟨379, true, (163317/1000000)⟩, ⟨89, true, (176081/500000)⟩, ⟨256, true, (26423/250000)⟩, ⟨246, true, (166639/1000000)⟩, ⟨69, true, (31171/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 26, [78, 7, 0], ⟨39, true, (442903/1000000)⟩⟩, ⟨.polynomial 29, [13, 66, 65], ⟨345, true, (170263/500000)⟩⟩, ⟨.polynomial 30, [14, 5, 61], ⟨349, true, (410843/1000000)⟩⟩, ⟨.polynomial 31, [67, 64, 4], ⟨145, true, (329421/1000000)⟩⟩, ⟨.polynomial 34, [0], ⟨134, false, (670579/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (329737/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [62, 12, 14, 86, 82, 24, 21], ⟨169, true, (35273/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [62, 76, 14, 87, 27, 79, 21], ⟨368, true, (39879/250000)⟩⟩]
def state40 : List Endpoint := [⟨368, true, (39879/250000)⟩, ⟨169, true, (35273/200000)⟩, ⟨135, false, (329737/500000)⟩, ⟨134, false, (670579/1000000)⟩, ⟨145, true, (329421/1000000)⟩, ⟨349, true, (410843/1000000)⟩, ⟨345, true, (170263/500000)⟩, ⟨39, true, (442903/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨368, true, (39879/250000)⟩, ⟨169, true, (35273/200000)⟩, ⟨135, false, (329737/500000)⟩, ⟨134, false, (670579/1000000)⟩, ⟨145, true, (329421/1000000)⟩, ⟨349, true, (410843/1000000)⟩, ⟨39, true, (442903/1000000)⟩, ⟨157, true, (143421/1000000)⟩, ⟨257, true, (127223/1000000)⟩, ⟨379, true, (163317/1000000)⟩, ⟨89, true, (176081/500000)⟩, ⟨256, true, (26423/250000)⟩, ⟨46, true, (105879/1000000)⟩, ⟨247, true, (177189/1000000)⟩, ⟨149, true, (365527/1000000)⟩, ⟨129, true, (181173/500000)⟩, ⟨234, true, (19661/200000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 16, 21, 23, 26, 51, 52, 54, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [23, 34, 8, 13, 15, 14, 28], ⟨179, true, (5611/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [21, 2, 40, 41, 17, 39, 6], ⟨346, true, (103383/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [19, 1, 31, 33, 40, 7], ⟨347, true, (4829/31250)⟩⟩, ⟨.polynomial 56, [50, 15, 1], ⟨34, true, (81129/200000)⟩⟩, ⟨.polynomial 37, [51, 48, 4], ⟨38, true, (86379/250000)⟩⟩, ⟨.polynomial 39, [45, 44, 6], ⟨129, true, (72473/200000)⟩⟩, ⟨.polynomial 1, [3, 41, 40], ⟨345, true, (21283/62500)⟩⟩, ⟨.polynomial 40, [4, 16, 36], ⟨349, true, (82169/200000)⟩⟩]
def state41 : List Endpoint := [⟨349, true, (82169/200000)⟩, ⟨345, true, (21283/62500)⟩, ⟨129, true, (72473/200000)⟩, ⟨38, true, (86379/250000)⟩, ⟨34, true, (81129/200000)⟩, ⟨347, true, (4829/31250)⟩, ⟨346, true, (103383/500000)⟩, ⟨179, true, (5611/31250)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 3, [39, 37, 7], ⟨149, true, (22847/62500)⟩⟩, ⟨.polynomial 42, [4, 1, 15, 46, 34], ⟨389, true, (58399/250000)⟩⟩, ⟨.polynomial 54, [58, 1, 55, 48, 28], ⟨14, true, (208511/1000000)⟩⟩, ⟨.polynomial 14, [54, 2, 5, 49, 33], ⟨139, true, (305229/1000000)⟩⟩, ⟨.polynomial 44, [5, 58, 16, 59, 48, 24, 15], ⟨56, true, (81667/500000)⟩⟩, ⟨.polynomial 45, [6, 57, 46, 60, 50, 0, 32], ⟨46, true, (52941/500000)⟩⟩, ⟨.polynomial 46, [5, 61, 2, 0, 6, 60, 17], ⟨69, true, (15587/100000)⟩⟩, ⟨.polynomial 57, [10, 54, 5, 64, 25, 57, 39], ⟨268, true, (106377/1000000)⟩⟩]
def state42 : List Endpoint := [⟨268, true, (106377/1000000)⟩, ⟨69, true, (15587/100000)⟩, ⟨46, true, (52941/500000)⟩, ⟨56, true, (81667/500000)⟩, ⟨139, true, (305229/1000000)⟩, ⟨14, true, (208511/1000000)⟩, ⟨389, true, (58399/250000)⟩, ⟨149, true, (22847/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 53, [9, 56, 20, 58, 54, 27, 18], ⟨246, true, (33331/200000)⟩⟩, ⟨.polynomial 52, [21, 56, 45, 0, 49, 57, 34], ⟨256, true, (105699/1000000)⟩⟩, ⟨.polynomial 58, [14, 25, 7, 53, 66, 52, 21], ⟨57, true, (2412/15625)⟩⟩, ⟨.polynomial 48, [35, 26, 60, 54, 62, 53, 22], ⟨257, true, (12723/100000)⟩⟩, ⟨.polynomial 49, [61, 47, 11, 0, 14, 54, 41], ⟨157, true, (143429/1000000)⟩⟩, ⟨.polynomial 59, [70, 65, 5], ⟨28, true, (292377/1000000)⟩⟩, ⟨.polynomial 60, [71, 7, 61], ⟨29, true, (34187/100000)⟩⟩, ⟨.polynomial 31, [57, 54, 2], ⟨145, true, (329429/1000000)⟩⟩]
def state43 : List Endpoint := [⟨145, true, (329429/1000000)⟩, ⟨29, true, (34187/100000)⟩, ⟨28, true, (292377/1000000)⟩, ⟨157, true, (143429/1000000)⟩, ⟨257, true, (12723/100000)⟩, ⟨57, true, (2412/15625)⟩, ⟨256, true, (105699/1000000)⟩, ⟨246, true, (33331/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨145, true, (329429/1000000)⟩, ⟨29, true, (34187/100000)⟩, ⟨28, true, (292377/1000000)⟩, ⟨257, true, (12723/100000)⟩, ⟨57, true, (2412/15625)⟩, ⟨256, true, (105699/1000000)⟩, ⟨69, true, (15587/100000)⟩, ⟨149, true, (22847/62500)⟩, ⟨345, true, (21283/62500)⟩, ⟨129, true, (72473/200000)⟩, ⟨38, true, (86379/250000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 4, 5, 6, 9, 15, 17, 18, 19, 50, 51, 52, 53, 54, 55, 59, 61, 63, 64, 66, 67, 68, 71, 73, 74] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 34, [0], ⟨134, false, (670571/1000000)⟩⟩, ⟨.polynomial 35, [9], ⟨135, false, (41217/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [13, 21, 8, 27, 6, 5, 14], ⟨567, true, (113093/1000000)⟩⟩]
def state44 : List Endpoint := [⟨567, true, (113093/1000000)⟩, ⟨135, false, (41217/62500)⟩, ⟨134, false, (670571/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-34187/100000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-86379/250000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-72473/200000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [((41217/62500),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((670571/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((41217/62500),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-22847/62500),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-113093/1000000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-105699/1000000),[])]
def factor17 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6]), (-1,[1])]
def factor24 : Polynomial := [(1,[7]), (-1,[0])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor27 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-292377/1000000),[])]
def factor30 : Polynomial := [(1,[5]),(-1,[3])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (34187/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((34187/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (86379/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((86379/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (72473/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((72473/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨345, true, (21283/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((21283/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (670571/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((670571/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (41217/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((41217/62500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (22847/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((22847/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (113093/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((113093/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (105699/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((105699/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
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
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (292377/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((292377/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((103979/500000),(95053/250000)), ((319071/1000000),(374173/1000000)), ((12269/20000),(144649/200000)), ((155811/250000),(65969/100000)), ((601509/1000000),(689483/1000000)), ((155811/250000),(88021/125000)), ((13419/50000),(306187/1000000)), ((100967/500000),(313873/1000000)), ((689481/1000000),(142943/200000)), ((667171/1000000),(136579/200000)), ((915723/1000000),1), ((323653/1000000),(419101/1000000)), ((70933/200000),(442639/1000000)), ((194469/200000),1)]

def box0 : Box := [((64211/500000),(41603/100000)), ((175369/1000000),(529207/1000000)), ((26679/50000),(208881/250000)), ((120817/250000),(212327/250000)), ((108279/250000),(212327/250000)), ((8556/15625),(435799/500000)), ((2688/15625),(142783/250000)), ((141667/1000000),(41603/100000)), ((383367/1000000),(220/251)), ((540111/1000000),(220/251)), ((798979/1000000),1), ((283877/1000000),(31657/55000)), ((224519/1000000),(31657/55000)), ((180589/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(64211/500000)⟩, ⟨1,1,true,(175369/1000000)⟩, ⟨2,11,true,(283877/1000000)⟩, ⟨3,1,false,(529207/1000000)⟩, ⟨4,12,true,(224519/1000000)⟩, ⟨5,2,false,(208881/250000)⟩, ⟨5,3,true,(120817/250000)⟩, ⟨5,10,true,(798979/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((64211/500000),(41603/100000)), ((175369/1000000),(529207/1000000)), ((26679/50000),(208881/250000)), ((120817/250000),(778079/1000000)), ((108279/250000),(152697/200000)), ((8556/15625),(103431/125000)), ((2688/15625),(142783/250000)), ((141667/1000000),(41603/100000)), ((383367/1000000),(220/251)), ((540111/1000000),(53339/62500)), ((798979/1000000),1), ((283877/1000000),(31657/55000)), ((224519/1000000),(278961/500000)), ((219029/250000),1)]
def cutGroup1 : List Cut := [⟨6,4,false,(397041/500000)⟩, ⟨7,3,false,(778079/1000000)⟩, ⟨8,4,false,(152697/200000)⟩, ⟨9,5,false,(419737/500000)⟩, ⟨9,13,true,(219029/250000)⟩, ⟨10,5,false,(103431/125000)⟩, ⟨10,12,false,(278961/500000)⟩, ⟨11,9,false,(53339/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((64211/500000),(41603/100000)), ((175369/1000000),(529207/1000000)), ((26679/50000),(208881/250000)), ((120817/250000),(778079/1000000)), ((108279/250000),(152697/200000)), ((8556/15625),(103431/125000)), ((99993/500000),(4481/10000)), ((29003/200000),(103539/250000)), ((540841/1000000),(220/251)), ((584211/1000000),(53339/62500)), ((798979/1000000),1), ((283877/1000000),(31657/55000)), ((224519/1000000),(278961/500000)), ((219029/250000),1)]
def cutGroup2 : List Cut := [⟨12,8,true,(421169/1000000)⟩, ⟨13,9,true,(584211/1000000)⟩, ⟨14,7,true,(29003/200000)⟩, ⟨15,7,false,(103539/250000)⟩, ⟨16,6,false,(65067/125000)⟩, ⟨17,6,true,(99993/500000)⟩, ⟨18,6,false,(4481/10000)⟩, ⟨19,8,true,(540841/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((35219/250000),(103539/250000)), ((175369/1000000),(4481/10000)), ((572489/1000000),(405909/500000)), ((120817/250000),(152697/200000)), ((120817/250000),(152697/200000)), ((8556/15625),(103431/125000)), ((99993/500000),(4481/10000)), ((29003/200000),(103539/250000)), ((540841/1000000),(220/251)), ((584211/1000000),(202399/250000)), ((798979/1000000),1), ((283877/1000000),(31657/55000)), ((224519/1000000),(278961/500000)), ((219029/250000),1)]
def cutGroup3 : List Cut := [⟨20,9,false,(202399/250000)⟩, ⟨21,0,true,(35219/250000)⟩, ⟨22,2,false,(405909/500000)⟩, ⟨23,1,false,(4481/10000)⟩, ⟨24,0,false,(103539/250000)⟩, ⟨25,3,false,(152697/200000)⟩, ⟨25,4,true,(120817/250000)⟩, ⟨26,2,true,(572489/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((146123/1000000),(103539/250000)), ((94567/500000),(4481/10000)), ((572489/1000000),(400901/500000)), ((127949/250000),(152697/200000)), ((120817/250000),(152697/200000)), ((583511/1000000),(103431/125000)), ((99993/500000),(4481/10000)), ((29003/200000),(103539/250000)), ((540841/1000000),(220/251)), ((584211/1000000),(202399/250000)), ((859067/1000000),1), ((147129/500000),(31657/55000)), ((30117/100000),(278961/500000)), ((219029/250000),1)]
def cutGroup4 : List Cut := [⟨26,5,true,(583511/1000000)⟩, ⟨0,0,true,(146123/1000000)⟩, ⟨1,1,true,(94567/500000)⟩, ⟨2,11,true,(147129/500000)⟩, ⟨4,12,true,(30117/100000)⟩, ⟨5,2,false,(400901/500000)⟩, ⟨5,3,true,(127949/250000)⟩, ⟨5,10,true,(859067/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((146123/1000000),(103539/250000)), ((94567/500000),(4481/10000)), ((572489/1000000),(400901/500000)), ((127949/250000),(22987/31250)), ((104893/200000),(360779/500000)), ((583511/1000000),(97347/125000)), ((99993/500000),(4481/10000)), ((29003/200000),(103539/250000)), ((540841/1000000),(220/251)), ((584211/1000000),(202399/250000)), ((859067/1000000),1), ((147129/500000),(545947/1000000)), ((30117/100000),(278961/500000)), ((909051/1000000),1)]
def cutGroup5 : List Cut := [⟨5,11,false,(545947/1000000)⟩, ⟨6,4,false,(371223/500000)⟩, ⟨7,3,false,(22987/31250)⟩, ⟨8,4,false,(360779/500000)⟩, ⟨9,5,false,(789241/1000000)⟩, ⟨9,13,true,(909051/1000000)⟩, ⟨10,4,true,(104893/200000)⟩, ⟨10,5,false,(97347/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((146123/1000000),(103539/250000)), ((94567/500000),(4481/10000)), ((572489/1000000),(400901/500000)), ((127949/250000),(22987/31250)), ((104893/200000),(360779/500000)), ((583511/1000000),(97347/125000)), ((99993/500000),(223187/500000)), ((5639/31250),(95053/250000)), ((540841/1000000),(812907/1000000)), ((618213/1000000),(798539/1000000)), ((859067/1000000),1), ((147129/500000),(545947/1000000)), ((30117/100000),(498263/1000000)), ((909051/1000000),1)]
def cutGroup6 : List Cut := [⟨10,12,false,(498263/1000000)⟩, ⟨27,7,true,(30359/200000)⟩, ⟨28,8,false,(812907/1000000)⟩, ⟨11,9,false,(798539/1000000)⟩, ⟨13,9,true,(618213/1000000)⟩, ⟨14,7,true,(5639/31250)⟩, ⟨15,7,false,(95053/250000)⟩, ⟨16,6,false,(223187/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((151833/1000000),(103539/250000)), ((23661/125000),(4481/10000)), ((572489/1000000),(98659/125000)), ((127949/250000),(22987/31250)), ((104893/200000),(360779/500000)), ((583511/1000000),(97347/125000)), ((216213/1000000),(374173/1000000)), ((5639/31250),(95053/250000)), ((627139/1000000),(812907/1000000)), ((618213/1000000),(746727/1000000)), ((859067/1000000),1), ((147129/500000),(259023/500000)), ((30117/100000),(498263/1000000)), ((909051/1000000),1)]
def cutGroup7 : List Cut := [⟨17,6,true,(216213/1000000)⟩, ⟨18,1,true,(23661/125000)⟩, ⟨18,6,false,(374173/1000000)⟩, ⟨19,8,true,(627139/1000000)⟩, ⟨20,9,false,(746727/1000000)⟩, ⟨21,0,true,(151833/1000000)⟩, ⟨22,2,false,(98659/125000)⟩, ⟨22,11,false,(259023/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((39363/250000),(95053/250000)), ((245929/1000000),(374173/1000000)), ((12269/20000),(98659/125000)), ((127949/250000),(360779/500000)), ((104893/200000),(360779/500000)), ((151323/250000),(97347/125000)), ((216213/1000000),(374173/1000000)), ((5639/31250),(95053/250000)), ((627139/1000000),(812907/1000000)), ((618213/1000000),(746727/1000000)), ((859067/1000000),1), ((147129/500000),(259023/500000)), ((30117/100000),(498263/1000000)), ((909051/1000000),1)]
def cutGroup8 : List Cut := [⟨23,1,false,(374173/1000000)⟩, ⟨24,0,false,(95053/250000)⟩, ⟨25,3,false,(360779/500000)⟩, ⟨26,2,true,(12269/20000)⟩, ⟨26,5,true,(151323/250000)⟩, ⟨0,0,true,(38751/250000)⟩, ⟨29,0,true,(39363/250000)⟩, ⟨1,1,true,(245929/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((39363/250000),(95053/250000)), ((245929/1000000),(374173/1000000)), ((12269/20000),(191569/250000)), ((282121/500000),(142341/200000)), ((104893/200000),(139003/200000)), ((151323/250000),(97347/125000)), ((216213/1000000),(374173/1000000)), ((5639/31250),(95053/250000)), ((627139/1000000),(812907/1000000)), ((618213/1000000),(746727/1000000)), ((915723/1000000),1), ((323653/1000000),(480969/1000000)), ((70933/200000),(498263/1000000)), ((909051/1000000),1)]
def cutGroup9 : List Cut := [⟨2,11,true,(323653/1000000)⟩, ⟨4,12,true,(70933/200000)⟩, ⟨5,2,false,(191569/250000)⟩, ⟨5,3,true,(282121/500000)⟩, ⟨5,10,true,(915723/1000000)⟩, ⟨5,11,false,(480969/1000000)⟩, ⟨6,4,false,(139003/200000)⟩, ⟨7,3,false,(142341/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((39363/250000),(95053/250000)), ((245929/1000000),(374173/1000000)), ((12269/20000),(191569/250000)), ((282121/500000),(11/16)), ((295141/500000),(689483/1000000)), ((151323/250000),(88021/125000)), ((216213/1000000),(374173/1000000)), ((5639/31250),(95053/250000)), ((627139/1000000),(758117/1000000)), ((618213/1000000),(746727/1000000)), ((915723/1000000),1), ((323653/1000000),(90293/200000)), ((70933/200000),(226933/500000)), ((95039/100000),1)]
def cutGroup10 : List Cut := [⟨8,4,false,(689483/1000000)⟩, ⟨9,3,false,(11/16)⟩, ⟨9,5,false,(88021/125000)⟩, ⟨9,13,true,(95039/100000)⟩, ⟨10,4,true,(295141/500000)⟩, ⟨10,12,false,(226933/500000)⟩, ⟨28,8,false,(758117/1000000)⟩, ⟨28,11,false,(90293/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((100627/500000),(95053/250000)), ((245929/1000000),(374173/1000000)), ((12269/20000),(191569/250000)), ((282121/500000),(65969/100000)), ((295141/500000),(689483/1000000)), ((151323/250000),(88021/125000)), ((13419/50000),(183721/500000)), ((100967/500000),(313873/1000000)), ((627139/1000000),(758117/1000000)), ((667171/1000000),(732407/1000000)), ((915723/1000000),1), ((323653/1000000),(90293/200000)), ((70933/200000),(226933/500000)), ((95039/100000),1)]
def cutGroup11 : List Cut := [⟨11,9,false,(732407/1000000)⟩, ⟨13,3,false,(65969/100000)⟩, ⟨13,9,true,(667171/1000000)⟩, ⟨14,7,true,(100967/500000)⟩, ⟨15,0,true,(100627/500000)⟩, ⟨15,7,false,(313873/1000000)⟩, ⟨16,6,false,(183721/500000)⟩, ⟨17,6,true,(13419/50000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((100627/500000),(95053/250000)), ((319071/1000000),(374173/1000000)), ((12269/20000),(191569/250000)), ((155811/250000),(65969/100000)), ((295141/500000),(689483/1000000)), ((155811/250000),(88021/125000)), ((13419/50000),(306187/1000000)), ((100967/500000),(313873/1000000)), ((689481/1000000),(142943/200000)), ((667171/1000000),(136579/200000)), ((915723/1000000),1), ((323653/1000000),(90293/200000)), ((70933/200000),(226933/500000)), ((194469/200000),1)]
def cutGroup12 : List Cut := [⟨18,1,true,(319071/1000000)⟩, ⟨18,6,false,(306187/1000000)⟩, ⟨19,8,true,(689481/1000000)⟩, ⟨20,3,true,(155811/250000)⟩, ⟨20,8,false,(142943/200000)⟩, ⟨20,9,false,(136579/200000)⟩, ⟨20,13,true,(194469/200000)⟩, ⟨30,5,true,(155811/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨21,0,true,(103979/500000)⟩, ⟨22,2,false,(144649/200000)⟩, ⟨22,11,false,(419101/1000000)⟩, ⟨31,4,true,(601509/1000000)⟩, ⟨31,12,false,(442639/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor23.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor23 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  exact coordinate_false p hbox hs hstate44


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpppm.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpppmmmm
