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

/-! The scalar contradiction of the AB/EF route Rmpppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpppmmmp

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,3,9) false, Bracket.fact (7,2,9) false, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true] ++ base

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,3,9) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 6, false, false⟩, ⟨6, .central true, .hull 4, .hull 6, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  let tb21 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: tb19
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht19 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨149, false, (7126648369/13750000000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨458, false, (11982267481/31250000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨134, false, (4298522509/5000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨259, false, (724173/1000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1249524963931/5500000000000)⟩, ⟨156, true, (16851021447/125000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (68583871313/275000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (1606366247781/5500000000000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,5,9) true (22618040829/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((22618040829/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (11982267481/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((11982267481/31250000000))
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
    cap_seed hs (3,5,9) true (724173/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((724173/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (1802093053/3437500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((1802093053/3437500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (212327/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((212327/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (4298522509/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((4298522509/5000000000))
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
    cap_seed hs (2,5,9) true (724173/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((724173/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (202109475051/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((202109475051/250000000000))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,2,5) true (33171575847/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((33171575847/50000000000))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (1249524963931/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-1249524963931/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (16851021447/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-16851021447/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (28147838241/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-28147838241/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (68583871313/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-68583871313/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (12170008683/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-12170008683/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [[(1,[345, 579]), (-1,[357, 459]), (-1,[359, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 2 5 1 9
def clause : Clause := [[(1,[125, 89]), (-1,[159, 28]), (-1,[129, 58]), (-1,[259, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 8 0 3 5 9
def clause : Clause := [[(1,[35, 289]), (-1,[359, 28]), (-1,[59, 238]), (-1,[39, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 6 0 2 5 9
def clause : Clause := [[(1,[25, 469]), (-1,[259, 46]), (-1,[59, 246]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 5 6 0 2 4 8
def clause : Clause := [[(1,[24, 568]), (-1,[248, 56]), (-1,[48, 256]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (5,0,2,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := earSupportTerms (1,9,5,4,2) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,5,1,7,9⟩
def clause : Clause := [[(-1,[145, 479]), (-1,[457, 149]), (1,[459, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [[(-1,[125, 479]), (-1,[159, 247]), (-1,[129, 457]), (1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (5,1,0,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.supportPent (5,9,0,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,0,3,7,8⟩
def clause : Clause := [[(-1,[13, 178]), (-1,[17, 138]), (1,[18, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(1,[247, 157]), (-1,[257, 147]), (-1,[127, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 6 5 1 8 9
def clause : Clause := [[(-1,[158, 269]), (1,[189, 256]), (-1,[589, 126]), (-1,[159, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (4,5,1,9)
def clause : Clause := [[(1,[145]), (-1,[149]), (-1,[459]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,5,1,9)
def clause : Clause := [[(1,[125]), (-1,[129]), (-1,[259]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [[(1,[137, 69]), (-1,[179, 36]), (-1,[379, 16]), (-1,[139, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 3 7 0 4 5 9
def clause : Clause := [[(1,[45, 379]), (-1,[459, 37]), (-1,[59, 347]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨3,0,5,8,9⟩
def clause : Clause := [[(1,[35, 389]), (-1,[38, 359]), (-1,[39, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨5,2,4,7,9⟩
def clause : Clause := [[(1,[245, 579]), (-1,[257, 459]), (-1,[259, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 1 6 0 3 7 8
def clause : Clause := [[(1,[37, 168]), (-1,[378, 16]), (-1,[78, 136]), (-1,[38, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,2,1,7,9⟩
def clause : Clause := [[(-1,[123, 379]), (-1,[237, 139]), (1,[239, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,2,5,7,9⟩
def clause : Clause := [[(-1,[245, 479]), (1,[247, 459]), (-1,[249, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(1,[247, 489]), (-1,[248, 479]), (-1,[249, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.1
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.2
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 0 2 8 4 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 9 5 4 2 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,0,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [47, 46, 26], ⟨125, true, (40101/125000)⟩⟩, ⟨.polynomial 1, [11, 38, 34], ⟨347, false, (73149/200000)⟩⟩, ⟨.polynomial 2, [69, 62, 67, 63, 20], ⟨18, true, (25299/200000)⟩⟩, ⟨.polynomial 3, [71, 60, 69, 63, 20], ⟨56, true, (33043/250000)⟩⟩, ⟨.polynomial 4, [59, 48, 58, 52, 18], ⟨239, true, (109953/1000000)⟩⟩, ⟨.polynomial 5, [55, 47, 53, 51, 16], ⟨246, true, (60073/500000)⟩⟩, ⟨.polynomial 6, [74, 45, 71, 47, 25], ⟨358, true, (7881/50000)⟩⟩, ⟨.polynomial 7, [62, 45, 61, 48, 16], ⟨235, true, (17349/125000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (17349/125000)⟩, ⟨358, true, (7881/50000)⟩, ⟨246, true, (60073/500000)⟩, ⟨239, true, (109953/1000000)⟩, ⟨56, true, (33043/250000)⟩, ⟨18, true, (25299/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨125, true, (40101/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 47, 60, 48, 13], ⟨234, true, (19661/200000)⟩⟩, ⟨.polynomial 9, [60, 39, 59, 42, 12], ⟨247, true, (5183/40000)⟩⟩, ⟨.polynomial 10, [61, 39, 60, 41, 13], ⟨249, true, (36789/125000)⟩⟩, ⟨.polynomial 11, [52, 41, 51, 44, 14], ⟨347, true, (123411/1000000)⟩⟩, ⟨.polynomial 12, [53, 41, 52, 43, 15], ⟨349, true, (275817/1000000)⟩⟩, ⟨.polynomial 13, [53, 41, 52, 43, 11], ⟨148, true, (34541/250000)⟩⟩, ⟨.polynomial 14, [82, 47, 77, 51, 24], ⟨57, true, (406/3125)⟩⟩, ⟨.polynomial 15, [78, 39, 76, 46, 18], ⟨59, true, (18883/200000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (18883/200000)⟩, ⟨57, true, (406/3125)⟩, ⟨148, true, (34541/250000)⟩, ⟨349, true, (275817/1000000)⟩, ⟨347, true, (123411/1000000)⟩, ⟨249, true, (36789/125000)⟩, ⟨247, true, (5183/40000)⟩, ⟨234, true, (19661/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 40, 15, 47, 19], ⟨259, true, (210053/1000000)⟩⟩, ⟨.polynomial 17, [55, 50, 54, 52, 27], ⟨157, true, (24441/200000)⟩⟩, ⟨.polynomial 18, [59, 42, 56, 49, 21], ⟨359, true, (273609/1000000)⟩⟩, ⟨.polynomial 19, [56, 50, 0, 52, 29], ⟨579, true, (18629/200000)⟩⟩, ⟨.polynomial 20, [87, 55, 81, 60, 28], ⟨14, true, (140967/1000000)⟩⟩, ⟨.polynomial 21, [88, 45, 79, 59, 25], ⟨15, true, (97719/1000000)⟩⟩, ⟨.polynomial 22, [76, 46, 66, 60, 35], ⟨139, true, (186019/1000000)⟩⟩, ⟨.polynomial 23, [73, 47, 67, 58, 36], ⟨149, true, (30457/200000)⟩⟩]
def state2 : List Endpoint := [⟨149, true, (30457/200000)⟩, ⟨139, true, (186019/1000000)⟩, ⟨15, true, (97719/1000000)⟩, ⟨14, true, (140967/1000000)⟩, ⟨579, true, (18629/200000)⟩, ⟨359, true, (273609/1000000)⟩, ⟨157, true, (24441/200000)⟩, ⟨259, true, (210053/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [69, 48, 68, 49, 37], ⟨189, true, (110499/1000000)⟩⟩, ⟨.polynomial 25, [90, 57, 85, 64, 32], ⟨48, true, (50653/500000)⟩⟩, ⟨.polynomial 26, [50, 96, 70, 86, 9, 23, 39], ⟨89, true, (41439/250000)⟩⟩, ⟨.polynomial 27, [73, 0, 69, 24, 71, 84, 48], ⟨169, true, (26523/250000)⟩⟩, ⟨.polynomial 28, [63, 70, 52, 22, 59, 74, 28], ⟨256, true, (121681/1000000)⟩⟩, ⟨.polynomial 29, [70, 99, 92, 81, 97, 78, 48], ⟨258, true, (38143/200000)⟩⟩, ⟨.polynomial 30, [11, 100, 14, 82, 94, 0, 48], ⟨289, true, (16287/100000)⟩⟩, ⟨.polynomial 31, [97, 0, 88, 26, 96, 73, 51], ⟨368, true, (11673/125000)⟩⟩]
def state3 : List Endpoint := [⟨368, true, (11673/125000)⟩, ⟨289, true, (16287/100000)⟩, ⟨258, true, (38143/200000)⟩, ⟨256, true, (121681/1000000)⟩, ⟨169, true, (26523/250000)⟩, ⟨89, true, (41439/250000)⟩, ⟨48, true, (50653/500000)⟩, ⟨189, true, (110499/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [15, 94, 16, 26, 101, 66, 54], ⟨469, true, (81937/500000)⟩⟩, ⟨.polynomial 33, [101, 60, 17, 21, 97, 66, 39], ⟨47, true, (4603/40000)⟩⟩, ⟨.polynomial 34, [72, 61, 58, 22, 11, 67, 40], ⟨147, true, (12127/125000)⟩⟩, ⟨.polynomial 35, [84, 31, 9, 6, 105, 69, 58], ⟨568, true, (158581/1000000)⟩⟩, ⟨.polynomial 36, [27, 18, 86, 73, 90, 69, 45], ⟨257, true, (19363/200000)⟩⟩, ⟨.polynomial 37, [75, 94, 15, 5, 104, 1, 55], ⟨168, true, (111677/1000000)⟩⟩, ⟨.polynomial 38, [29, 10, 78, 80, 92, 5, 52], ⟨369, true, (112837/1000000)⟩⟩, ⟨.polynomial 39, [105, 96, 7], ⟨38, true, (34923/125000)⟩⟩]
def state4 : List Endpoint := [⟨38, true, (34923/125000)⟩, ⟨369, true, (112837/1000000)⟩, ⟨168, true, (111677/1000000)⟩, ⟨257, true, (19363/200000)⟩, ⟨568, true, (158581/1000000)⟩, ⟨147, true, (12127/125000)⟩, ⟨47, true, (4603/40000)⟩, ⟨469, true, (81937/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨38, true, (34923/125000)⟩, ⟨369, true, (112837/1000000)⟩, ⟨168, true, (111677/1000000)⟩, ⟨257, true, (19363/200000)⟩, ⟨147, true, (12127/125000)⟩, ⟨47, true, (4603/40000)⟩, ⟨256, true, (121681/1000000)⟩, ⟨169, true, (26523/250000)⟩, ⟨189, true, (110499/1000000)⟩, ⟨149, true, (30457/200000)⟩, ⟨15, true, (97719/1000000)⟩, ⟨14, true, (140967/1000000)⟩, ⟨579, true, (18629/200000)⟩, ⟨359, true, (273609/1000000)⟩, ⟨157, true, (24441/200000)⟩, ⟨57, true, (406/3125)⟩, ⟨148, true, (34541/250000)⟩, ⟨349, true, (275817/1000000)⟩, ⟨347, true, (123411/1000000)⟩, ⟨249, true, (36789/125000)⟩, ⟨247, true, (5183/40000)⟩, ⟨234, true, (19661/200000)⟩, ⟨235, true, (17349/125000)⟩, ⟨358, true, (7881/50000)⟩, ⟨56, true, (33043/250000)⟩, ⟨347, false, (73149/200000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨458, false, (11982267481/31250000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨259, false, (724173/1000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1249524963931/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 11, 12, 15, 16, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 38, 40, 41, 42, 43, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 72, 73, 76, 77, 78, 79, 80, 82, 83, 86, 89, 90, 92, 93, 94, 96, 97, 98, 99, 102, 106, 107, 108, 111, 112] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [5, 15, 50], ⟨45, true, (67599/200000)⟩⟩, ⟨.polynomial 41, [21, 4, 51], ⟨245, true, (31939/100000)⟩⟩, ⟨.polynomial 42, [60, 59, 4], ⟨128, true, (297677/1000000)⟩⟩, ⟨.polynomial 43, [61, 59, 10], ⟨129, true, (73023/250000)⟩⟩, ⟨.polynomial 44, [22, 56, 54], ⟨345, true, (309411/1000000)⟩⟩, ⟨.polynomial 45, [55, 9, 19], ⟨145, true, (312221/1000000)⟩⟩, ⟨.polynomial 46, [56, 53, 18], ⟨459, true, (55829/200000)⟩⟩, ⟨.polynomial 47, [5, 35], ⟨258, true, (99839/500000)⟩⟩]
def state5 : List Endpoint := [⟨258, true, (99839/500000)⟩, ⟨459, true, (55829/200000)⟩, ⟨145, true, (312221/1000000)⟩, ⟨345, true, (309411/1000000)⟩, ⟨129, true, (73023/250000)⟩, ⟨128, true, (297677/1000000)⟩, ⟨245, true, (31939/100000)⟩, ⟨45, true, (67599/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [2], ⟨134, false, (687779/1000000)⟩⟩, ⟨.polynomial 49, [4], ⟨135, false, (690589/1000000)⟩⟩, ⟨.polynomial 50, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 51, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [55, 18, 36, 84, 12, 73, 35], ⟨368, true, (136243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [55, 70, 78, 85, 57, 72], ⟨246, false, (97211/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, true⟩, [56, 71, 79, 86, 57, 6], ⟨256, false, (379923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [57, 72, 80, 87, 26, 75, 31], ⟨146, true, (203433/1000000)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (203433/1000000)⟩, ⟨256, false, (379923/1000000)⟩, ⟨246, false, (97211/250000)⟩, ⟨368, true, (136243/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (690589/1000000)⟩, ⟨134, false, (687779/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [58, 73, 81, 88, 82, 12, 24], ⟨169, true, (5329/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [58, 73, 81, 89, 88, 39, 30], ⟨356, true, (221343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [56, 5, 83, 87, 28, 71, 64], ⟨156, true, (178279/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [55, 69, 22, 39, 15, 28, 64], ⟨179, true, (16019/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [52, 3, 76, 78, 80, 39], ⟨246, true, (31869/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [53, 4, 77, 79, 42, 76, 38], ⟨346, true, (18473/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [53, 72, 74, 40, 62, 61], ⟨37, false, (695147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [54, 73, 75, 41, 94, 22], ⟨57, true, (17483/125000)⟩⟩]
def state7 : List Endpoint := [⟨57, true, (17483/125000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨346, true, (18473/100000)⟩, ⟨246, true, (31869/250000)⟩, ⟨179, true, (16019/125000)⟩, ⟨156, true, (178279/1000000)⟩, ⟨356, true, (221343/1000000)⟩, ⟨169, true, (5329/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [55, 74, 76, 42, 94, 35, 34], ⟨17, true, (33891/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [56, 75, 77, 43, 80, 54], ⟨147, false, (57687/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [57, 76, 78, 44, 79, 20], ⟨157, true, (25561/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [58, 77, 79, 45, 40, 20], ⟨579, true, (9317/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [57, 1, 32, 78, 49, 50, 91], ⟨237, true, (5441/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [58, 2, 33, 79, 27, 89], ⟨247, true, (138743/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [59, 3, 34, 80, 25, 85], ⟨347, true, (130817/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [58, 3, 78, 81, 99, 55, 95], ⟨67, true, (101053/1000000)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (101053/1000000)⟩, ⟨347, true, (130817/1000000)⟩, ⟨247, true, (138743/1000000)⟩, ⟨237, true, (5441/40000)⟩, ⟨579, true, (9317/100000)⟩, ⟨157, true, (25561/200000)⟩, ⟨147, false, (57687/200000)⟩, ⟨17, true, (33891/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [59, 4, 79, 82, 11, 38, 88], ⟨267, true, (105997/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [60, 5, 80, 83, 11, 15, 34], ⟨367, true, (149951/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,1, true⟩, [61, 6, 81, 84, 63, 79], ⟨157, false, (304519/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [62, 7, 82, 85, 19, 16, 18], ⟨167, true, (156947/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [63, 8, 83, 86, 52, 82, 44], ⟨178, true, (70093/500000)⟩⟩, ⟨.polynomial 52, [36, 26], ⟨58, true, (73123/250000)⟩⟩, ⟨.polynomial 53, [34, 73], ⟨149, true, (19361/125000)⟩⟩, ⟨.polynomial 54, [108, 7, 5], ⟨37, true, (86001/250000)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (86001/250000)⟩, ⟨149, true, (19361/125000)⟩, ⟨58, true, (73123/250000)⟩, ⟨178, true, (70093/500000)⟩, ⟨167, true, (156947/1000000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨367, true, (149951/1000000)⟩, ⟨267, true, (105997/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨37, true, (86001/250000)⟩, ⟨149, true, (19361/125000)⟩, ⟨58, true, (73123/250000)⟩, ⟨178, true, (70093/500000)⟩, ⟨167, true, (156947/1000000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨267, true, (105997/1000000)⟩, ⟨347, true, (130817/1000000)⟩, ⟨247, true, (138743/1000000)⟩, ⟨237, true, (5441/40000)⟩, ⟨579, true, (9317/100000)⟩, ⟨157, true, (25561/200000)⟩, ⟨147, false, (57687/200000)⟩, ⟨17, true, (33891/250000)⟩, ⟨57, true, (17483/125000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨179, true, (16019/125000)⟩, ⟨156, true, (178279/1000000)⟩, ⟨169, true, (5329/40000)⟩, ⟨256, false, (379923/1000000)⟩, ⟨246, false, (97211/250000)⟩, ⟨368, true, (136243/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (690589/1000000)⟩, ⟨134, false, (687779/1000000)⟩, ⟨128, true, (297677/1000000)⟩, ⟨257, true, (19363/200000)⟩, ⟨147, true, (12127/125000)⟩, ⟨47, true, (4603/40000)⟩, ⟨256, true, (121681/1000000)⟩, ⟨15, true, (97719/1000000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨259, false, (724173/1000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1249524963931/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 37, 43, 44, 45, 46, 50, 61, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [73, 69, 21], ⟨38, true, (322243/1000000)⟩⟩, ⟨.polynomial 56, [30, 15, 58], ⟨45, true, (347939/1000000)⟩⟩, ⟨.polynomial 57, [10, 29, 59], ⟨245, true, (164279/500000)⟩⟩, ⟨.polynomial 0, [33, 67, 20], ⟨125, true, (1228/3125)⟩⟩, ⟨.polynomial 58, [68, 10, 8], ⟨127, true, (44493/125000)⟩⟩, ⟨.polynomial 59, [69, 68, 23], ⟨129, true, (12769/40000)⟩⟩, ⟨.polynomial 1, [13, 65, 63], ⟨345, true, (316817/1000000)⟩⟩, ⟨.polynomial 60, [64, 35, 18], ⟨145, true, (317821/1000000)⟩⟩]
def state10 : List Endpoint := [⟨145, true, (317821/1000000)⟩, ⟨345, true, (316817/1000000)⟩, ⟨129, true, (12769/40000)⟩, ⟨127, true, (44493/125000)⟩, ⟨125, true, (1228/3125)⟩, ⟨245, true, (164279/500000)⟩, ⟨45, true, (347939/1000000)⟩, ⟨38, true, (322243/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [65, 62, 18], ⟨459, true, (27917/100000)⟩⟩, ⟨.polynomial 6, [84, 70, 8, 2, 56], ⟨358, true, (23569/125000)⟩⟩, ⟨.polynomial 7, [42, 70, 78, 3, 35], ⟨235, true, (192267/1000000)⟩⟩, ⟨.polynomial 9, [8, 39, 76, 68, 47], ⟨247, true, (70181/500000)⟩⟩, ⟨.polynomial 11, [5, 40, 74, 69, 48], ⟨347, true, (33031/250000)⟩⟩, ⟨.polynomial 12, [6, 14, 75, 4, 49], ⟨349, true, (79507/250000)⟩⟩, ⟨.polynomial 13, [76, 69, 75, 42, 47], ⟨148, true, (27837/200000)⟩⟩, ⟨.polynomial 62, [7, 69, 72, 16, 50], ⟨147, true, (97183/1000000)⟩⟩]
def state11 : List Endpoint := [⟨147, true, (97183/1000000)⟩, ⟨148, true, (27837/200000)⟩, ⟨349, true, (79507/250000)⟩, ⟨347, true, (33031/250000)⟩, ⟨247, true, (70181/500000)⟩, ⟨235, true, (192267/1000000)⟩, ⟨358, true, (23569/125000)⟩, ⟨459, true, (27917/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 14, [91, 73, 14, 75, 54], ⟨57, true, (7077/50000)⟩⟩, ⟨.polynomial 15, [15, 69, 48, 8, 53], ⟨59, true, (21701/200000)⟩⟩, ⟨.polynomial 17, [78, 75, 77, 10, 56], ⟨157, true, (128749/1000000)⟩⟩, ⟨.polynomial 18, [12, 71, 79, 10, 55], ⟨359, true, (140073/500000)⟩⟩, ⟨.polynomial 19, [79, 11, 0, 77, 58], ⟨579, true, (23569/250000)⟩⟩, ⟨.polynomial 20, [95, 13, 52, 83, 45], ⟨14, true, (192127/1000000)⟩⟩, ⟨.polynomial 63, [90, 23, 16, 84, 64], ⟨139, true, (13451/62500)⟩⟩, ⟨.polynomial 23, [88, 75, 17, 15, 64], ⟨149, true, (22687/125000)⟩⟩]
def state12 : List Endpoint := [⟨149, true, (22687/125000)⟩, ⟨139, true, (13451/62500)⟩, ⟨14, true, (192127/1000000)⟩, ⟨579, true, (23569/250000)⟩, ⟨359, true, (140073/500000)⟩, ⟨157, true, (128749/1000000)⟩, ⟨59, true, (21701/200000)⟩, ⟨57, true, (7077/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [50, 76, 18, 77, 65], ⟨189, true, (7747/62500)⟩⟩, ⟨.polynomial 64, [18, 96, 17, 98, 85, 97, 50], ⟨56, true, (146123/1000000)⟩⟩, ⟨.polynomial 65, [19, 95, 82, 99, 87, 0, 63], ⟨46, true, (49311/500000)⟩⟩, ⟨.polynomial 66, [3, 100, 4, 0, 13, 98, 52], ⟨69, true, (24601/250000)⟩⟩, ⟨.polynomial 67, [18, 104, 30, 95, 27, 58, 74], ⟨268, true, (49421/500000)⟩⟩, ⟨.polynomial 68, [22, 93, 21, 96, 91, 59, 53], ⟨246, true, (164819/1000000)⟩⟩, ⟨.polynomial 69, [92, 93, 6, 97, 16, 94, 50], ⟨139, true, (45437/200000)⟩⟩, ⟨.polynomial 28, [23, 94, 83, 1, 22, 95, 50], ⟨149, true, (2331/12500)⟩⟩]
def state13 : List Endpoint := [⟨149, true, (2331/12500)⟩, ⟨139, true, (45437/200000)⟩, ⟨246, true, (164819/1000000)⟩, ⟨268, true, (49421/500000)⟩, ⟨69, true, (24601/250000)⟩, ⟨46, true, (49311/500000)⟩, ⟨56, true, (146123/1000000)⟩, ⟨189, true, (7747/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 28, [24, 95, 84, 2, 23, 96, 66], ⟨256, true, (136693/1000000)⟩⟩, ⟨.polynomial 70, [31, 2, 24, 107, 15, 95, 57], ⟨49, true, (298009/1000000)⟩⟩, ⟨.polynomial 71, [109, 18, 65, 21, 108, 91, 58], ⟨47, true, (62737/500000)⟩⟩, ⟨.polynomial 72, [31, 89, 87, 23, 29, 92, 75], ⟨147, true, (54743/500000)⟩⟩, ⟨.polynomial 36, [68, 17, 101, 95, 104, 93, 61], ⟨257, true, (3811/31250)⟩⟩, ⟨.polynomial 73, [30, 53, 97, 91, 99, 16, 73], ⟨379, true, (28323/125000)⟩⟩, ⟨.polynomial 40, [3, 21, 95], ⟨45, true, (180007/500000)⟩⟩, ⟨.polynomial 41, [27, 2, 96], ⟨245, true, (177657/500000)⟩⟩]
def state14 : List Endpoint := [⟨245, true, (177657/500000)⟩, ⟨45, true, (180007/500000)⟩, ⟨379, true, (28323/125000)⟩, ⟨257, true, (3811/31250)⟩, ⟨147, true, (54743/500000)⟩, ⟨47, true, (62737/500000)⟩, ⟨49, true, (298009/1000000)⟩, ⟨256, true, (136693/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨245, true, (177657/500000)⟩, ⟨45, true, (180007/500000)⟩, ⟨379, true, (28323/125000)⟩, ⟨257, true, (3811/31250)⟩, ⟨147, true, (54743/500000)⟩, ⟨47, true, (62737/500000)⟩, ⟨49, true, (298009/1000000)⟩, ⟨256, true, (136693/1000000)⟩, ⟨149, true, (2331/12500)⟩, ⟨246, true, (164819/1000000)⟩, ⟨268, true, (49421/500000)⟩, ⟨69, true, (24601/250000)⟩, ⟨46, true, (49311/500000)⟩, ⟨56, true, (146123/1000000)⟩, ⟨189, true, (7747/62500)⟩, ⟨14, true, (192127/1000000)⟩, ⟨579, true, (23569/250000)⟩, ⟨359, true, (140073/500000)⟩, ⟨157, true, (128749/1000000)⟩, ⟨57, true, (7077/50000)⟩, ⟨148, true, (27837/200000)⟩, ⟨349, true, (79507/250000)⟩, ⟨347, true, (33031/250000)⟩, ⟨247, true, (70181/500000)⟩, ⟨235, true, (192267/1000000)⟩, ⟨129, true, (12769/40000)⟩, ⟨127, true, (44493/125000)⟩, ⟨38, true, (322243/1000000)⟩, ⟨37, true, (86001/250000)⟩, ⟨178, true, (70093/500000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨237, true, (5441/40000)⟩, ⟨147, false, (57687/200000)⟩, ⟨17, true, (33891/250000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨156, true, (178279/1000000)⟩, ⟨246, false, (97211/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (690589/1000000)⟩, ⟨15, true, (97719/1000000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨259, false, (724173/1000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 34, 35, 39, 40, 43, 45, 49, 52, 53, 55, 57, 60, 62, 63, 64, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [7, 72, 35], ⟨125, true, (101993/250000)⟩⟩, ⟨.polynomial 44, [23, 68, 66], ⟨345, true, (79531/250000)⟩⟩, ⟨.polynomial 75, [41, 19, 39], ⟨139, false, (659443/1000000)⟩⟩, ⟨.polynomial 45, [68, 7, 21], ⟨145, true, (66247/200000)⟩⟩, ⟨.polynomial 46, [69, 66, 20], ⟨459, true, (70069/250000)⟩⟩, ⟨.polynomial 76, [43], ⟨358, true, (1/5)⟩⟩, ⟨.polynomial 77, [2, 44], ⟨158, true, (250611/1000000)⟩⟩, ⟨.polynomial 78, [2, 45], ⟨589, true, (26507/125000)⟩⟩]
def state15 : List Endpoint := [⟨589, true, (26507/125000)⟩, ⟨158, true, (250611/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨459, true, (70069/250000)⟩, ⟨145, true, (66247/200000)⟩, ⟨139, false, (659443/1000000)⟩, ⟨345, true, (79531/250000)⟩, ⟨125, true, (101993/250000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 47, [8, 46], ⟨258, true, (268829/1000000)⟩⟩, ⟨.polynomial 48, [5], ⟨134, false, (133753/200000)⟩⟩, ⟨.polynomial 49, [8], ⟨135, false, (170469/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [70, 18, 24, 94, 38, 85, 5], ⟨368, true, (4851/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [71, 19, 25, 95, 90, 37, 73], ⟨169, true, (71413/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 23, 90, 96, 28, 86, 33], ⟨146, true, (107097/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [72, 24, 91, 97, 54, 13, 7], ⟨156, true, (91867/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 25, 92, 98, 48, 41, 44], ⟨167, true, (177351/1000000)⟩⟩]
def state16 : List Endpoint := [⟨167, true, (177351/1000000)⟩, ⟨156, true, (91867/500000)⟩, ⟨146, true, (107097/500000)⟩, ⟨169, true, (71413/500000)⟩, ⟨368, true, (4851/31250)⟩, ⟨135, false, (170469/250000)⟩, ⟨134, false, (133753/200000)⟩, ⟨258, true, (268829/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [73, 87, 27, 99, 98, 40, 33], ⟨356, true, (10313/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [74, 88, 28, 100, 45, 48, 19], ⟨367, true, (93273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [72, 6, 95, 98, 77, 42, 9], ⟨256, false, (90487/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [72, 84, 38, 24, 100, 9, 8], ⟨137, false, (274839/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [72, 85, 23, 43, 45, 28, 81], ⟨179, true, (140013/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [69, 8, 92, 93, 62, 91, 42], ⟨346, true, (191619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [69, 87, 89, 44, 104, 23], ⟨57, true, (5743/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [70, 88, 90, 45, 104, 38, 63], ⟨17, true, (36047/250000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (36047/250000)⟩, ⟨57, true, (5743/40000)⟩, ⟨346, true, (191619/1000000)⟩, ⟨179, true, (140013/1000000)⟩, ⟨137, false, (274839/500000)⟩, ⟨256, false, (90487/250000)⟩, ⟨367, true, (93273/500000)⟩, ⟨356, true, (10313/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [71, 89, 91, 46, 92, 20], ⟨157, true, (13101/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [72, 90, 92, 47, 42, 20], ⟨579, true, (47231/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [71, 1, 30, 91, 67, 50, 102], ⟨237, true, (36899/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [72, 2, 31, 92, 25, 97], ⟨347, true, (34893/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [72, 2, 90, 93, 29, 34], ⟨47, true, (135281/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [73, 3, 91, 94, 41, 42, 40], ⟨67, true, (108259/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [74, 4, 92, 95, 39, 37, 101], ⟨267, true, (5849/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [75, 5, 93, 96, 51, 24, 45], ⟨178, true, (38293/250000)⟩⟩]
def state18 : List Endpoint := [⟨178, true, (38293/250000)⟩, ⟨267, true, (5849/50000)⟩, ⟨67, true, (108259/1000000)⟩, ⟨47, true, (135281/1000000)⟩, ⟨347, true, (34893/250000)⟩, ⟨237, true, (36899/250000)⟩, ⟨579, true, (47231/500000)⟩, ⟨157, true, (13101/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨178, true, (38293/250000)⟩, ⟨267, true, (5849/50000)⟩, ⟨67, true, (108259/1000000)⟩, ⟨47, true, (135281/1000000)⟩, ⟨347, true, (34893/250000)⟩, ⟨237, true, (36899/250000)⟩, ⟨579, true, (47231/500000)⟩, ⟨157, true, (13101/100000)⟩, ⟨17, true, (36047/250000)⟩, ⟨57, true, (5743/40000)⟩, ⟨346, true, (191619/1000000)⟩, ⟨179, true, (140013/1000000)⟩, ⟨137, false, (274839/500000)⟩, ⟨256, false, (90487/250000)⟩, ⟨367, true, (93273/500000)⟩, ⟨356, true, (10313/40000)⟩, ⟨167, true, (177351/1000000)⟩, ⟨156, true, (91867/500000)⟩, ⟨146, true, (107097/500000)⟩, ⟨169, true, (71413/500000)⟩, ⟨368, true, (4851/31250)⟩, ⟨135, false, (170469/250000)⟩, ⟨134, false, (133753/200000)⟩, ⟨589, true, (26507/125000)⟩, ⟨158, true, (250611/1000000)⟩, ⟨139, false, (659443/1000000)⟩, ⟨257, true, (3811/31250)⟩, ⟨147, true, (54743/500000)⟩, ⟨256, true, (136693/1000000)⟩, ⟨149, true, (2331/12500)⟩, ⟨46, true, (49311/500000)⟩, ⟨56, true, (146123/1000000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨246, false, (97211/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (97719/1000000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨259, false, (724173/1000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 29, 35, 36, 39, 40, 44, 45, 62, 64, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 79, [78, 30, 10], ⟨34, true, (383241/1000000)⟩⟩, ⟨.polynomial 80, [79, 32, 16], ⟨35, true, (124237/250000)⟩⟩, ⟨.polynomial 54, [80, 4, 16], ⟨37, true, (77561/200000)⟩⟩, ⟨.polynomial 55, [81, 78, 23], ⟨38, true, (21327/62500)⟩⟩, ⟨.polynomial 56, [7, 13, 67], ⟨45, true, (23241/62500)⟩⟩, ⟨.polynomial 0, [33, 75, 22], ⟨125, true, (413427/1000000)⟩⟩, ⟨.polynomial 58, [76, 7, 22], ⟨127, true, (387331/1000000)⟩⟩, ⟨.polynomial 59, [77, 76, 26], ⟨129, true, (164413/500000)⟩⟩]
def state19 : List Endpoint := [⟨129, true, (164413/500000)⟩, ⟨127, true, (387331/1000000)⟩, ⟨125, true, (413427/1000000)⟩, ⟨45, true, (23241/62500)⟩, ⟨38, true, (21327/62500)⟩, ⟨37, true, (77561/200000)⟩, ⟨35, true, (124237/250000)⟩, ⟨34, true, (383241/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 1, [12, 73, 71], ⟨345, true, (81393/250000)⟩⟩, ⟨.polynomial 60, [72, 36, 16], ⟨145, true, (41687/125000)⟩⟩, ⟨.polynomial 61, [73, 70, 16], ⟨459, true, (140231/500000)⟩⟩, ⟨.polynomial 6, [9, 78, 7, 2, 65], ⟨358, true, (25081/125000)⟩⟩, ⟨.polynomial 81, [91, 0, 8, 78, 65], ⟨138, true, (30639/125000)⟩⟩, ⟨.polynomial 7, [52, 79, 87, 4, 35], ⟨235, true, (100693/500000)⟩⟩, ⟨.polynomial 82, [13, 75, 17, 81, 54], ⟨48, true, (131847/1000000)⟩⟩, ⟨.polynomial 11, [6, 42, 83, 78, 58], ⟨347, true, (2204/15625)⟩⟩]
def state20 : List Endpoint := [⟨347, true, (2204/15625)⟩, ⟨48, true, (131847/1000000)⟩, ⟨235, true, (100693/500000)⟩, ⟨138, true, (30639/125000)⟩, ⟨358, true, (25081/125000)⟩, ⟨459, true, (140231/500000)⟩, ⟨145, true, (41687/125000)⟩, ⟨345, true, (81393/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 12, [7, 45, 84, 5, 59], ⟨349, true, (340267/1000000)⟩⟩, ⟨.polynomial 13, [85, 78, 84, 44, 57], ⟨148, true, (35589/250000)⟩⟩, ⟨.polynomial 14, [16, 81, 13, 83, 63], ⟨57, true, (73221/500000)⟩⟩, ⟨.polynomial 15, [14, 78, 57, 8, 62], ⟨59, true, (56391/500000)⟩⟩, ⟨.polynomial 17, [86, 83, 85, 10, 65], ⟨157, true, (131391/1000000)⟩⟩, ⟨.polynomial 18, [12, 80, 87, 10, 64], ⟨359, true, (70669/250000)⟩⟩, ⟨.polynomial 19, [87, 11, 0, 85, 67], ⟨579, true, (2373/25000)⟩⟩, ⟨.polynomial 20, [102, 13, 61, 91, 44], ⟨14, true, (50249/250000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (50249/250000)⟩, ⟨579, true, (2373/25000)⟩, ⟨359, true, (70669/250000)⟩, ⟨157, true, (131391/1000000)⟩, ⟨59, true, (56391/500000)⟩, ⟨57, true, (73221/500000)⟩, ⟨148, true, (35589/250000)⟩, ⟨349, true, (340267/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 21, [103, 83, 100, 90, 49], ⟨15, true, (102247/1000000)⟩⟩, ⟨.polynomial 83, [104, 25, 33, 12, 37], ⟨18, true, (142041/1000000)⟩⟩, ⟨.polynomial 63, [100, 55, 18, 94, 75], ⟨139, true, (115169/500000)⟩⟩, ⟨.polynomial 23, [98, 86, 19, 17, 75], ⟨149, true, (95823/500000)⟩⟩, ⟨.polynomial 84, [54, 55, 21, 91, 60], ⟨247, true, (162137/1000000)⟩⟩, ⟨.polynomial 64, [20, 106, 19, 107, 95, 59, 51], ⟨56, true, (9839/62500)⟩⟩, ⟨.polynomial 65, [21, 105, 92, 108, 97, 0, 74], ⟨46, true, (5109/50000)⟩⟩, ⟨.polynomial 66, [3, 109, 4, 0, 14, 108, 53], ⟨69, true, (54581/500000)⟩⟩]
def state22 : List Endpoint := [⟨69, true, (54581/500000)⟩, ⟨46, true, (5109/50000)⟩, ⟨56, true, (9839/62500)⟩, ⟨247, true, (162137/1000000)⟩, ⟨149, true, (95823/500000)⟩, ⟨139, true, (115169/500000)⟩, ⟨18, true, (142041/1000000)⟩, ⟨15, true, (102247/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 85, [23, 6, 22, 28, 98, 17, 54], ⟨58, true, (81811/250000)⟩⟩, ⟨.polynomial 67, [21, 113, 0, 106, 29, 61, 86], ⟨268, true, (28181/250000)⟩⟩, ⟨.polynomial 68, [25, 104, 24, 107, 102, 62, 55], ⟨246, true, (45043/250000)⟩⟩, ⟨.polynomial 69, [103, 104, 7, 108, 18, 105, 70], ⟨139, true, (234931/1000000)⟩⟩, ⟨.polynomial 28, [26, 105, 95, 1, 25, 106, 49], ⟨149, true, (102023/500000)⟩⟩, ⟨.polynomial 28, [27, 106, 96, 2, 26, 107, 78], ⟨256, true, (35623/250000)⟩⟩, ⟨.polynomial 86, [62, 107, 61, 108, 97, 4, 51], ⟨189, true, (73921/500000)⟩⟩, ⟨.polynomial 70, [34, 3, 28, 118, 19, 107, 60], ⟨49, true, (317363/1000000)⟩⟩]
def state23 : List Endpoint := [⟨49, true, (317363/1000000)⟩, ⟨189, true, (73921/500000)⟩, ⟨256, true, (35623/250000)⟩, ⟨149, true, (102023/500000)⟩, ⟨139, true, (234931/1000000)⟩, ⟨246, true, (45043/250000)⟩, ⟨268, true, (28181/250000)⟩, ⟨58, true, (81811/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨49, true, (317363/1000000)⟩, ⟨189, true, (73921/500000)⟩, ⟨256, true, (35623/250000)⟩, ⟨149, true, (102023/500000)⟩, ⟨246, true, (45043/250000)⟩, ⟨268, true, (28181/250000)⟩, ⟨69, true, (54581/500000)⟩, ⟨46, true, (5109/50000)⟩, ⟨56, true, (9839/62500)⟩, ⟨247, true, (162137/1000000)⟩, ⟨15, true, (102247/1000000)⟩, ⟨14, true, (50249/250000)⟩, ⟨579, true, (2373/25000)⟩, ⟨359, true, (70669/250000)⟩, ⟨157, true, (131391/1000000)⟩, ⟨57, true, (73221/500000)⟩, ⟨148, true, (35589/250000)⟩, ⟨349, true, (340267/1000000)⟩, ⟨347, true, (2204/15625)⟩, ⟨235, true, (100693/500000)⟩, ⟨358, true, (25081/125000)⟩, ⟨459, true, (140231/500000)⟩, ⟨145, true, (41687/125000)⟩, ⟨345, true, (81393/250000)⟩, ⟨129, true, (164413/500000)⟩, ⟨127, true, (387331/1000000)⟩, ⟨125, true, (413427/1000000)⟩, ⟨38, true, (21327/62500)⟩, ⟨37, true, (77561/200000)⟩, ⟨35, true, (124237/250000)⟩, ⟨178, true, (38293/250000)⟩, ⟨237, true, (36899/250000)⟩, ⟨17, true, (36047/250000)⟩, ⟨179, true, (140013/1000000)⟩, ⟨356, true, (10313/40000)⟩, ⟨156, true, (91867/500000)⟩, ⟨146, true, (107097/500000)⟩, ⟨135, false, (170469/250000)⟩, ⟨134, false, (133753/200000)⟩, ⟨147, true, (54743/500000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨246, false, (97211/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨259, false, (724173/1000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 40, 45, 48, 51, 55, 57, 58, 61, 62, 67, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 87, [29, 16, 20, 11, 27, 22, 38], ⟨58, true, (269/800)⟩⟩, ⟨.polynomial 71, [30, 40, 11, 19, 86, 70, 38], ⟨47, true, (34749/250000)⟩⟩, ⟨.polynomial 72, [28, 68, 67, 11, 26, 71, 55], ⟨147, true, (116143/1000000)⟩⟩, ⟨.polynomial 36, [49, 17, 80, 74, 83, 72, 41], ⟨257, true, (125807/1000000)⟩⟩, ⟨.polynomial 73, [27, 37, 76, 70, 78, 16, 53], ⟨379, true, (236179/1000000)⟩⟩, ⟨.polynomial 88, [89, 13, 39], ⟨35, true, (508249/1000000)⟩⟩, ⟨.polynomial 40, [4, 21, 75], ⟨45, true, (189219/500000)⟩⟩, ⟨.polynomial 41, [16, 3, 76], ⟨245, true, (23809/62500)⟩⟩]
def state24 : List Endpoint := [⟨245, true, (23809/62500)⟩, ⟨45, true, (189219/500000)⟩, ⟨35, true, (508249/1000000)⟩, ⟨379, true, (236179/1000000)⟩, ⟨257, true, (125807/1000000)⟩, ⟨147, true, (116143/1000000)⟩, ⟨47, true, (34749/250000)⟩, ⟨58, true, (269/800)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 89, [12, 84, 44], ⟨124, true, (243683/500000)⟩⟩, ⟨.polynomial 74, [11, 85, 44], ⟨125, true, (209613/500000)⟩⟩, ⟨.polynomial 44, [28, 81, 79], ⟨345, true, (20441/62500)⟩⟩, ⟨.polynomial 75, [48, 24, 55], ⟨139, false, (3241/5000)⟩⟩, ⟨.polynomial 45, [81, 9, 26], ⟨145, true, (170267/500000)⟩⟩, ⟨.polynomial 90, [62, 34, 57], ⟨149, false, (518173/1000000)⟩⟩, ⟨.polynomial 46, [83, 80, 26], ⟨459, true, (7023/25000)⟩⟩, ⟨.polynomial 77, [2, 60], ⟨158, true, (257647/1000000)⟩⟩]
def state25 : List Endpoint := [⟨158, true, (257647/1000000)⟩, ⟨459, true, (7023/25000)⟩, ⟨149, false, (518173/1000000)⟩, ⟨145, true, (170267/500000)⟩, ⟨139, false, (3241/5000)⟩, ⟨345, true, (20441/62500)⟩, ⟨125, true, (209613/500000)⟩, ⟨124, true, (243683/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 78, [1, 61], ⟨589, true, (212543/1000000)⟩⟩, ⟨.polynomial 47, [9, 62], ⟨258, true, (288221/1000000)⟩⟩, ⟨.polynomial 48, [5], ⟨134, false, (329733/500000)⟩⟩, ⟨.polynomial 49, [8], ⟨135, false, (42059/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [84, 24, 27, 106, 47, 98, 93], ⟨368, true, (162221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [84, 23, 29, 107, 103, 45, 86], ⟨169, true, (74479/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 27, 103, 108, 33, 13, 38], ⟨146, true, (219631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [85, 28, 104, 109, 33, 13, 7], ⟨156, true, (189977/1000000)⟩⟩]
def state26 : List Endpoint := [⟨156, true, (189977/1000000)⟩, ⟨146, true, (219631/1000000)⟩, ⟨169, true, (74479/500000)⟩, ⟨368, true, (162221/1000000)⟩, ⟨135, false, (42059/62500)⟩, ⟨134, false, (329733/500000)⟩, ⟨258, true, (288221/1000000)⟩, ⟨589, true, (212543/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [86, 29, 105, 110, 56, 49, 54], ⟨167, true, (191013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [86, 100, 31, 111, 19, 44, 38], ⟨356, true, (4173/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [87, 101, 32, 112, 54, 57, 21], ⟨367, true, (50809/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [88, 102, 33, 113, 26, 9, 10], ⟨568, true, (24851/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [86, 7, 109, 112, 91, 47, 10], ⟨256, false, (17857/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [86, 98, 44, 27, 114, 10, 9], ⟨137, false, (541779/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [86, 99, 26, 39, 54, 33, 95], ⟨179, true, (18129/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [83, 9, 106, 107, 77, 105, 48], ⟨346, true, (12203/62500)⟩⟩]
def state27 : List Endpoint := [⟨346, true, (12203/62500)⟩, ⟨179, true, (18129/125000)⟩, ⟨137, false, (541779/1000000)⟩, ⟨256, false, (17857/50000)⟩, ⟨568, true, (24851/100000)⟩, ⟨367, true, (50809/250000)⟩, ⟨356, true, (4173/15625)⟩, ⟨167, true, (191013/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨346, true, (12203/62500)⟩, ⟨179, true, (18129/125000)⟩, ⟨137, false, (541779/1000000)⟩, ⟨256, false, (17857/50000)⟩, ⟨568, true, (24851/100000)⟩, ⟨367, true, (50809/250000)⟩, ⟨356, true, (4173/15625)⟩, ⟨167, true, (191013/1000000)⟩, ⟨156, true, (189977/1000000)⟩, ⟨146, true, (219631/1000000)⟩, ⟨169, true, (74479/500000)⟩, ⟨368, true, (162221/1000000)⟩, ⟨135, false, (42059/62500)⟩, ⟨134, false, (329733/500000)⟩, ⟨589, true, (212543/1000000)⟩, ⟨158, true, (257647/1000000)⟩, ⟨459, true, (7023/25000)⟩, ⟨149, false, (518173/1000000)⟩, ⟨145, true, (170267/500000)⟩, ⟨139, false, (3241/5000)⟩, ⟨345, true, (20441/62500)⟩, ⟨45, true, (189219/500000)⟩, ⟨35, true, (508249/1000000)⟩, ⟨257, true, (125807/1000000)⟩, ⟨147, true, (116143/1000000)⟩, ⟨49, true, (317363/1000000)⟩, ⟨189, true, (73921/500000)⟩, ⟨256, true, (35623/250000)⟩, ⟨149, true, (102023/500000)⟩, ⟨246, true, (45043/250000)⟩, ⟨69, true, (54581/500000)⟩, ⟨46, true, (5109/50000)⟩, ⟨56, true, (9839/62500)⟩, ⟨15, true, (102247/1000000)⟩, ⟨14, true, (50249/250000)⟩, ⟨359, true, (70669/250000)⟩, ⟨148, true, (35589/250000)⟩, ⟨347, true, (2204/15625)⟩, ⟨235, true, (100693/500000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨246, false, (97211/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨259, false, (724173/1000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 25, 26, 28, 29, 32, 33, 34, 35, 36, 38, 39, 40, 42, 43, 45, 48, 50, 51, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [50, 68, 70, 37, 22, 21], ⟨57, true, (9341/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [51, 69, 71, 38, 84, 35, 34], ⟨17, true, (37171/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [52, 70, 72, 39, 73, 20], ⟨157, true, (132577/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [53, 71, 73, 40, 38, 19], ⟨579, true, (94997/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [52, 1, 28, 72, 49, 42, 82], ⟨237, true, (150661/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [53, 2, 29, 73, 25, 78], ⟨347, true, (145313/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [53, 2, 71, 74, 27, 31], ⟨47, true, (17881/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [54, 3, 72, 75, 38, 39, 37], ⟨67, true, (28743/250000)⟩⟩]
def state28 : List Endpoint := [⟨67, true, (28743/250000)⟩, ⟨47, true, (17881/125000)⟩, ⟨347, true, (145313/1000000)⟩, ⟨237, true, (150661/1000000)⟩, ⟨579, true, (94997/1000000)⟩, ⟨157, true, (132577/1000000)⟩, ⟨17, true, (37171/250000)⟩, ⟨57, true, (9341/62500)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [55, 4, 73, 76, 37, 35, 82], ⟨267, true, (121481/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [56, 5, 74, 77, 45, 24, 35], ⟨178, true, (83593/500000)⟩⟩, ⟨.polynomial 79, [92, 41, 10], ⟨34, true, (97607/250000)⟩⟩, ⟨.polynomial 80, [93, 43, 17], ⟨35, true, (64687/125000)⟩⟩, ⟨.polynomial 54, [94, 4, 17], ⟨37, true, (51401/125000)⟩⟩, ⟨.polynomial 55, [95, 92, 24], ⟨38, true, (348221/1000000)⟩⟩, ⟨.polynomial 56, [7, 13, 82], ⟨45, true, (12047/31250)⟩⟩, ⟨.polynomial 91, [44, 90, 24], ⟨124, true, (492803/1000000)⟩⟩]
def state29 : List Endpoint := [⟨124, true, (492803/1000000)⟩, ⟨45, true, (12047/31250)⟩, ⟨38, true, (348221/1000000)⟩, ⟨37, true, (51401/125000)⟩, ⟨35, true, (64687/125000)⟩, ⟨34, true, (97607/250000)⟩, ⟨178, true, (83593/500000)⟩, ⟨267, true, (121481/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 0, [43, 91, 24], ⟨125, true, (425469/1000000)⟩⟩, ⟨.polynomial 58, [92, 8, 24], ⟨127, true, (202747/500000)⟩⟩, ⟨.polynomial 59, [93, 92, 28], ⟨129, true, (167479/500000)⟩⟩, ⟨.polynomial 1, [13, 89, 87], ⟨345, true, (331313/1000000)⟩⟩, ⟨.polynomial 60, [88, 44, 17], ⟨145, true, (8543/25000)⟩⟩, ⟨.polynomial 61, [89, 86, 17], ⟨459, true, (280997/1000000)⟩⟩, ⟨.polynomial 6, [10, 94, 8, 2, 81], ⟨358, true, (104269/500000)⟩⟩, ⟨.polynomial 81, [106, 0, 9, 94, 81], ⟨138, true, (125687/500000)⟩⟩]
def state30 : List Endpoint := [⟨138, true, (125687/500000)⟩, ⟨358, true, (104269/500000)⟩, ⟨459, true, (280997/1000000)⟩, ⟨145, true, (8543/25000)⟩, ⟨345, true, (331313/1000000)⟩, ⟨129, true, (167479/500000)⟩, ⟨127, true, (202747/500000)⟩, ⟨125, true, (425469/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 7, [69, 95, 102, 4, 37], ⟨235, true, (103327/500000)⟩⟩, ⟨.polynomial 82, [14, 91, 18, 97, 71], ⟨48, true, (135649/1000000)⟩⟩, ⟨.polynomial 11, [6, 50, 99, 94, 74], ⟨347, true, (36553/250000)⟩⟩, ⟨.polynomial 12, [7, 55, 100, 5, 75], ⟨349, true, (176621/500000)⟩⟩, ⟨.polynomial 13, [101, 94, 100, 52, 74], ⟨148, true, (144049/1000000)⟩⟩, ⟨.polynomial 14, [17, 97, 14, 99, 79], ⟨57, true, (76103/500000)⟩⟩, ⟨.polynomial 17, [101, 98, 100, 9, 80], ⟨157, true, (132777/1000000)⟩⟩, ⟨.polynomial 18, [11, 95, 102, 9, 79], ⟨359, true, (284081/1000000)⟩⟩]
def state31 : List Endpoint := [⟨359, true, (284081/1000000)⟩, ⟨157, true, (132777/1000000)⟩, ⟨57, true, (76103/500000)⟩, ⟨148, true, (144049/1000000)⟩, ⟨349, true, (176621/500000)⟩, ⟨347, true, (36553/250000)⟩, ⟨48, true, (135649/1000000)⟩, ⟨235, true, (103327/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 19, [102, 10, 0, 100, 82], ⟨579, true, (95247/1000000)⟩⟩, ⟨.polynomial 20, [116, 12, 66, 106, 45], ⟨14, true, (26263/125000)⟩⟩, ⟨.polynomial 21, [117, 98, 114, 105, 53], ⟨15, true, (104021/1000000)⟩⟩, ⟨.polynomial 83, [118, 25, 33, 11, 37], ⟨18, true, (77541/500000)⟩⟩, ⟨.polynomial 63, [114, 64, 17, 109, 90], ⟨139, true, (239157/1000000)⟩⟩, ⟨.polynomial 84, [60, 61, 19, 105, 76], ⟨247, true, (8591/50000)⟩⟩, ⟨.polynomial 64, [18, 119, 17, 120, 109, 69, 51], ⟨56, true, (8201/50000)⟩⟩, ⟨.polynomial 65, [19, 118, 106, 121, 111, 0, 88], ⟨46, true, (104369/1000000)⟩⟩]
def state32 : List Endpoint := [⟨46, true, (104369/1000000)⟩, ⟨56, true, (8201/50000)⟩, ⟨247, true, (8591/50000)⟩, ⟨139, true, (239157/1000000)⟩, ⟨18, true, (77541/500000)⟩, ⟨15, true, (104021/1000000)⟩, ⟨14, true, (26263/125000)⟩, ⟨579, true, (95247/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨46, true, (104369/1000000)⟩, ⟨56, true, (8201/50000)⟩, ⟨247, true, (8591/50000)⟩, ⟨139, true, (239157/1000000)⟩, ⟨18, true, (77541/500000)⟩, ⟨15, true, (104021/1000000)⟩, ⟨14, true, (26263/125000)⟩, ⟨579, true, (95247/1000000)⟩, ⟨359, true, (284081/1000000)⟩, ⟨157, true, (132777/1000000)⟩, ⟨57, true, (76103/500000)⟩, ⟨148, true, (144049/1000000)⟩, ⟨349, true, (176621/500000)⟩, ⟨347, true, (36553/250000)⟩, ⟨48, true, (135649/1000000)⟩, ⟨235, true, (103327/500000)⟩, ⟨358, true, (104269/500000)⟩, ⟨459, true, (280997/1000000)⟩, ⟨145, true, (8543/25000)⟩, ⟨345, true, (331313/1000000)⟩, ⟨129, true, (167479/500000)⟩, ⟨127, true, (202747/500000)⟩, ⟨125, true, (425469/1000000)⟩, ⟨124, true, (492803/1000000)⟩, ⟨38, true, (348221/1000000)⟩, ⟨37, true, (51401/125000)⟩, ⟨35, true, (64687/125000)⟩, ⟨178, true, (83593/500000)⟩, ⟨237, true, (150661/1000000)⟩, ⟨17, true, (37171/250000)⟩, ⟨179, true, (18129/125000)⟩, ⟨256, false, (17857/50000)⟩, ⟨568, true, (24851/100000)⟩, ⟨356, true, (4173/15625)⟩, ⟨156, true, (189977/1000000)⟩, ⟨146, true, (219631/1000000)⟩, ⟨368, true, (162221/1000000)⟩, ⟨135, false, (42059/62500)⟩, ⟨134, false, (329733/500000)⟩, ⟨589, true, (212543/1000000)⟩, ⟨158, true, (257647/1000000)⟩, ⟨149, false, (518173/1000000)⟩, ⟨147, true, (116143/1000000)⟩, ⟨256, true, (35623/250000)⟩, ⟨149, true, (102023/500000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨246, false, (97211/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨259, false, (724173/1000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 35, 38, 41, 43, 44, 46, 48, 49, 51, 52, 53, 54, 55, 57, 64, 67, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 66, [44, 88, 3, 0, 12, 87, 38], ⟨69, true, (2911/25000)⟩⟩, ⟨.polynomial 85, [20, 5, 19, 25, 78, 15, 39], ⟨58, true, (70019/200000)⟩⟩, ⟨.polynomial 67, [18, 92, 0, 85, 26, 45, 66], ⟨268, true, (119593/1000000)⟩⟩, ⟨.polynomial 68, [22, 84, 21, 86, 82, 46, 40], ⟨246, true, (94187/500000)⟩⟩, ⟨.polynomial 28, [22, 84, 74, 0, 21, 85, 35], ⟨149, true, (211209/1000000)⟩⟩, ⟨.polynomial 28, [23, 85, 75, 1, 22, 86, 46], ⟨256, true, (145571/1000000)⟩⟩, ⟨.polynomial 86, [46, 86, 45, 87, 76, 3, 37], ⟨189, true, (7679/50000)⟩⟩, ⟨.polynomial 87, [33, 18, 23, 13, 31, 25, 45], ⟨58, true, (359917/1000000)⟩⟩]
def state33 : List Endpoint := [⟨58, true, (359917/1000000)⟩, ⟨189, true, (7679/50000)⟩, ⟨256, true, (145571/1000000)⟩, ⟨149, true, (211209/1000000)⟩, ⟨246, true, (94187/500000)⟩, ⟨268, true, (119593/1000000)⟩, ⟨58, true, (70019/200000)⟩, ⟨69, true, (2911/25000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 71, [34, 50, 13, 21, 97, 82, 45], ⟨47, true, (18809/125000)⟩⟩, ⟨.polynomial 72, [31, 80, 79, 11, 29, 83, 67], ⟨147, true, (119721/1000000)⟩⟩, ⟨.polynomial 36, [61, 19, 33, 86, 94, 84, 48], ⟨257, true, (64317/500000)⟩⟩, ⟨.polynomial 37, [88, 96, 16, 47, 100, 43, 75], ⟨168, true, (150343/1000000)⟩⟩, ⟨.polynomial 73, [31, 42, 89, 83, 91, 19, 66], ⟨379, true, (48187/200000)⟩⟩, ⟨.polynomial 88, [101, 14, 46], ⟨35, true, (131023/250000)⟩⟩, ⟨.polynomial 40, [5, 24, 88], ⟨45, true, (197839/500000)⟩⟩, ⟨.polynomial 41, [17, 4, 89], ⟨245, true, (196727/500000)⟩⟩]
def state34 : List Endpoint := [⟨245, true, (196727/500000)⟩, ⟨45, true, (197839/500000)⟩, ⟨35, true, (131023/250000)⟩, ⟨379, true, (48187/200000)⟩, ⟨168, true, (150343/1000000)⟩, ⟨257, true, (64317/500000)⟩, ⟨147, true, (119721/1000000)⟩, ⟨47, true, (18809/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 89, [12, 97, 51], ⟨124, true, (100201/200000)⟩⟩, ⟨.polynomial 74, [11, 98, 51], ⟨125, true, (107137/250000)⟩⟩, ⟨.polynomial 92, [77, 38, 67], ⟨259, false, (9031/12500)⟩⟩, ⟨.polynomial 42, [100, 16, 7], ⟨128, true, (45367/125000)⟩⟩, ⟨.polynomial 44, [33, 96, 94], ⟨345, true, (83053/250000)⟩⟩, ⟨.polynomial 75, [58, 29, 70], ⟨139, false, (637863/1000000)⟩⟩, ⟨.polynomial 45, [96, 12, 31], ⟨145, true, (172749/500000)⟩⟩, ⟨.polynomial 90, [77, 40, 72], ⟨149, false, (258819/500000)⟩⟩]
def state35 : List Endpoint := [⟨149, false, (258819/500000)⟩, ⟨145, true, (172749/500000)⟩, ⟨139, false, (637863/1000000)⟩, ⟨345, true, (83053/250000)⟩, ⟨128, true, (45367/125000)⟩, ⟨259, false, (9031/12500)⟩, ⟨125, true, (107137/250000)⟩, ⟨124, true, (100201/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 46, [98, 95, 31], ⟨459, true, (281247/1000000)⟩⟩, ⟨.polynomial 77, [2, 75], ⟨158, true, (261403/1000000)⟩⟩, ⟨.polynomial 78, [1, 76], ⟨589, true, (21279/100000)⟩⟩, ⟨.polynomial 47, [11, 77], ⟨258, true, (148843/500000)⟩⟩, ⟨.polynomial 48, [5], ⟨134, false, (327251/500000)⟩⟩, ⟨.polynomial 49, [8], ⟨135, false, (166947/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [99, 26, 30, 120, 54, 112, 108], ⟨368, true, (16741/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [99, 25, 32, 121, 117, 51, 101], ⟨169, true, (152819/1000000)⟩⟩]
def state36 : List Endpoint := [⟨169, true, (152819/1000000)⟩, ⟨368, true, (16741/100000)⟩, ⟨135, false, (166947/250000)⟩, ⟨134, false, (327251/500000)⟩, ⟨258, true, (148843/500000)⟩, ⟨589, true, (21279/100000)⟩, ⟨158, true, (261403/1000000)⟩, ⟨459, true, (281247/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨169, true, (152819/1000000)⟩, ⟨368, true, (16741/100000)⟩, ⟨135, false, (166947/250000)⟩, ⟨134, false, (327251/500000)⟩, ⟨258, true, (148843/500000)⟩, ⟨589, true, (21279/100000)⟩, ⟨158, true, (261403/1000000)⟩, ⟨459, true, (281247/1000000)⟩, ⟨149, false, (258819/500000)⟩, ⟨145, true, (172749/500000)⟩, ⟨139, false, (637863/1000000)⟩, ⟨345, true, (83053/250000)⟩, ⟨128, true, (45367/125000)⟩, ⟨259, false, (9031/12500)⟩, ⟨125, true, (107137/250000)⟩, ⟨124, true, (100201/200000)⟩, ⟨45, true, (197839/500000)⟩, ⟨35, true, (131023/250000)⟩, ⟨379, true, (48187/200000)⟩, ⟨257, true, (64317/500000)⟩, ⟨147, true, (119721/1000000)⟩, ⟨47, true, (18809/125000)⟩, ⟨58, true, (359917/1000000)⟩, ⟨189, true, (7679/50000)⟩, ⟨256, true, (145571/1000000)⟩, ⟨149, true, (211209/1000000)⟩, ⟨246, true, (94187/500000)⟩, ⟨268, true, (119593/1000000)⟩, ⟨69, true, (2911/25000)⟩, ⟨46, true, (104369/1000000)⟩, ⟨56, true, (8201/50000)⟩, ⟨247, true, (8591/50000)⟩, ⟨15, true, (104021/1000000)⟩, ⟨14, true, (26263/125000)⟩, ⟨359, true, (284081/1000000)⟩, ⟨57, true, (76103/500000)⟩, ⟨148, true, (144049/1000000)⟩, ⟨349, true, (176621/500000)⟩, ⟨347, true, (36553/250000)⟩, ⟨235, true, (103327/500000)⟩, ⟨129, true, (167479/500000)⟩, ⟨127, true, (202747/500000)⟩, ⟨37, true, (51401/125000)⟩, ⟨178, true, (83593/500000)⟩, ⟨237, true, (150661/1000000)⟩, ⟨17, true, (37171/250000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨246, false, (97211/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 37, 38, 40, 42, 43, 44, 45, 47, 52, 53, 57, 59, 60, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 27, 85, 90, 33, 15, 36], ⟨146, true, (113059/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [68, 28, 86, 91, 33, 15, 7], ⟨156, true, (193521/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [69, 29, 87, 92, 47, 43, 45], ⟨167, true, (99907/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [69, 83, 31, 93, 20, 42, 37], ⟨356, true, (68369/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [70, 84, 32, 94, 46, 48, 22], ⟨367, true, (210029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [71, 85, 33, 95, 27, 9, 10], ⟨568, true, (10227/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [69, 7, 91, 94, 74, 45, 10], ⟨256, false, (11083/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [69, 81, 42, 28, 96, 10, 9], ⟨137, false, (537247/1000000)⟩⟩]
def state37 : List Endpoint := [⟨137, false, (537247/1000000)⟩, ⟨256, false, (11083/31250)⟩, ⟨568, true, (10227/40000)⟩, ⟨367, true, (210029/1000000)⟩, ⟨356, true, (68369/250000)⟩, ⟨167, true, (99907/500000)⟩, ⟨156, true, (193521/1000000)⟩, ⟨146, true, (113059/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [69, 82, 27, 39, 48, 33, 78], ⟨179, true, (2307/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [67, 9, 89, 90, 61, 88, 46], ⟨346, true, (39473/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [67, 84, 86, 48, 27, 26], ⟨57, true, (19379/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [68, 85, 87, 49, 100, 44, 43], ⟨17, true, (30279/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [69, 86, 88, 50, 89, 21], ⟨157, true, (66707/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [70, 87, 89, 51, 47, 20], ⟨579, true, (95289/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [69, 1, 34, 88, 66, 53, 98], ⟨237, true, (152479/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [70, 2, 35, 89, 75, 74], ⟨127, false, (354327/500000)⟩⟩]
def state38 : List Endpoint := [⟨127, false, (354327/500000)⟩, ⟨237, true, (152479/1000000)⟩, ⟨579, true, (95289/1000000)⟩, ⟨157, true, (66707/500000)⟩, ⟨17, true, (30279/200000)⟩, ⟨57, true, (19379/125000)⟩, ⟨346, true, (39473/200000)⟩, ⟨179, true, (2307/15625)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [71, 3, 36, 90, 27, 95], ⟨347, true, (29713/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [71, 3, 88, 91, 46, 47, 45], ⟨67, true, (59557/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [72, 4, 89, 92, 44, 42, 98], ⟨267, true, (61949/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [73, 5, 90, 93, 55, 25, 42], ⟨178, true, (34027/200000)⟩⟩, ⟨.polynomial 79, [108, 49, 10], ⟨34, true, (197367/500000)⟩⟩, ⟨.polynomial 80, [109, 51, 17], ⟨35, true, (8289/15625)⟩⟩, ⟨.polynomial 54, [110, 4, 17], ⟨37, true, (422143/1000000)⟩⟩, ⟨.polynomial 55, [111, 108, 24], ⟨38, true, (35341/100000)⟩⟩]
def state39 : List Endpoint := [⟨38, true, (35341/100000)⟩, ⟨37, true, (422143/1000000)⟩, ⟨35, true, (8289/15625)⟩, ⟨34, true, (197367/500000)⟩, ⟨178, true, (34027/200000)⟩, ⟨267, true, (61949/500000)⟩, ⟨67, true, (59557/500000)⟩, ⟨347, true, (29713/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 56, [45, 13, 98], ⟨45, true, (49813/125000)⟩⟩, ⟨.polynomial 91, [51, 106, 24], ⟨124, true, (126873/250000)⟩⟩, ⟨.polynomial 0, [50, 107, 24], ⟨125, true, (108023/250000)⟩⟩, ⟨.polynomial 58, [108, 8, 24], ⟨127, true, (52089/125000)⟩⟩, ⟨.polynomial 59, [109, 108, 28], ⟨129, true, (338819/1000000)⟩⟩, ⟨.polynomial 1, [12, 105, 103], ⟨345, true, (66913/200000)⟩⟩, ⟨.polynomial 60, [104, 50, 17], ⟨145, true, (69227/200000)⟩⟩, ⟨.polynomial 61, [105, 102, 17], ⟨459, true, (281289/1000000)⟩⟩]
def state40 : List Endpoint := [⟨459, true, (281289/1000000)⟩, ⟨145, true, (69227/200000)⟩, ⟨345, true, (66913/200000)⟩, ⟨129, true, (338819/1000000)⟩, ⟨127, true, (52089/125000)⟩, ⟨125, true, (108023/250000)⟩, ⟨124, true, (126873/250000)⟩, ⟨45, true, (49813/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨459, true, (281289/1000000)⟩, ⟨145, true, (69227/200000)⟩, ⟨345, true, (66913/200000)⟩, ⟨129, true, (338819/1000000)⟩, ⟨127, true, (52089/125000)⟩, ⟨125, true, (108023/250000)⟩, ⟨124, true, (126873/250000)⟩, ⟨45, true, (49813/125000)⟩, ⟨38, true, (35341/100000)⟩, ⟨37, true, (422143/1000000)⟩, ⟨35, true, (8289/15625)⟩, ⟨34, true, (197367/500000)⟩, ⟨178, true, (34027/200000)⟩, ⟨67, true, (59557/500000)⟩, ⟨127, false, (354327/500000)⟩, ⟨237, true, (152479/1000000)⟩, ⟨17, true, (30279/200000)⟩, ⟨179, true, (2307/15625)⟩, ⟨137, false, (537247/1000000)⟩, ⟨256, false, (11083/31250)⟩, ⟨568, true, (10227/40000)⟩, ⟨356, true, (68369/250000)⟩, ⟨146, true, (113059/500000)⟩, ⟨368, true, (16741/100000)⟩, ⟨135, false, (166947/250000)⟩, ⟨134, false, (327251/500000)⟩, ⟨149, false, (258819/500000)⟩, ⟨139, false, (637863/1000000)⟩, ⟨128, true, (45367/125000)⟩, ⟨259, false, (9031/12500)⟩, ⟨379, true, (48187/200000)⟩, ⟨257, true, (64317/500000)⟩, ⟨147, true, (119721/1000000)⟩, ⟨47, true, (18809/125000)⟩, ⟨58, true, (359917/1000000)⟩, ⟨256, true, (145571/1000000)⟩, ⟨149, true, (211209/1000000)⟩, ⟨46, true, (104369/1000000)⟩, ⟨15, true, (104021/1000000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨246, false, (97211/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 20, 23, 24, 25, 26, 28, 31, 33, 34, 35, 40, 42, 44, 45, 50, 51, 52, 53, 54, 56, 57, 61, 64, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 2, [82, 34, 8, 38, 57], ⟨18, true, (80759/500000)⟩⟩, ⟨.polynomial 6, [11, 72, 9, 3, 59], ⟨358, true, (106869/500000)⟩⟩, ⟨.polynomial 7, [47, 72, 79, 4, 27], ⟨235, true, (26201/125000)⟩⟩, ⟨.polynomial 82, [14, 68, 36, 74, 49], ⟨48, true, (17329/125000)⟩⟩, ⟨.polynomial 11, [6, 36, 76, 71, 52], ⟨347, true, (74539/500000)⟩⟩, ⟨.polynomial 12, [7, 41, 77, 5, 53], ⟨349, true, (359049/1000000)⟩⟩, ⟨.polynomial 13, [78, 71, 77, 38, 52], ⟨148, true, (144959/1000000)⟩⟩, ⟨.polynomial 14, [17, 74, 14, 76, 57], ⟨57, true, (39147/250000)⟩⟩]
def state41 : List Endpoint := [⟨57, true, (39147/250000)⟩, ⟨148, true, (144959/1000000)⟩, ⟨349, true, (359049/1000000)⟩, ⟨347, true, (74539/500000)⟩, ⟨48, true, (17329/125000)⟩, ⟨235, true, (26201/125000)⟩, ⟨358, true, (106869/500000)⟩, ⟨18, true, (80759/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 15, [15, 71, 46, 8, 56], ⟨59, true, (120663/1000000)⟩⟩, ⟨.polynomial 17, [79, 76, 78, 10, 59], ⟨157, true, (133521/1000000)⟩⟩, ⟨.polynomial 18, [12, 73, 80, 10, 58], ⟨359, true, (284869/1000000)⟩⟩, ⟨.polynomial 19, [80, 11, 0, 78, 61], ⟨579, true, (95429/1000000)⟩⟩, ⟨.polynomial 20, [94, 13, 50, 84, 36], ⟨14, true, (214767/1000000)⟩⟩, ⟨.polynomial 21, [95, 76, 92, 83, 40], ⟨15, true, (52853/500000)⟩⟩, ⟨.polynomial 63, [91, 50, 17, 86, 67], ⟨139, true, (243459/1000000)⟩⟩, ⟨.polynomial 93, [43, 32, 18, 27, 29], ⟨189, true, (156961/1000000)⟩⟩]
def state42 : List Endpoint := [⟨189, true, (156961/1000000)⟩, ⟨139, true, (243459/1000000)⟩, ⟨15, true, (52853/500000)⟩, ⟨14, true, (214767/1000000)⟩, ⟨579, true, (95429/1000000)⟩, ⟨359, true, (284869/1000000)⟩, ⟨157, true, (133521/1000000)⟩, ⟨59, true, (120663/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 84, [47, 48, 20, 83, 55], ⟨247, true, (35567/200000)⟩⟩, ⟨.polynomial 64, [19, 97, 18, 98, 87, 54, 42], ⟨56, true, (33569/200000)⟩⟩, ⟨.polynomial 65, [20, 96, 84, 99, 89, 0, 67], ⟨46, true, (13203/125000)⟩⟩, ⟨.polynomial 94, [36, 100, 49, 99, 4, 32, 37], ⟨69, true, (121243/1000000)⟩⟩, ⟨.polynomial 95, [25, 98, 94, 54, 55, 19, 80], ⟨156, true, (38809/200000)⟩⟩, ⟨.polynomial 85, [23, 20, 22, 29, 91, 17, 46], ⟨58, true, (363937/1000000)⟩⟩, ⟨.polynomial 67, [20, 105, 0, 98, 30, 57, 79], ⟨268, true, (12383/100000)⟩⟩, ⟨.polynomial 68, [25, 97, 24, 99, 95, 58, 47], ⟨246, true, (192973/1000000)⟩⟩]
def state43 : List Endpoint := [⟨246, true, (192973/1000000)⟩, ⟨268, true, (12383/100000)⟩, ⟨58, true, (363937/1000000)⟩, ⟨156, true, (38809/200000)⟩, ⟨69, true, (121243/1000000)⟩, ⟨46, true, (13203/125000)⟩, ⟨56, true, (33569/200000)⟩, ⟨247, true, (35567/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 69, [96, 97, 60, 100, 18, 98, 66], ⟨139, true, (122051/500000)⟩⟩, ⟨.polynomial 28, [26, 98, 88, 1, 25, 99, 44], ⟨149, true, (215129/1000000)⟩⟩, ⟨.polynomial 28, [27, 99, 89, 2, 26, 100, 52], ⟨256, true, (73697/500000)⟩⟩, ⟨.polynomial 70, [34, 2, 27, 109, 18, 99, 51], ⟨49, true, (172283/500000)⟩⟩, ⟨.polynomial 96, [28, 37, 19, 23, 0, 97, 83], ⟨379, true, (61151/250000)⟩⟩, ⟨.polynomial 87, [39, 22, 27, 16, 37, 30, 54], ⟨58, true, (374531/1000000)⟩⟩, ⟨.polynomial 71, [40, 62, 16, 25, 112, 97, 54], ⟨47, true, (3939/25000)⟩⟩, ⟨.polynomial 72, [36, 95, 94, 14, 34, 98, 71], ⟨259, true, (305903/1000000)⟩⟩]
def state44 : List Endpoint := [⟨259, true, (305903/1000000)⟩, ⟨47, true, (3939/25000)⟩, ⟨58, true, (374531/1000000)⟩, ⟨379, true, (61151/250000)⟩, ⟨49, true, (172283/500000)⟩, ⟨256, true, (73697/500000)⟩, ⟨149, true, (215129/1000000)⟩, ⟨139, true, (122051/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨259, true, (305903/1000000)⟩, ⟨47, true, (3939/25000)⟩, ⟨58, true, (374531/1000000)⟩, ⟨379, true, (61151/250000)⟩, ⟨256, true, (73697/500000)⟩, ⟨149, true, (215129/1000000)⟩, ⟨246, true, (192973/1000000)⟩, ⟨268, true, (12383/100000)⟩, ⟨156, true, (38809/200000)⟩, ⟨69, true, (121243/1000000)⟩, ⟨46, true, (13203/125000)⟩, ⟨56, true, (33569/200000)⟩, ⟨247, true, (35567/200000)⟩, ⟨189, true, (156961/1000000)⟩, ⟨15, true, (52853/500000)⟩, ⟨14, true, (214767/1000000)⟩, ⟨579, true, (95429/1000000)⟩, ⟨359, true, (284869/1000000)⟩, ⟨157, true, (133521/1000000)⟩, ⟨57, true, (39147/250000)⟩, ⟨148, true, (144959/1000000)⟩, ⟨347, true, (74539/500000)⟩, ⟨235, true, (26201/125000)⟩, ⟨459, true, (281289/1000000)⟩, ⟨129, true, (338819/1000000)⟩, ⟨127, true, (52089/125000)⟩, ⟨125, true, (108023/250000)⟩, ⟨124, true, (126873/250000)⟩, ⟨38, true, (35341/100000)⟩, ⟨37, true, (422143/1000000)⟩, ⟨178, true, (34027/200000)⟩, ⟨237, true, (152479/1000000)⟩, ⟨17, true, (30279/200000)⟩, ⟨568, true, (10227/40000)⟩, ⟨356, true, (68369/250000)⟩, ⟨146, true, (113059/500000)⟩, ⟨368, true, (16741/100000)⟩, ⟨135, false, (166947/250000)⟩, ⟨134, false, (327251/500000)⟩, ⟨259, false, (9031/12500)⟩, ⟨157, false, (304519/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 29, 32, 35, 36, 37, 38, 40, 41, 44, 47, 48, 52, 53, 54, 55, 56, 57, 61, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 72, [26, 64, 63, 12, 24, 67, 39], ⟨147, true, (977/8000)⟩⟩, ⟨.polynomial 36, [46, 19, 28, 70, 78, 68, 39], ⟨257, true, (131809/1000000)⟩⟩, ⟨.polynomial 37, [72, 80, 16, 38, 84, 35, 59], ⟨168, true, (30733/200000)⟩⟩, ⟨.polynomial 88, [84, 14, 37], ⟨35, true, (534321/1000000)⟩⟩, ⟨.polynomial 40, [5, 23, 71], ⟨45, true, (101787/250000)⟩⟩, ⟨.polynomial 41, [17, 3, 72], ⟨245, true, (100661/250000)⟩⟩, ⟨.polynomial 89, [12, 80, 41], ⟨124, true, (512091/1000000)⟩⟩, ⟨.polynomial 74, [11, 81, 15], ⟨125, true, (434439/1000000)⟩⟩]
def state45 : List Endpoint := [⟨125, true, (434439/1000000)⟩, ⟨124, true, (512091/1000000)⟩, ⟨245, true, (100661/250000)⟩, ⟨45, true, (101787/250000)⟩, ⟨35, true, (534321/1000000)⟩, ⟨168, true, (30733/200000)⟩, ⟨257, true, (131809/1000000)⟩, ⟨147, true, (977/8000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 92, [60, 32, 51], ⟨259, false, (718619/1000000)⟩⟩, ⟨.polynomial 42, [83, 16, 6], ⟨128, true, (74099/200000)⟩⟩, ⟨.polynomial 44, [31, 79, 77], ⟨345, true, (167539/500000)⟩⟩, ⟨.polynomial 75, [48, 28, 54], ⟨139, false, (631919/1000000)⟩⟩, ⟨.polynomial 45, [79, 11, 30], ⟨145, true, (174323/500000)⟩⟩, ⟨.polynomial 90, [61, 36, 56], ⟨149, false, (258673/500000)⟩⟩, ⟨.polynomial 46, [81, 78, 30], ⟨459, true, (281429/1000000)⟩⟩, ⟨.polynomial 77, [2, 59], ⟨158, true, (32973/125000)⟩⟩]
def state46 : List Endpoint := [⟨158, true, (32973/125000)⟩, ⟨459, true, (281429/1000000)⟩, ⟨149, false, (258673/500000)⟩, ⟨145, true, (174323/500000)⟩, ⟨139, false, (631919/1000000)⟩, ⟨345, true, (167539/500000)⟩, ⟨128, true, (74099/200000)⟩, ⟨259, false, (718619/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 78, [1, 60], ⟨589, true, (3327/15625)⟩⟩, ⟨.polynomial 47, [11, 61], ⟨258, true, (304639/1000000)⟩⟩, ⟨.polynomial 48, [5], ⟨134, false, (325677/500000)⟩⟩, ⟨.polynomial 49, [8], ⟨135, false, (332461/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [82, 26, 30, 103, 48, 95, 91], ⟨368, true, (21347/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [82, 25, 32, 104, 100, 45, 84], ⟨169, true, (155191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 29, 100, 105, 37, 15, 42], ⟨146, true, (46081/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [83, 30, 101, 106, 37, 15, 7], ⟨156, true, (49029/250000)⟩⟩]
def state47 : List Endpoint := [⟨156, true, (49029/250000)⟩, ⟨146, true, (46081/200000)⟩, ⟨169, true, (155191/1000000)⟩, ⟨368, true, (21347/125000)⟩, ⟨135, false, (332461/500000)⟩, ⟨134, false, (325677/500000)⟩, ⟨258, true, (304639/1000000)⟩, ⟨589, true, (3327/15625)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [84, 31, 102, 107, 56, 49, 54], ⟨167, true, (4083/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [84, 98, 34, 108, 21, 47, 42], ⟨356, true, (138647/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [85, 99, 35, 109, 55, 57, 29], ⟨367, true, (213703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [86, 100, 36, 110, 29, 9, 10], ⟨568, true, (260509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [84, 7, 106, 109, 89, 50, 10], ⟨256, false, (176493/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [84, 96, 48, 30, 111, 10, 9], ⟨137, false, (534619/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [84, 97, 28, 42, 54, 35, 93], ⟨179, true, (74731/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [81, 98, 100, 52, 27, 26], ⟨57, true, (15869/100000)⟩⟩]
def state48 : List Endpoint := [⟨57, true, (15869/100000)⟩, ⟨179, true, (74731/500000)⟩, ⟨137, false, (534619/1000000)⟩, ⟨256, false, (176493/500000)⟩, ⟨568, true, (260509/1000000)⟩, ⟨367, true, (213703/1000000)⟩, ⟨356, true, (138647/500000)⟩, ⟨167, true, (4083/20000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [82, 99, 101, 53, 114, 47, 46], ⟨17, true, (76649/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [83, 100, 102, 54, 103, 20], ⟨157, true, (26789/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [84, 101, 103, 55, 51, 19], ⟨579, true, (95453/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [83, 1, 34, 102, 80, 57, 112], ⟨237, true, (153609/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [84, 2, 35, 103, 89, 88], ⟨127, false, (70839/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [85, 3, 36, 104, 26, 109], ⟨347, true, (30131/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [85, 3, 102, 105, 48, 49, 47], ⟨67, true, (60813/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [86, 4, 103, 106, 45, 43, 112], ⟨267, true, (62639/500000)⟩⟩]
def state49 : List Endpoint := [⟨267, true, (62639/500000)⟩, ⟨67, true, (60813/500000)⟩, ⟨347, true, (30131/200000)⟩, ⟨127, false, (70839/100000)⟩, ⟨237, true, (153609/1000000)⟩, ⟨579, true, (95453/1000000)⟩, ⟨157, true, (26789/200000)⟩, ⟨17, true, (76649/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨267, true, (62639/500000)⟩, ⟨67, true, (60813/500000)⟩, ⟨347, true, (30131/200000)⟩, ⟨127, false, (70839/100000)⟩, ⟨237, true, (153609/1000000)⟩, ⟨579, true, (95453/1000000)⟩, ⟨157, true, (26789/200000)⟩, ⟨17, true, (76649/500000)⟩, ⟨57, true, (15869/100000)⟩, ⟨179, true, (74731/500000)⟩, ⟨137, false, (534619/1000000)⟩, ⟨256, false, (176493/500000)⟩, ⟨568, true, (260509/1000000)⟩, ⟨367, true, (213703/1000000)⟩, ⟨356, true, (138647/500000)⟩, ⟨167, true, (4083/20000)⟩, ⟨156, true, (49029/250000)⟩, ⟨146, true, (46081/200000)⟩, ⟨169, true, (155191/1000000)⟩, ⟨368, true, (21347/125000)⟩, ⟨135, false, (332461/500000)⟩, ⟨134, false, (325677/500000)⟩, ⟨158, true, (32973/125000)⟩, ⟨149, false, (258673/500000)⟩, ⟨139, false, (631919/1000000)⟩, ⟨128, true, (74099/200000)⟩, ⟨259, false, (718619/1000000)⟩, ⟨257, true, (131809/1000000)⟩, ⟨147, true, (977/8000)⟩, ⟨259, true, (305903/1000000)⟩, ⟨47, true, (3939/25000)⟩, ⟨58, true, (374531/1000000)⟩, ⟨379, true, (61151/250000)⟩, ⟨256, true, (73697/500000)⟩, ⟨149, true, (215129/1000000)⟩, ⟨246, true, (192973/1000000)⟩, ⟨46, true, (13203/125000)⟩, ⟨56, true, (33569/200000)⟩, ⟨189, true, (156961/1000000)⟩, ⟨15, true, (52853/500000)⟩, ⟨148, true, (144959/1000000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 28, 30, 31, 38, 39, 40, 41, 42, 43, 44, 45, 46, 50, 51, 53, 54, 60, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [48, 5, 65, 68, 40, 22, 38], ⟨178, true, (34371/200000)⟩⟩, ⟨.polynomial 80, [83, 38, 15], ⟨35, true, (538139/1000000)⟩⟩, ⟨.polynomial 54, [84, 3, 15], ⟨37, true, (428329/1000000)⟩⟩, ⟨.polynomial 55, [85, 82, 22], ⟨38, true, (44597/125000)⟩⟩, ⟨.polynomial 56, [34, 12, 72], ⟨45, true, (1637/4000)⟩⟩, ⟨.polynomial 91, [40, 80, 22], ⟨124, true, (258189/500000)⟩⟩, ⟨.polynomial 0, [39, 81, 22], ⟨125, true, (43651/100000)⟩⟩, ⟨.polynomial 58, [82, 7, 22], ⟨127, true, (105607/250000)⟩⟩]
def state50 : List Endpoint := [⟨127, true, (105607/250000)⟩, ⟨125, true, (43651/100000)⟩, ⟨124, true, (258189/500000)⟩, ⟨45, true, (1637/4000)⟩, ⟨38, true, (44597/125000)⟩, ⟨37, true, (428329/1000000)⟩, ⟨35, true, (538139/1000000)⟩, ⟨178, true, (34371/200000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 59, [83, 82, 26], ⟨129, true, (341191/1000000)⟩⟩, ⟨.polynomial 1, [11, 79, 77], ⟨345, true, (67331/200000)⟩⟩, ⟨.polynomial 60, [78, 38, 16], ⟨145, true, (34907/100000)⟩⟩, ⟨.polynomial 61, [79, 76, 16], ⟨459, true, (281453/1000000)⟩⟩, ⟨.polynomial 2, [95, 43, 8, 51, 70], ⟨18, true, (167439/1000000)⟩⟩, ⟨.polynomial 6, [11, 85, 9, 3, 72], ⟨358, true, (27129/125000)⟩⟩, ⟨.polynomial 7, [60, 85, 92, 4, 35], ⟨235, true, (52879/250000)⟩⟩, ⟨.polynomial 11, [5, 43, 88, 83, 64], ⟨347, true, (30201/200000)⟩⟩]
def state51 : List Endpoint := [⟨347, true, (30201/200000)⟩, ⟨235, true, (52879/250000)⟩, ⟨358, true, (27129/125000)⟩, ⟨18, true, (167439/1000000)⟩, ⟨459, true, (281453/1000000)⟩, ⟨145, true, (34907/100000)⟩, ⟨345, true, (67331/200000)⟩, ⟨129, true, (341191/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 12, [6, 50, 89, 4, 65], ⟨349, true, (362387/1000000)⟩⟩, ⟨.polynomial 13, [90, 83, 89, 45, 64], ⟨148, true, (14557/100000)⟩⟩, ⟨.polynomial 14, [16, 86, 13, 88, 69], ⟨57, true, (19961/125000)⟩⟩, ⟨.polynomial 15, [14, 83, 58, 7, 68], ⟨59, true, (987/8000)⟩⟩, ⟨.polynomial 17, [91, 88, 90, 9, 71], ⟨157, true, (2094/15625)⟩⟩, ⟨.polynomial 18, [11, 85, 92, 9, 70], ⟨359, true, (57071/200000)⟩⟩, ⟨.polynomial 19, [92, 10, 0, 90, 73], ⟨579, true, (47769/500000)⟩⟩, ⟨.polynomial 20, [106, 12, 62, 96, 43], ⟨14, true, (43613/200000)⟩⟩]
def state52 : List Endpoint := [⟨14, true, (43613/200000)⟩, ⟨579, true, (47769/500000)⟩, ⟨359, true, (57071/200000)⟩, ⟨157, true, (2094/15625)⟩, ⟨59, true, (987/8000)⟩, ⟨57, true, (19961/125000)⟩, ⟨148, true, (14557/100000)⟩, ⟨349, true, (362387/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 21, [107, 88, 104, 95, 48], ⟨15, true, (106701/1000000)⟩⟩, ⟨.polynomial 63, [103, 59, 16, 98, 79], ⟨139, true, (245947/1000000)⟩⟩, ⟨.polynomial 93, [51, 35, 17, 25, 29], ⟨189, true, (80471/500000)⟩⟩, ⟨.polynomial 84, [54, 55, 19, 95, 68], ⟨247, true, (18187/100000)⟩⟩, ⟨.polynomial 64, [18, 109, 17, 110, 99, 64, 49], ⟨56, true, (170233/1000000)⟩⟩, ⟨.polynomial 65, [19, 108, 96, 111, 101, 0, 79], ⟨46, true, (53209/500000)⟩⟩, ⟨.polynomial 94, [39, 112, 62, 111, 4, 31, 40], ⟨69, true, (124503/1000000)⟩⟩, ⟨.polynomial 95, [24, 110, 106, 62, 64, 18, 92], ⟨156, true, (199911/1000000)⟩⟩]
def state53 : List Endpoint := [⟨156, true, (199911/1000000)⟩, ⟨69, true, (124503/1000000)⟩, ⟨46, true, (53209/500000)⟩, ⟨56, true, (170233/1000000)⟩, ⟨247, true, (18187/100000)⟩, ⟨189, true, (80471/500000)⟩, ⟨139, true, (245947/1000000)⟩, ⟨15, true, (106701/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 67, [18, 116, 63, 109, 28, 65, 90], ⟨268, true, (126693/1000000)⟩⟩, ⟨.polynomial 68, [23, 108, 22, 110, 106, 66, 53], ⟨246, true, (97871/500000)⟩⟩, ⟨.polynomial 28, [23, 108, 98, 0, 22, 109, 45], ⟨149, true, (217693/1000000)⟩⟩, ⟨.polynomial 28, [24, 109, 99, 1, 23, 110, 58], ⟨256, true, (37133/250000)⟩⟩, ⟨.polynomial 70, [31, 10, 24, 119, 16, 109, 56], ⟨49, true, (176519/500000)⟩⟩, ⟨.polynomial 97, [101, 114, 28, 51, 66, 106, 90], ⟨369, true, (40729/250000)⟩⟩, ⟨.polynomial 96, [26, 35, 18, 22, 1, 108, 94], ⟨379, true, (2493/10000)⟩⟩, ⟨.polynomial 87, [37, 21, 25, 15, 35, 28, 60], ⟨58, true, (6002/15625)⟩⟩]
def state54 : List Endpoint := [⟨58, true, (6002/15625)⟩, ⟨379, true, (2493/10000)⟩, ⟨369, true, (40729/250000)⟩, ⟨49, true, (176519/500000)⟩, ⟨256, true, (37133/250000)⟩, ⟨149, true, (217693/1000000)⟩, ⟨246, true, (97871/500000)⟩, ⟨268, true, (126693/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨58, true, (6002/15625)⟩, ⟨379, true, (2493/10000)⟩, ⟨369, true, (40729/250000)⟩, ⟨256, true, (37133/250000)⟩, ⟨149, true, (217693/1000000)⟩, ⟨246, true, (97871/500000)⟩, ⟨268, true, (126693/1000000)⟩, ⟨156, true, (199911/1000000)⟩, ⟨69, true, (124503/1000000)⟩, ⟨46, true, (53209/500000)⟩, ⟨56, true, (170233/1000000)⟩, ⟨247, true, (18187/100000)⟩, ⟨189, true, (80471/500000)⟩, ⟨15, true, (106701/1000000)⟩, ⟨14, true, (43613/200000)⟩, ⟨579, true, (47769/500000)⟩, ⟨359, true, (57071/200000)⟩, ⟨157, true, (2094/15625)⟩, ⟨57, true, (19961/125000)⟩, ⟨148, true, (14557/100000)⟩, ⟨349, true, (362387/1000000)⟩, ⟨347, true, (30201/200000)⟩, ⟨235, true, (52879/250000)⟩, ⟨459, true, (281453/1000000)⟩, ⟨129, true, (341191/1000000)⟩, ⟨127, true, (105607/250000)⟩, ⟨125, true, (43651/100000)⟩, ⟨124, true, (258189/500000)⟩, ⟨38, true, (44597/125000)⟩, ⟨37, true, (428329/1000000)⟩, ⟨35, true, (538139/1000000)⟩, ⟨178, true, (34371/200000)⟩, ⟨237, true, (153609/1000000)⟩, ⟨17, true, (76649/500000)⟩, ⟨568, true, (260509/1000000)⟩, ⟨356, true, (138647/500000)⟩, ⟨146, true, (46081/200000)⟩, ⟨368, true, (21347/125000)⟩, ⟨135, false, (332461/500000)⟩, ⟨134, false, (325677/500000)⟩, ⟨259, false, (718619/1000000)⟩, ⟨147, true, (977/8000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 28, 31, 32, 33, 34, 36, 37, 38, 39, 44, 47, 52, 54, 57, 59, 60, 61, 66, 68, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 71, [30, 41, 13, 21, 84, 69, 38], ⟨47, true, (162093/1000000)⟩⟩, ⟨.polynomial 72, [27, 67, 66, 12, 25, 70, 44], ⟨259, true, (154697/500000)⟩⟩, ⟨.polynomial 72, [28, 68, 67, 13, 26, 71, 42], ⟨147, true, (62091/500000)⟩⟩, ⟨.polynomial 36, [50, 20, 30, 74, 82, 72, 42], ⟨257, true, (133789/1000000)⟩⟩, ⟨.polynomial 37, [76, 84, 17, 41, 88, 38, 63], ⟨168, true, (4871/31250)⟩⟩, ⟨.polynomial 88, [88, 15, 40], ⟨35, true, (540527/1000000)⟩⟩, ⟨.polynomial 98, [89, 14, 8], ⟨39, true, (380419/1000000)⟩⟩, ⟨.polynomial 40, [6, 25, 76], ⟨45, true, (414781/1000000)⟩⟩]
def state55 : List Endpoint := [⟨45, true, (414781/1000000)⟩, ⟨39, true, (380419/1000000)⟩, ⟨35, true, (540527/1000000)⟩, ⟨168, true, (4871/31250)⟩, ⟨257, true, (133789/1000000)⟩, ⟨147, true, (62091/500000)⟩, ⟨259, true, (154697/500000)⟩, ⟨47, true, (162093/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 41, [19, 4, 77], ⟨245, true, (408659/1000000)⟩⟩, ⟨.polynomial 89, [14, 85, 45], ⟨124, true, (519147/1000000)⟩⟩, ⟨.polynomial 74, [13, 86, 17], ⟨125, true, (441443/1000000)⟩⟩, ⟨.polynomial 92, [65, 35, 56], ⟨259, false, (716247/1000000)⟩⟩, ⟨.polynomial 42, [88, 18, 7], ⟨128, true, (75113/200000)⟩⟩, ⟨.polynomial 44, [34, 84, 82], ⟨345, true, (67401/200000)⟩⟩, ⟨.polynomial 75, [52, 30, 59], ⟨139, false, (628567/1000000)⟩⟩, ⟨.polynomial 45, [84, 12, 32], ⟨145, true, (175599/500000)⟩⟩]
def state56 : List Endpoint := [⟨145, true, (175599/500000)⟩, ⟨139, false, (628567/1000000)⟩, ⟨345, true, (67401/200000)⟩, ⟨128, true, (75113/200000)⟩, ⟨259, false, (716247/1000000)⟩, ⟨125, true, (441443/1000000)⟩, ⟨124, true, (519147/1000000)⟩, ⟨245, true, (408659/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 90, [66, 39, 61], ⟨149, false, (258591/500000)⟩⟩, ⟨.polynomial 46, [86, 83, 32], ⟨459, true, (140769/500000)⟩⟩, ⟨.polynomial 77, [2, 64], ⟨158, true, (53143/200000)⟩⟩, ⟨.polynomial 78, [1, 65], ⟨589, true, (213011/1000000)⟩⟩, ⟨.polynomial 47, [11, 66], ⟨258, true, (30919/100000)⟩⟩, ⟨.polynomial 48, [5], ⟨134, false, (324401/500000)⟩⟩, ⟨.polynomial 49, [8], ⟨135, false, (132599/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 28, 32, 108, 51, 100, 96], ⟨368, true, (10807/62500)⟩⟩]
def state57 : List Endpoint := [⟨368, true, (10807/62500)⟩, ⟨135, false, (132599/200000)⟩, ⟨134, false, (324401/500000)⟩, ⟨258, true, (30919/100000)⟩, ⟨589, true, (213011/1000000)⟩, ⟨158, true, (53143/200000)⟩, ⟨459, true, (140769/500000)⟩, ⟨149, false, (258591/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [87, 27, 34, 109, 105, 48, 89], ⟨169, true, (39171/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 31, 105, 110, 39, 15, 44], ⟨146, true, (58323/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [88, 32, 106, 111, 59, 51, 57], ⟨167, true, (206727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [88, 102, 35, 112, 21, 49, 43], ⟨356, true, (279689/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [89, 103, 36, 113, 57, 60, 29], ⟨367, true, (216293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [90, 104, 37, 114, 29, 8, 9], ⟨568, true, (131879/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [88, 6, 110, 113, 93, 52, 9], ⟨256, false, (43987/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [88, 100, 49, 30, 115, 9, 8], ⟨137, false, (266373/500000)⟩⟩]
def state58 : List Endpoint := [⟨137, false, (266373/500000)⟩, ⟨256, false, (43987/125000)⟩, ⟨568, true, (131879/500000)⟩, ⟨367, true, (216293/1000000)⟩, ⟨356, true, (279689/1000000)⟩, ⟨167, true, (206727/1000000)⟩, ⟨146, true, (58323/250000)⟩, ⟨169, true, (39171/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [88, 101, 28, 43, 30, 14], ⟨579, true, (9629/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [89, 102, 29, 44, 57, 37, 98], ⟨179, true, (150629/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [87, 9, 109, 110, 81, 108, 54], ⟨346, true, (99429/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [87, 104, 106, 56, 29, 27], ⟨57, true, (161023/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [88, 105, 107, 57, 120, 50, 49], ⟨17, true, (77257/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [89, 106, 108, 58, 109, 21], ⟨157, true, (43/320)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [88, 0, 35, 107, 85, 60, 117], ⟨237, true, (154457/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [89, 1, 36, 108, 94, 93], ⟨127, false, (177041/250000)⟩⟩]
def state59 : List Endpoint := [⟨127, false, (177041/250000)⟩, ⟨237, true, (154457/1000000)⟩, ⟨157, true, (43/320)⟩, ⟨17, true, (77257/500000)⟩, ⟨57, true, (161023/1000000)⟩, ⟨346, true, (99429/500000)⟩, ⟨179, true, (150629/1000000)⟩, ⟨579, true, (9629/100000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨127, false, (177041/250000)⟩, ⟨237, true, (154457/1000000)⟩, ⟨157, true, (43/320)⟩, ⟨17, true, (77257/500000)⟩, ⟨57, true, (161023/1000000)⟩, ⟨346, true, (99429/500000)⟩, ⟨179, true, (150629/1000000)⟩, ⟨579, true, (9629/100000)⟩, ⟨137, false, (266373/500000)⟩, ⟨256, false, (43987/125000)⟩, ⟨568, true, (131879/500000)⟩, ⟨367, true, (216293/1000000)⟩, ⟨356, true, (279689/1000000)⟩, ⟨167, true, (206727/1000000)⟩, ⟨146, true, (58323/250000)⟩, ⟨169, true, (39171/250000)⟩, ⟨368, true, (10807/62500)⟩, ⟨135, false, (132599/200000)⟩, ⟨134, false, (324401/500000)⟩, ⟨158, true, (53143/200000)⟩, ⟨149, false, (258591/500000)⟩, ⟨139, false, (628567/1000000)⟩, ⟨345, true, (67401/200000)⟩, ⟨128, true, (75113/200000)⟩, ⟨259, false, (716247/1000000)⟩, ⟨125, true, (441443/1000000)⟩, ⟨39, true, (380419/1000000)⟩, ⟨257, true, (133789/1000000)⟩, ⟨147, true, (62091/500000)⟩, ⟨259, true, (154697/500000)⟩, ⟨47, true, (162093/1000000)⟩, ⟨58, true, (6002/15625)⟩, ⟨379, true, (2493/10000)⟩, ⟨256, true, (37133/250000)⟩, ⟨149, true, (217693/1000000)⟩, ⟨246, true, (97871/500000)⟩, ⟨69, true, (124503/1000000)⟩, ⟨46, true, (53209/500000)⟩, ⟨56, true, (170233/1000000)⟩, ⟨189, true, (80471/500000)⟩, ⟨15, true, (106701/1000000)⟩, ⟨359, true, (57071/200000)⟩, ⟨148, true, (14557/100000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 25, 26, 27, 28, 29, 33, 36, 37, 38, 39, 40, 41, 43, 44, 45, 48, 49, 50, 52, 53, 56, 59, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [51, 2, 28, 69, 22, 74], ⟨347, true, (19043/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [51, 8, 67, 70, 38, 39, 37], ⟨67, true, (24651/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [52, 9, 68, 71, 37, 35, 77], ⟨267, true, (63143/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [53, 10, 69, 72, 45, 22, 42], ⟨178, true, (17343/100000)⟩⟩, ⟨.polynomial 79, [87, 41, 9], ⟨34, true, (99569/250000)⟩⟩, ⟨.polynomial 80, [88, 43, 17], ⟨35, true, (271461/500000)⟩⟩, ⟨.polynomial 54, [89, 4, 17], ⟨37, true, (108137/250000)⟩⟩, ⟨.polynomial 55, [90, 87, 23], ⟨38, true, (5608/15625)⟩⟩]
def state60 : List Endpoint := [⟨38, true, (5608/15625)⟩, ⟨37, true, (108137/250000)⟩, ⟨35, true, (271461/500000)⟩, ⟨34, true, (99569/250000)⟩, ⟨178, true, (17343/100000)⟩, ⟨267, true, (63143/500000)⟩, ⟨67, true, (24651/200000)⟩, ⟨347, true, (19043/125000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 56, [38, 12, 77], ⟨45, true, (104029/250000)⟩⟩, ⟨.polynomial 91, [44, 85, 23], ⟨124, true, (261017/500000)⟩⟩, ⟨.polynomial 58, [86, 7, 23], ⟨127, true, (426013/1000000)⟩⟩, ⟨.polynomial 59, [87, 86, 26], ⟨129, true, (85671/250000)⟩⟩, ⟨.polynomial 1, [11, 83, 81], ⟨345, true, (42293/125000)⟩⟩, ⟨.polynomial 60, [82, 41, 15], ⟨145, true, (351557/1000000)⟩⟩, ⟨.polynomial 61, [83, 80, 21], ⟨459, true, (28229/100000)⟩⟩, ⟨.polynomial 2, [99, 46, 7, 55, 74], ⟨18, true, (85639/500000)⟩⟩]
def state61 : List Endpoint := [⟨18, true, (85639/500000)⟩, ⟨459, true, (28229/100000)⟩, ⟨145, true, (351557/1000000)⟩, ⟨345, true, (42293/125000)⟩, ⟨129, true, (85671/250000)⟩, ⟨127, true, (426013/1000000)⟩, ⟨124, true, (261017/500000)⟩, ⟨45, true, (104029/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 6, [10, 89, 8, 3, 76], ⟨358, true, (21929/100000)⟩⟩, ⟨.polynomial 99, [9, 58, 43, 0, 76], ⟨389, true, (54703/250000)⟩⟩, ⟨.polynomial 7, [66, 90, 97, 5, 36], ⟨235, true, (8523/40000)⟩⟩, ⟨.polynomial 82, [14, 86, 49, 92, 68], ⟨48, true, (17811/125000)⟩⟩, ⟨.polynomial 100, [68, 62, 10, 93, 38], ⟨248, true, (19377/200000)⟩⟩, ⟨.polynomial 11, [8, 49, 95, 90, 72], ⟨347, true, (152647/1000000)⟩⟩, ⟨.polynomial 13, [96, 89, 95, 50, 71], ⟨148, true, (146093/1000000)⟩⟩, ⟨.polynomial 14, [17, 92, 14, 94, 76], ⟨57, true, (161651/1000000)⟩⟩]
def state62 : List Endpoint := [⟨57, true, (161651/1000000)⟩, ⟨148, true, (146093/1000000)⟩, ⟨347, true, (152647/1000000)⟩, ⟨248, true, (19377/200000)⟩, ⟨48, true, (17811/125000)⟩, ⟨235, true, (8523/40000)⟩, ⟨389, true, (54703/250000)⟩, ⟨358, true, (21929/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 15, [15, 89, 64, 9, 75], ⟨59, true, (125209/1000000)⟩⟩, ⟨.polynomial 101, [52, 10, 54, 94, 81], ⟨579, true, (24109/250000)⟩⟩, ⟨.polynomial 17, [98, 95, 97, 12, 79], ⟨157, true, (26887/200000)⟩⟩, ⟨.polynomial 18, [14, 92, 99, 12, 78], ⟨359, true, (3579/12500)⟩⟩, ⟨.polynomial 20, [112, 14, 68, 102, 45], ⟨14, true, (110211/500000)⟩⟩, ⟨.polynomial 21, [113, 94, 110, 101, 50], ⟨15, true, (10727/100000)⟩⟩, ⟨.polynomial 63, [109, 64, 18, 104, 85], ⟨139, true, (49509/200000)⟩⟩, ⟨.polynomial 93, [54, 37, 19, 27, 31], ⟨189, true, (163807/1000000)⟩⟩]
def state63 : List Endpoint := [⟨189, true, (163807/1000000)⟩, ⟨139, true, (49509/200000)⟩, ⟨15, true, (10727/100000)⟩, ⟨14, true, (110211/500000)⟩, ⟨359, true, (3579/12500)⟩, ⟨157, true, (26887/200000)⟩, ⟨579, true, (24109/250000)⟩, ⟨59, true, (125209/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 84, [59, 60, 21, 101, 75], ⟨247, true, (184663/1000000)⟩⟩, ⟨.polynomial 64, [20, 115, 19, 116, 105, 70, 51], ⟨56, true, (172047/1000000)⟩⟩, ⟨.polynomial 65, [21, 114, 102, 117, 107, 0, 86], ⟨46, true, (669/6250)⟩⟩, ⟨.polynomial 94, [41, 118, 67, 117, 4, 33, 43], ⟨69, true, (25417/200000)⟩⟩, ⟨.polynomial 95, [61, 116, 112, 67, 69, 20, 98], ⟨156, true, (204129/1000000)⟩⟩, ⟨.polynomial 67, [20, 122, 68, 115, 29, 70, 96], ⟨268, true, (128843/1000000)⟩⟩, ⟨.polynomial 68, [25, 114, 24, 116, 112, 71, 55], ⟨246, true, (19767/100000)⟩⟩, ⟨.polynomial 28, [25, 114, 104, 0, 24, 115, 48], ⟨149, true, (43951/200000)⟩⟩]
def state64 : List Endpoint := [⟨149, true, (43951/200000)⟩, ⟨246, true, (19767/100000)⟩, ⟨268, true, (128843/1000000)⟩, ⟨156, true, (204129/1000000)⟩, ⟨69, true, (25417/200000)⟩, ⟨46, true, (669/6250)⟩, ⟨56, true, (172047/1000000)⟩, ⟨247, true, (184663/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 28, [26, 115, 105, 1, 25, 116, 60], ⟨256, true, (149523/1000000)⟩⟩, ⟨.polynomial 102, [28, 64, 27, 118, 113, 20, 59], ⟨258, true, (312849/1000000)⟩⟩, ⟨.polynomial 70, [33, 11, 27, 126, 17, 116, 59], ⟨49, true, (89803/250000)⟩⟩, ⟨.polynomial 96, [28, 36, 18, 21, 0, 114, 100], ⟨379, true, (253077/1000000)⟩⟩, ⟨.polynomial 87, [38, 21, 27, 15, 36, 30, 62], ⟨58, true, (391231/1000000)⟩⟩, ⟨.polynomial 71, [39, 73, 15, 23, 129, 114, 62], ⟨47, true, (6621/40000)⟩⟩, ⟨.polynomial 72, [71, 112, 111, 13, 34, 115, 90], ⟨259, true, (156183/500000)⟩⟩, ⟨.polynomial 72, [72, 113, 112, 14, 35, 116, 71], ⟨147, true, (125791/1000000)⟩⟩]
def state65 : List Endpoint := [⟨147, true, (125791/1000000)⟩, ⟨259, true, (156183/500000)⟩, ⟨47, true, (6621/40000)⟩, ⟨58, true, (391231/1000000)⟩, ⟨379, true, (253077/1000000)⟩, ⟨49, true, (89803/250000)⟩, ⟨258, true, (312849/1000000)⟩, ⟨256, true, (149523/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨147, true, (125791/1000000)⟩, ⟨259, true, (156183/500000)⟩, ⟨47, true, (6621/40000)⟩, ⟨58, true, (391231/1000000)⟩, ⟨379, true, (253077/1000000)⟩, ⟨258, true, (312849/1000000)⟩, ⟨256, true, (149523/1000000)⟩, ⟨149, true, (43951/200000)⟩, ⟨246, true, (19767/100000)⟩, ⟨268, true, (128843/1000000)⟩, ⟨156, true, (204129/1000000)⟩, ⟨69, true, (25417/200000)⟩, ⟨46, true, (669/6250)⟩, ⟨56, true, (172047/1000000)⟩, ⟨247, true, (184663/1000000)⟩, ⟨189, true, (163807/1000000)⟩, ⟨15, true, (10727/100000)⟩, ⟨14, true, (110211/500000)⟩, ⟨359, true, (3579/12500)⟩, ⟨157, true, (26887/200000)⟩, ⟨579, true, (24109/250000)⟩, ⟨57, true, (161651/1000000)⟩, ⟨148, true, (146093/1000000)⟩, ⟨347, true, (152647/1000000)⟩, ⟨248, true, (19377/200000)⟩, ⟨48, true, (17811/125000)⟩, ⟨235, true, (8523/40000)⟩, ⟨389, true, (54703/250000)⟩, ⟨358, true, (21929/100000)⟩, ⟨459, true, (28229/100000)⟩, ⟨129, true, (85671/250000)⟩, ⟨127, true, (426013/1000000)⟩, ⟨124, true, (261017/500000)⟩, ⟨38, true, (5608/15625)⟩, ⟨37, true, (108137/250000)⟩, ⟨178, true, (17343/100000)⟩, ⟨237, true, (154457/1000000)⟩, ⟨17, true, (77257/500000)⟩, ⟨346, true, (99429/500000)⟩, ⟨179, true, (150629/1000000)⟩, ⟨137, false, (266373/500000)⟩, ⟨568, true, (131879/500000)⟩, ⟨356, true, (279689/1000000)⟩, ⟨146, true, (58323/250000)⟩, ⟨368, true, (10807/62500)⟩, ⟨135, false, (132599/200000)⟩, ⟨134, false, (324401/500000)⟩, ⟨39, true, (380419/1000000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 36, 37, 38, 40, 41, 44, 49, 51, 53, 54, 56, 58, 60, 62, 64, 65, 66, 74, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 36, [53, 19, 32, 76, 84, 74, 46], ⟨257, true, (13519/100000)⟩⟩, ⟨.polynomial 103, [34, 40, 28, 38, 48, 36, 41], ⟨89, true, (288783/1000000)⟩⟩, ⟨.polynomial 37, [79, 87, 18, 46, 91, 43, 66], ⟨168, true, (157323/1000000)⟩⟩, ⟨.polynomial 104, [91, 15, 41], ⟨34, true, (199449/500000)⟩⟩, ⟨.polynomial 88, [92, 17, 46], ⟨35, true, (17023/31250)⟩⟩, ⟨.polynomial 40, [7, 26, 79], ⟨45, true, (26261/62500)⟩⟩, ⟨.polynomial 89, [14, 87, 49], ⟨124, true, (261981/500000)⟩⟩, ⟨.polynomial 74, [13, 88, 17], ⟨125, true, (111663/250000)⟩⟩]
def state66 : List Endpoint := [⟨125, true, (111663/250000)⟩, ⟨124, true, (261981/500000)⟩, ⟨45, true, (26261/62500)⟩, ⟨35, true, (17023/31250)⟩, ⟨34, true, (199449/500000)⟩, ⟨168, true, (157323/1000000)⟩, ⟨89, true, (288783/1000000)⟩, ⟨257, true, (13519/100000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 92, [67, 38, 59], ⟨259, false, (357377/500000)⟩⟩, ⟨.polynomial 42, [90, 18, 6], ⟨128, true, (189583/500000)⟩⟩, ⟨.polynomial 44, [33, 86, 84], ⟨345, true, (338647/1000000)⟩⟩, ⟨.polynomial 75, [56, 29, 62], ⟨139, false, (25027/40000)⟩⟩, ⟨.polynomial 45, [86, 12, 31], ⟨145, true, (176613/500000)⟩⟩, ⟨.polynomial 90, [69, 42, 64], ⟨149, false, (103269/200000)⟩⟩, ⟨.polynomial 46, [88, 85, 34], ⟨459, true, (70609/250000)⟩⟩, ⟨.polynomial 77, [2, 67], ⟨158, true, (1069/4000)⟩⟩]
def state67 : List Endpoint := [⟨158, true, (1069/4000)⟩, ⟨459, true, (70609/250000)⟩, ⟨149, false, (103269/200000)⟩, ⟨145, true, (176613/500000)⟩, ⟨139, false, (25027/40000)⟩, ⟨345, true, (338647/1000000)⟩, ⟨128, true, (189583/500000)⟩, ⟨259, false, (357377/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 48, [3], ⟨134, false, (323387/500000)⟩⟩, ⟨.polynomial 49, [6], ⟨135, false, (661353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 26, 30, 108, 51, 100, 96], ⟨368, true, (174353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [87, 25, 32, 109, 15, 72, 8], ⟨346, true, (199743/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [88, 26, 33, 110, 106, 50, 90], ⟨169, true, (631/4000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [88, 30, 106, 111, 90, 45], ⟨246, false, (388123/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 31, 107, 112, 39, 15, 44], ⟨146, true, (47079/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [90, 32, 108, 113, 60, 54, 58], ⟨167, true, (208449/1000000)⟩⟩]
def state68 : List Endpoint := [⟨167, true, (208449/1000000)⟩, ⟨146, true, (47079/200000)⟩, ⟨246, false, (388123/1000000)⟩, ⟨169, true, (631/4000)⟩, ⟨346, true, (199743/1000000)⟩, ⟨368, true, (174353/1000000)⟩, ⟨135, false, (661353/1000000)⟩, ⟨134, false, (323387/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [90, 104, 35, 114, 19, 50, 42], ⟨356, true, (70399/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [91, 105, 36, 115, 59, 61, 29], ⟨367, true, (218207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [89, 7, 111, 114, 94, 52, 31], ⟨256, false, (351017/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [89, 101, 48, 29, 116, 10, 9], ⟨137, false, (106239/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [90, 102, 49, 30, 61, 106, 56], ⟨378, true, (4973/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [90, 103, 28, 43, 30, 14], ⟨579, true, (48719/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [91, 104, 29, 44, 60, 37, 100], ⟨179, true, (151487/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [89, 105, 107, 54, 26, 25], ⟨57, true, (162641/1000000)⟩⟩]
def state69 : List Endpoint := [⟨57, true, (162641/1000000)⟩, ⟨179, true, (151487/1000000)⟩, ⟨579, true, (48719/500000)⟩, ⟨378, true, (4973/31250)⟩, ⟨137, false, (106239/200000)⟩, ⟨256, false, (351017/1000000)⟩, ⟨367, true, (218207/1000000)⟩, ⟨356, true, (70399/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨57, true, (162641/1000000)⟩, ⟨179, true, (151487/1000000)⟩, ⟨579, true, (48719/500000)⟩, ⟨378, true, (4973/31250)⟩, ⟨137, false, (106239/200000)⟩, ⟨256, false, (351017/1000000)⟩, ⟨367, true, (218207/1000000)⟩, ⟨356, true, (70399/250000)⟩, ⟨167, true, (208449/1000000)⟩, ⟨146, true, (47079/200000)⟩, ⟨246, false, (388123/1000000)⟩, ⟨169, true, (631/4000)⟩, ⟨346, true, (199743/1000000)⟩, ⟨368, true, (174353/1000000)⟩, ⟨135, false, (661353/1000000)⟩, ⟨134, false, (323387/500000)⟩, ⟨158, true, (1069/4000)⟩, ⟨149, false, (103269/200000)⟩, ⟨145, true, (176613/500000)⟩, ⟨139, false, (25027/40000)⟩, ⟨345, true, (338647/1000000)⟩, ⟨128, true, (189583/500000)⟩, ⟨259, false, (357377/500000)⟩, ⟨125, true, (111663/250000)⟩, ⟨89, true, (288783/1000000)⟩, ⟨257, true, (13519/100000)⟩, ⟨147, true, (125791/1000000)⟩, ⟨259, true, (156183/500000)⟩, ⟨47, true, (6621/40000)⟩, ⟨58, true, (391231/1000000)⟩, ⟨379, true, (253077/1000000)⟩, ⟨256, true, (149523/1000000)⟩, ⟨149, true, (43951/200000)⟩, ⟨246, true, (19767/100000)⟩, ⟨69, true, (25417/200000)⟩, ⟨46, true, (669/6250)⟩, ⟨56, true, (172047/1000000)⟩, ⟨189, true, (163807/1000000)⟩, ⟨15, true, (10727/100000)⟩, ⟨14, true, (110211/500000)⟩, ⟨148, true, (146093/1000000)⟩, ⟨347, true, (152647/1000000)⟩, ⟨48, true, (17811/125000)⟩, ⟨235, true, (8523/40000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 43, 44, 45, 47, 48, 49, 54, 55, 57, 58, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [53, 69, 71, 41, 84, 39, 38], ⟨17, true, (19411/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [54, 70, 72, 42, 73, 19], ⟨157, true, (134717/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [53, 0, 28, 71, 50, 45, 81], ⟨237, true, (31029/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [54, 1, 29, 72, 23, 77], ⟨347, true, (153707/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [54, 6, 70, 73, 39, 40, 38], ⟨67, true, (4981/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [55, 7, 71, 74, 47, 34, 29], ⟨78, true, (223703/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [56, 8, 72, 75, 39, 37, 81], ⟨267, true, (63583/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [57, 9, 73, 76, 47, 23, 44], ⟨178, true, (174643/1000000)⟩⟩]
def state70 : List Endpoint := [⟨178, true, (174643/1000000)⟩, ⟨267, true, (63583/500000)⟩, ⟨78, true, (223703/1000000)⟩, ⟨67, true, (4981/40000)⟩, ⟨347, true, (153707/1000000)⟩, ⟨237, true, (31029/200000)⟩, ⟨157, true, (134717/1000000)⟩, ⟨17, true, (19411/125000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 80, [91, 44, 15], ⟨35, true, (546643/1000000)⟩⟩, ⟨.polynomial 54, [92, 4, 15], ⟨37, true, (108933/250000)⟩⟩, ⟨.polynomial 55, [93, 90, 23], ⟨38, true, (360353/1000000)⟩⟩, ⟨.polynomial 56, [39, 11, 80], ⟨45, true, (210583/500000)⟩⟩, ⟨.polynomial 91, [45, 88, 21], ⟨124, true, (105213/200000)⟩⟩, ⟨.polynomial 58, [89, 6, 21], ⟨127, true, (85723/200000)⟩⟩, ⟨.polynomial 59, [90, 89, 25], ⟨129, true, (11/32)⟩⟩, ⟨.polynomial 1, [11, 86, 84], ⟨345, true, (339707/1000000)⟩⟩]
def state71 : List Endpoint := [⟨345, true, (339707/1000000)⟩, ⟨129, true, (11/32)⟩, ⟨127, true, (85723/200000)⟩, ⟨124, true, (105213/200000)⟩, ⟨45, true, (210583/500000)⟩, ⟨38, true, (360353/1000000)⟩, ⟨37, true, (108933/250000)⟩, ⟨35, true, (546643/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 60, [85, 42, 14], ⟨145, true, (88377/250000)⟩⟩, ⟨.polynomial 61, [86, 83, 19], ⟨459, true, (141719/500000)⟩⟩, ⟨.polynomial 2, [102, 47, 7, 56, 77], ⟨18, true, (87017/500000)⟩⟩, ⟨.polynomial 6, [10, 92, 8, 3, 79], ⟨358, true, (11049/50000)⟩⟩, ⟨.polynomial 7, [68, 92, 99, 4, 35], ⟨235, true, (214331/1000000)⟩⟩, ⟨.polynomial 100, [69, 61, 8, 94, 36], ⟨248, true, (12231/125000)⟩⟩, ⟨.polynomial 11, [6, 48, 96, 91, 73], ⟨347, true, (153949/1000000)⟩⟩, ⟨.polynomial 12, [7, 55, 97, 5, 74], ⟨349, true, (92017/250000)⟩⟩]
def state72 : List Endpoint := [⟨349, true, (92017/250000)⟩, ⟨347, true, (153949/1000000)⟩, ⟨248, true, (12231/125000)⟩, ⟨235, true, (214331/1000000)⟩, ⟨358, true, (11049/50000)⟩, ⟨18, true, (87017/500000)⟩, ⟨459, true, (141719/500000)⟩, ⟨145, true, (88377/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 13, [98, 91, 97, 50, 73], ⟨148, true, (73251/500000)⟩⟩, ⟨.polynomial 14, [16, 94, 13, 96, 78], ⟨57, true, (16313/100000)⟩⟩, ⟨.polynomial 15, [14, 91, 64, 8, 77], ⟨59, true, (6329/50000)⟩⟩, ⟨.polynomial 101, [52, 9, 54, 96, 83], ⟨579, true, (48817/500000)⟩⟩, ⟨.polynomial 17, [100, 97, 99, 11, 81], ⟨157, true, (33691/250000)⟩⟩, ⟨.polynomial 18, [13, 94, 101, 11, 80], ⟨359, true, (143741/500000)⟩⟩, ⟨.polynomial 20, [114, 13, 68, 104, 44], ⟨14, true, (11109/50000)⟩⟩, ⟨.polynomial 21, [115, 96, 112, 103, 50], ⟨15, true, (21553/200000)⟩⟩]
def state73 : List Endpoint := [⟨15, true, (21553/200000)⟩, ⟨14, true, (11109/50000)⟩, ⟨359, true, (143741/500000)⟩, ⟨157, true, (33691/250000)⟩, ⟨579, true, (48817/500000)⟩, ⟨59, true, (6329/50000)⟩, ⟨57, true, (16313/100000)⟩, ⟨148, true, (73251/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 63, [111, 64, 17, 106, 87], ⟨139, true, (248759/1000000)⟩⟩, ⟨.polynomial 84, [58, 59, 19, 102, 77], ⟨247, true, (186743/1000000)⟩⟩, ⟨.polynomial 64, [18, 116, 17, 117, 106, 69, 49], ⟨56, true, (43373/250000)⟩⟩, ⟨.polynomial 65, [19, 115, 103, 118, 108, 0, 87], ⟨46, true, (53769/500000)⟩⟩, ⟨.polynomial 94, [37, 119, 66, 118, 3, 31, 40], ⟨69, true, (16143/125000)⟩⟩, ⟨.polynomial 95, [60, 117, 113, 66, 68, 18, 99], ⟨156, true, (207577/1000000)⟩⟩, ⟨.polynomial 67, [18, 123, 67, 116, 27, 69, 97], ⟨268, true, (65239/500000)⟩⟩, ⟨.polynomial 68, [23, 115, 22, 117, 113, 70, 53], ⟨246, true, (99651/500000)⟩⟩]
def state74 : List Endpoint := [⟨246, true, (99651/500000)⟩, ⟨268, true, (65239/500000)⟩, ⟨156, true, (207577/1000000)⟩, ⟨69, true, (16143/125000)⟩, ⟨46, true, (53769/500000)⟩, ⟨56, true, (43373/250000)⟩, ⟨247, true, (186743/1000000)⟩, ⟨139, true, (248759/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨246, true, (99651/500000)⟩, ⟨268, true, (65239/500000)⟩, ⟨156, true, (207577/1000000)⟩, ⟨69, true, (16143/125000)⟩, ⟨46, true, (53769/500000)⟩, ⟨56, true, (43373/250000)⟩, ⟨247, true, (186743/1000000)⟩, ⟨15, true, (21553/200000)⟩, ⟨14, true, (11109/50000)⟩, ⟨359, true, (143741/500000)⟩, ⟨157, true, (33691/250000)⟩, ⟨579, true, (48817/500000)⟩, ⟨59, true, (6329/50000)⟩, ⟨57, true, (16313/100000)⟩, ⟨148, true, (73251/500000)⟩, ⟨349, true, (92017/250000)⟩, ⟨347, true, (153949/1000000)⟩, ⟨248, true, (12231/125000)⟩, ⟨235, true, (214331/1000000)⟩, ⟨358, true, (11049/50000)⟩, ⟨459, true, (141719/500000)⟩, ⟨145, true, (88377/250000)⟩, ⟨345, true, (339707/1000000)⟩, ⟨129, true, (11/32)⟩, ⟨127, true, (85723/200000)⟩, ⟨124, true, (105213/200000)⟩, ⟨45, true, (210583/500000)⟩, ⟨38, true, (360353/1000000)⟩, ⟨37, true, (108933/250000)⟩, ⟨35, true, (546643/1000000)⟩, ⟨178, true, (174643/1000000)⟩, ⟨78, true, (223703/1000000)⟩, ⟨237, true, (31029/200000)⟩, ⟨17, true, (19411/125000)⟩, ⟨378, true, (4973/31250)⟩, ⟨256, false, (351017/1000000)⟩, ⟨356, true, (70399/250000)⟩, ⟨167, true, (208449/1000000)⟩, ⟨146, true, (47079/200000)⟩, ⟨246, false, (388123/1000000)⟩, ⟨346, true, (199743/1000000)⟩, ⟨135, false, (661353/1000000)⟩, ⟨134, false, (323387/500000)⟩, ⟨149, false, (103269/200000)⟩, ⟨128, true, (189583/500000)⟩, ⟨259, false, (357377/500000)⟩, ⟨125, true, (111663/250000)⟩, ⟨147, true, (125791/1000000)⟩, ⟨149, true, (43951/200000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨37, false, (695147/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 37, 39, 43, 45, 47, 48, 49, 50, 52, 54, 55, 57, 61, 62, 63, 66, 72, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 69, [79, 80, 48, 83, 15, 81, 39], ⟨139, true, (49753/200000)⟩⟩, ⟨.polynomial 28, [22, 81, 71, 1, 21, 82, 36], ⟨149, true, (221559/1000000)⟩⟩, ⟨.polynomial 28, [23, 82, 72, 2, 22, 83, 45], ⟨256, true, (75309/500000)⟩⟩, ⟨.polynomial 102, [25, 47, 24, 85, 80, 20, 45], ⟨258, true, (317457/1000000)⟩⟩, ⟨.polynomial 70, [30, 3, 24, 93, 16, 83, 45], ⟨49, true, (364189/1000000)⟩⟩, ⟨.polynomial 96, [25, 33, 17, 21, 0, 81, 67], ⟨379, true, (128159/500000)⟩⟩, ⟨.polynomial 87, [35, 20, 25, 14, 33, 27, 48], ⟨58, true, (39669/100000)⟩⟩, ⟨.polynomial 71, [36, 54, 14, 23, 96, 81, 48], ⟨47, true, (168291/1000000)⟩⟩]
def state75 : List Endpoint := [⟨47, true, (168291/1000000)⟩, ⟨58, true, (39669/100000)⟩, ⟨379, true, (128159/500000)⟩, ⟨49, true, (364189/1000000)⟩, ⟨258, true, (317457/1000000)⟩, ⟨256, true, (75309/500000)⟩, ⟨149, true, (221559/1000000)⟩, ⟨139, true, (49753/200000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 72, [54, 79, 78, 14, 31, 82, 58], ⟨259, true, (15753/50000)⟩⟩, ⟨.polynomial 72, [55, 80, 79, 15, 32, 83, 54], ⟨147, true, (6357/50000)⟩⟩, ⟨.polynomial 36, [63, 20, 35, 86, 94, 84, 52], ⟨257, true, (136243/1000000)⟩⟩, ⟨.polynomial 105, [45, 98, 42, 86, 38, 48, 62], ⟨168, true, (79637/500000)⟩⟩, ⟨.polynomial 104, [100, 16, 52], ⟨34, true, (400281/1000000)⟩⟩, ⟨.polynomial 88, [101, 18, 49], ⟨35, true, (68511/125000)⟩⟩, ⟨.polynomial 40, [6, 27, 88], ⟨45, true, (424421/1000000)⟩⟩, ⟨.polynomial 89, [15, 96, 53], ⟨124, true, (527697/1000000)⟩⟩]
def state76 : List Endpoint := [⟨124, true, (527697/1000000)⟩, ⟨45, true, (424421/1000000)⟩, ⟨35, true, (68511/125000)⟩, ⟨34, true, (400281/1000000)⟩, ⟨168, true, (79637/500000)⟩, ⟨257, true, (136243/1000000)⟩, ⟨147, true, (6357/50000)⟩, ⟨259, true, (15753/50000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 74, [13, 97, 18], ⟨125, true, (90239/200000)⟩⟩, ⟨.polynomial 92, [76, 40, 69], ⟨259, false, (89211/125000)⟩⟩, ⟨.polynomial 42, [99, 19, 6], ⟨128, true, (11961/31250)⟩⟩, ⟨.polynomial 44, [35, 95, 93], ⟨345, true, (339949/1000000)⟩⟩, ⟨.polynomial 75, [61, 29, 72], ⟨139, false, (622871/1000000)⟩⟩, ⟨.polynomial 45, [95, 11, 31], ⟨145, true, (44363/125000)⟩⟩, ⟨.polynomial 90, [78, 42, 74], ⟨149, false, (515197/1000000)⟩⟩, ⟨.polynomial 46, [97, 94, 34], ⟨459, true, (141817/500000)⟩⟩]
def state77 : List Endpoint := [⟨459, true, (141817/500000)⟩, ⟨149, false, (515197/1000000)⟩, ⟨145, true, (44363/125000)⟩, ⟨139, false, (622871/1000000)⟩, ⟨345, true, (339949/1000000)⟩, ⟨128, true, (11961/31250)⟩, ⟨259, false, (89211/125000)⟩, ⟨125, true, (90239/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 48, [2], ⟨134, false, (80637/125000)⟩⟩, ⟨.polynomial 49, [5], ⟨135, false, (660051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [95, 26, 30, 116, 53, 108, 104], ⟨368, true, (175469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [95, 24, 32, 117, 14, 80, 7], ⟨346, true, (40147/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [96, 25, 33, 118, 114, 51, 98], ⟨169, true, (39643/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [96, 30, 114, 119, 98, 46], ⟨246, false, (48493/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [97, 31, 115, 120, 38, 14, 44], ⟨146, true, (29627/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [98, 32, 116, 121, 64, 55, 61], ⟨167, true, (52411/250000)⟩⟩]
def state78 : List Endpoint := [⟨167, true, (52411/250000)⟩, ⟨146, true, (29627/125000)⟩, ⟨246, false, (48493/125000)⟩, ⟨169, true, (39643/250000)⟩, ⟨346, true, (40147/200000)⟩, ⟨368, true, (175469/1000000)⟩, ⟨135, false, (660051/1000000)⟩, ⟨134, false, (80637/125000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨167, true, (52411/250000)⟩, ⟨146, true, (29627/125000)⟩, ⟨246, false, (48493/125000)⟩, ⟨169, true, (39643/250000)⟩, ⟨346, true, (40147/200000)⟩, ⟨368, true, (175469/1000000)⟩, ⟨135, false, (660051/1000000)⟩, ⟨134, false, (80637/125000)⟩, ⟨459, true, (141817/500000)⟩, ⟨149, false, (515197/1000000)⟩, ⟨145, true, (44363/125000)⟩, ⟨139, false, (622871/1000000)⟩, ⟨345, true, (339949/1000000)⟩, ⟨128, true, (11961/31250)⟩, ⟨259, false, (89211/125000)⟩, ⟨125, true, (90239/200000)⟩, ⟨45, true, (424421/1000000)⟩, ⟨35, true, (68511/125000)⟩, ⟨257, true, (136243/1000000)⟩, ⟨147, true, (6357/50000)⟩, ⟨259, true, (15753/50000)⟩, ⟨47, true, (168291/1000000)⟩, ⟨58, true, (39669/100000)⟩, ⟨379, true, (128159/500000)⟩, ⟨258, true, (317457/1000000)⟩, ⟨256, true, (75309/500000)⟩, ⟨149, true, (221559/1000000)⟩, ⟨139, true, (49753/200000)⟩, ⟨246, true, (99651/500000)⟩, ⟨69, true, (16143/125000)⟩, ⟨46, true, (53769/500000)⟩, ⟨56, true, (43373/250000)⟩, ⟨247, true, (186743/1000000)⟩, ⟨15, true, (21553/200000)⟩, ⟨359, true, (143741/500000)⟩, ⟨59, true, (6329/50000)⟩, ⟨57, true, (16313/100000)⟩, ⟨148, true, (73251/500000)⟩, ⟨347, true, (153949/1000000)⟩, ⟨235, true, (214331/1000000)⟩, ⟨129, true, (11/32)⟩, ⟨37, true, (108933/250000)⟩, ⟨237, true, (31029/200000)⟩, ⟨157, false, (304519/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨159, false, (249/1000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 41, 44, 45, 46, 48, 50, 55, 60, 64, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [59, 73, 29, 83, 17, 39, 34], ⟨356, true, (283191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [60, 74, 30, 84, 42, 43, 24], ⟨367, true, (219749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [58, 7, 80, 83, 63, 41, 26], ⟨256, false, (87507/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [58, 70, 39, 24, 85, 10, 9], ⟨137, false, (132487/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [58, 71, 22, 36, 24, 12], ⟨579, true, (98469/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [59, 72, 23, 37, 45, 31, 68], ⟨179, true, (152181/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [57, 73, 75, 44, 23, 22], ⟨57, true, (81961/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [58, 74, 76, 45, 77, 17], ⟨157, true, (134999/1000000)⟩⟩]
def state79 : List Endpoint := [⟨157, true, (134999/1000000)⟩, ⟨57, true, (81961/500000)⟩, ⟨179, true, (152181/1000000)⟩, ⟨579, true, (98469/1000000)⟩, ⟨137, false, (132487/250000)⟩, ⟨256, false, (87507/250000)⟩, ⟨367, true, (219749/1000000)⟩, ⟨356, true, (283191/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [57, 0, 27, 75, 54, 47, 85], ⟨237, true, (77859/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [58, 1, 28, 76, 21, 81], ⟨347, true, (154839/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [58, 5, 74, 77, 40, 41, 39], ⟨67, true, (125539/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [59, 6, 75, 78, 39, 36, 84], ⟨267, true, (25597/200000)⟩⟩, ⟨.polynomial 80, [93, 43, 11], ⟨35, true, (549683/1000000)⟩⟩, ⟨.polynomial 54, [94, 2, 11], ⟨37, true, (27393/62500)⟩⟩, ⟨.polynomial 55, [95, 92, 19], ⟨38, true, (361469/1000000)⟩⟩, ⟨.polynomial 56, [36, 8, 82], ⟨45, true, (425213/1000000)⟩⟩]
def state80 : List Endpoint := [⟨45, true, (425213/1000000)⟩, ⟨38, true, (361469/1000000)⟩, ⟨37, true, (27393/62500)⟩, ⟨35, true, (549683/1000000)⟩, ⟨267, true, (25597/200000)⟩, ⟨67, true, (125539/1000000)⟩, ⟨347, true, (154839/1000000)⟩, ⟨237, true, (77859/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 91, [44, 90, 17], ⟨124, true, (264659/500000)⟩⟩, ⟨.polynomial 58, [91, 5, 17], ⟨127, true, (430629/1000000)⟩⟩, ⟨.polynomial 59, [92, 91, 21], ⟨129, true, (86143/250000)⟩⟩, ⟨.polynomial 1, [9, 88, 86], ⟨345, true, (340839/1000000)⟩⟩, ⟨.polynomial 60, [87, 39, 12], ⟨145, true, (355139/1000000)⟩⟩, ⟨.polynomial 61, [88, 85, 16], ⟨459, true, (284469/1000000)⟩⟩, ⟨.polynomial 2, [104, 44, 7, 55, 79], ⟨18, true, (88089/500000)⟩⟩, ⟨.polynomial 6, [10, 94, 8, 3, 81], ⟨358, true, (111173/500000)⟩⟩]
def state81 : List Endpoint := [⟨358, true, (111173/500000)⟩, ⟨18, true, (88089/500000)⟩, ⟨459, true, (284469/1000000)⟩, ⟨145, true, (355139/1000000)⟩, ⟨345, true, (340839/1000000)⟩, ⟨129, true, (86143/250000)⟩, ⟨127, true, (430629/1000000)⟩, ⟨124, true, (264659/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 7, [70, 94, 101, 4, 31], ⟨235, true, (107689/500000)⟩⟩, ⟨.polynomial 106, [0, 96, 100, 5, 75], ⟨234, true, (98671/1000000)⟩⟩, ⟨.polynomial 107, [103, 49, 17, 53, 22], ⟨239, true, (208039/1000000)⟩⟩, ⟨.polynomial 100, [1, 64, 10, 98, 34], ⟨248, true, (98717/1000000)⟩⟩, ⟨.polynomial 11, [8, 47, 100, 95, 77], ⟨347, true, (31009/200000)⟩⟩, ⟨.polynomial 12, [9, 55, 101, 7, 78], ⟨349, true, (92621/250000)⟩⟩, ⟨.polynomial 13, [102, 95, 101, 49, 77], ⟨148, true, (29369/200000)⟩⟩, ⟨.polynomial 14, [18, 98, 15, 100, 82], ⟨57, true, (41081/250000)⟩⟩]
def state82 : List Endpoint := [⟨57, true, (41081/250000)⟩, ⟨148, true, (29369/200000)⟩, ⟨349, true, (92621/250000)⟩, ⟨347, true, (31009/200000)⟩, ⟨248, true, (98717/1000000)⟩, ⟨239, true, (208039/1000000)⟩, ⟨234, true, (98671/1000000)⟩, ⟨235, true, (107689/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 108, [19, 10, 67, 12, 87], ⟨359, true, (144573/500000)⟩⟩, ⟨.polynomial 15, [17, 96, 66, 11, 82], ⟨59, true, (63861/500000)⟩⟩, ⟨.polynomial 101, [52, 12, 54, 101, 88], ⟨579, true, (49317/500000)⟩⟩, ⟨.polynomial 17, [105, 102, 104, 14, 86], ⟨157, true, (135039/1000000)⟩⟩, ⟨.polynomial 20, [118, 15, 69, 108, 42], ⟨14, true, (44729/200000)⟩⟩, ⟨.polynomial 21, [119, 100, 116, 107, 48], ⟨15, true, (108251/1000000)⟩⟩, ⟨.polynomial 63, [115, 64, 19, 110, 91], ⟨139, true, (49953/200000)⟩⟩, ⟨.polynomial 84, [57, 58, 21, 106, 82], ⟨247, true, (47099/250000)⟩⟩]
def state83 : List Endpoint := [⟨247, true, (47099/250000)⟩, ⟨139, true, (49953/200000)⟩, ⟨15, true, (108251/1000000)⟩, ⟨14, true, (44729/200000)⟩, ⟨157, true, (135039/1000000)⟩, ⟨579, true, (49317/500000)⟩, ⟨59, true, (63861/500000)⟩, ⟨359, true, (144573/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨247, true, (47099/250000)⟩, ⟨139, true, (49953/200000)⟩, ⟨15, true, (108251/1000000)⟩, ⟨14, true, (44729/200000)⟩, ⟨157, true, (135039/1000000)⟩, ⟨579, true, (49317/500000)⟩, ⟨59, true, (63861/500000)⟩, ⟨359, true, (144573/500000)⟩, ⟨57, true, (41081/250000)⟩, ⟨148, true, (29369/200000)⟩, ⟨349, true, (92621/250000)⟩, ⟨347, true, (31009/200000)⟩, ⟨248, true, (98717/1000000)⟩, ⟨239, true, (208039/1000000)⟩, ⟨234, true, (98671/1000000)⟩, ⟨235, true, (107689/500000)⟩, ⟨358, true, (111173/500000)⟩, ⟨18, true, (88089/500000)⟩, ⟨459, true, (284469/1000000)⟩, ⟨145, true, (355139/1000000)⟩, ⟨345, true, (340839/1000000)⟩, ⟨129, true, (86143/250000)⟩, ⟨124, true, (264659/500000)⟩, ⟨45, true, (425213/1000000)⟩, ⟨38, true, (361469/1000000)⟩, ⟨37, true, (27393/62500)⟩, ⟨35, true, (549683/1000000)⟩, ⟨67, true, (125539/1000000)⟩, ⟨179, true, (152181/1000000)⟩, ⟨137, false, (132487/250000)⟩, ⟨256, false, (87507/250000)⟩, ⟨356, true, (283191/1000000)⟩, ⟨146, true, (29627/125000)⟩, ⟨246, false, (48493/125000)⟩, ⟨346, true, (40147/200000)⟩, ⟨135, false, (660051/1000000)⟩, ⟨134, false, (80637/125000)⟩, ⟨149, false, (515197/1000000)⟩, ⟨128, true, (11961/31250)⟩, ⟨259, false, (89211/125000)⟩, ⟨125, true, (90239/200000)⟩, ⟨147, true, (6357/50000)⟩, ⟨259, true, (15753/50000)⟩, ⟨58, true, (39669/100000)⟩, ⟨379, true, (128159/500000)⟩, ⟨256, true, (75309/500000)⟩, ⟨149, true, (221559/1000000)⟩, ⟨46, true, (53769/500000)⟩, ⟨147, false, (57687/200000)⟩, ⟨159, false, (249/1000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 34, 36, 37, 39, 41, 42, 44, 46, 47, 49, 53, 54, 55, 59, 60, 62, 63, 65, 66, 70, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 64, [20, 83, 19, 84, 73, 47, 36], ⟨56, true, (87343/500000)⟩⟩, ⟨.polynomial 65, [21, 82, 70, 85, 75, 0, 54], ⟨46, true, (107951/1000000)⟩⟩, ⟨.polynomial 94, [30, 86, 46, 85, 3, 29, 31], ⟨69, true, (130853/1000000)⟩⟩, ⟨.polynomial 95, [43, 84, 80, 46, 48, 20, 66], ⟨156, true, (10523/50000)⟩⟩, ⟨.polynomial 67, [20, 90, 47, 83, 28, 49, 64], ⟨268, true, (8243/62500)⟩⟩, ⟨.polynomial 68, [25, 82, 24, 84, 80, 50, 40], ⟨246, true, (200831/1000000)⟩⟩, ⟨.polynomial 69, [81, 82, 52, 85, 16, 83, 39], ⟨139, true, (249891/1000000)⟩⟩, ⟨.polynomial 28, [26, 83, 73, 1, 25, 84, 37], ⟨149, true, (111649/500000)⟩⟩]
def state84 : List Endpoint := [⟨149, true, (111649/500000)⟩, ⟨139, true, (249891/1000000)⟩, ⟨246, true, (200831/1000000)⟩, ⟨268, true, (8243/62500)⟩, ⟨156, true, (10523/50000)⟩, ⟨69, true, (130853/1000000)⟩, ⟨46, true, (107951/1000000)⟩, ⟨56, true, (87343/500000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 28, [27, 84, 74, 2, 26, 85, 45], ⟨256, true, (15171/100000)⟩⟩, ⟨.polynomial 102, [29, 47, 28, 87, 82, 21, 45], ⟨258, true, (321679/1000000)⟩⟩, ⟨.polynomial 109, [30, 31, 29, 23, 85, 52, 45], ⟨249, true, (504837/1000000)⟩⟩, ⟨.polynomial 70, [34, 4, 29, 96, 17, 86, 46], ⟨49, true, (368373/1000000)⟩⟩, ⟨.polynomial 96, [30, 37, 18, 23, 0, 84, 70], ⟨379, true, (64761/250000)⟩⟩, ⟨.polynomial 87, [39, 22, 29, 16, 37, 32, 49], ⟨58, true, (200603/500000)⟩⟩, ⟨.polynomial 71, [40, 55, 16, 25, 99, 84, 49], ⟨47, true, (170619/1000000)⟩⟩, ⟨.polynomial 72, [55, 82, 81, 15, 36, 85, 63], ⟨259, true, (317323/1000000)⟩⟩]
def state85 : List Endpoint := [⟨259, true, (317323/1000000)⟩, ⟨47, true, (170619/1000000)⟩, ⟨58, true, (200603/500000)⟩, ⟨379, true, (64761/250000)⟩, ⟨49, true, (368373/1000000)⟩, ⟨249, true, (504837/1000000)⟩, ⟨258, true, (321679/1000000)⟩, ⟨256, true, (15171/100000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 72, [56, 83, 82, 16, 37, 86, 55], ⟨147, true, (25649/200000)⟩⟩, ⟨.polynomial 36, [31, 21, 39, 89, 97, 87, 53], ⟨257, true, (27437/200000)⟩⟩, ⟨.polynomial 104, [102, 16, 52], ⟨34, true, (200843/500000)⟩⟩, ⟨.polynomial 88, [103, 18, 50], ⟨35, true, (550877/1000000)⟩⟩, ⟨.polynomial 40, [5, 28, 90], ⟨45, true, (427943/1000000)⟩⟩, ⟨.polynomial 41, [21, 3, 91], ⟨245, true, (418581/1000000)⟩⟩, ⟨.polynomial 89, [16, 99, 54], ⟨124, true, (530847/1000000)⟩⟩, ⟨.polynomial 74, [14, 100, 19], ⟨125, true, (45517/100000)⟩⟩]
def state86 : List Endpoint := [⟨125, true, (45517/100000)⟩, ⟨124, true, (530847/1000000)⟩, ⟨245, true, (418581/1000000)⟩, ⟨45, true, (427943/1000000)⟩, ⟨35, true, (550877/1000000)⟩, ⟨34, true, (200843/500000)⟩, ⟨257, true, (27437/200000)⟩, ⟨147, true, (25649/200000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨125, true, (45517/100000)⟩, ⟨124, true, (530847/1000000)⟩, ⟨245, true, (418581/1000000)⟩, ⟨45, true, (427943/1000000)⟩, ⟨35, true, (550877/1000000)⟩, ⟨34, true, (200843/500000)⟩, ⟨257, true, (27437/200000)⟩, ⟨147, true, (25649/200000)⟩, ⟨259, true, (317323/1000000)⟩, ⟨47, true, (170619/1000000)⟩, ⟨58, true, (200603/500000)⟩, ⟨379, true, (64761/250000)⟩, ⟨249, true, (504837/1000000)⟩, ⟨258, true, (321679/1000000)⟩, ⟨256, true, (15171/100000)⟩, ⟨149, true, (111649/500000)⟩, ⟨246, true, (200831/1000000)⟩, ⟨268, true, (8243/62500)⟩, ⟨69, true, (130853/1000000)⟩, ⟨46, true, (107951/1000000)⟩, ⟨56, true, (87343/500000)⟩, ⟨247, true, (47099/250000)⟩, ⟨15, true, (108251/1000000)⟩, ⟨14, true, (44729/200000)⟩, ⟨157, true, (135039/1000000)⟩, ⟨579, true, (49317/500000)⟩, ⟨59, true, (63861/500000)⟩, ⟨359, true, (144573/500000)⟩, ⟨57, true, (41081/250000)⟩, ⟨148, true, (29369/200000)⟩, ⟨347, true, (31009/200000)⟩, ⟨234, true, (98671/1000000)⟩, ⟨235, true, (107689/500000)⟩, ⟨459, true, (284469/1000000)⟩, ⟨129, true, (86143/250000)⟩, ⟨38, true, (361469/1000000)⟩, ⟨135, false, (660051/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨159, false, (249/1000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 38, 39, 42, 45, 48, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 92, [44, 34, 38], ⟨259, false, (356433/500000)⟩⟩, ⟨.polynomial 44, [31, 62, 60], ⟨345, true, (68209/200000)⟩⟩, ⟨.polynomial 75, [38, 29, 40], ⟨139, false, (123981/200000)⟩⟩, ⟨.polynomial 45, [62, 10, 27], ⟨145, true, (89071/250000)⟩⟩, ⟨.polynomial 90, [45, 37, 42], ⟨149, false, (257083/500000)⟩⟩, ⟨.polynomial 46, [64, 61, 30], ⟨459, true, (142317/500000)⟩⟩, ⟨.polynomial 48, [2], ⟨134, false, (160929/250000)⟩⟩, ⟨.polynomial 49, [5], ⟨135, false, (131791/200000)⟩⟩]
def state87 : List Endpoint := [⟨135, false, (131791/200000)⟩, ⟨134, false, (160929/250000)⟩, ⟨459, true, (142317/500000)⟩, ⟨149, false, (257083/500000)⟩, ⟨145, true, (89071/250000)⟩, ⟨139, false, (123981/200000)⟩, ⟨345, true, (68209/200000)⟩, ⟨259, false, (356433/500000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [62, 24, 27, 83, 43, 75, 71], ⟨368, true, (176449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [62, 23, 29, 84, 14, 40, 7], ⟨346, true, (100969/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [63, 24, 30, 85, 81, 44, 65], ⟨169, true, (3981/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 28, 81, 86, 34, 12, 40], ⟨146, true, (238389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [63, 77, 30, 87, 16, 44, 39], ⟨356, true, (284637/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [61, 4, 83, 86, 66, 45, 26], ⟨256, false, (349139/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [61, 73, 42, 23, 88, 7, 6], ⟨137, false, (264453/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [61, 74, 21, 36, 23, 9], ⟨579, true, (621/6250)⟩⟩]
def state88 : List Endpoint := [⟨579, true, (621/6250)⟩, ⟨137, false, (264453/500000)⟩, ⟨256, false, (349139/1000000)⟩, ⟨356, true, (284637/1000000)⟩, ⟨146, true, (238389/1000000)⟩, ⟨169, true, (3981/25000)⟩, ⟨346, true, (100969/500000)⟩, ⟨368, true, (176449/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [62, 75, 22, 37, 50, 31, 71], ⟨179, true, (152813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [60, 76, 78, 47, 21, 20], ⟨57, true, (82493/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [61, 77, 79, 48, 49, 64], ⟨247, false, (440761/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [62, 78, 80, 49, 81, 15], ⟨157, true, (2113/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [61, 0, 27, 79, 18, 84], ⟨347, true, (77889/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [61, 5, 77, 80, 40, 41, 39], ⟨67, true, (126379/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [62, 6, 78, 81, 24, 34], ⟨247, true, (189843/1000000)⟩⟩, ⟨.polynomial 79, [96, 42, 13], ⟨34, true, (402889/1000000)⟩⟩]
def state89 : List Endpoint := [⟨34, true, (402889/1000000)⟩, ⟨247, true, (189843/1000000)⟩, ⟨67, true, (126379/1000000)⟩, ⟨347, true, (77889/500000)⟩, ⟨157, true, (2113/15625)⟩, ⟨247, false, (440761/1000000)⟩, ⟨57, true, (82493/500000)⟩, ⟨179, true, (152813/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 80, [97, 44, 11], ⟨35, true, (552323/1000000)⟩⟩, ⟨.polynomial 55, [98, 95, 16], ⟨38, true, (362449/1000000)⟩⟩, ⟨.polynomial 56, [35, 8, 85], ⟨45, true, (85721/200000)⟩⟩, ⟨.polynomial 57, [4, 33, 86], ⟨245, true, (105007/250000)⟩⟩, ⟨.polynomial 91, [44, 94, 16], ⟨124, true, (26611/50000)⟩⟩, ⟨.polynomial 59, [95, 94, 18], ⟨129, true, (8631/25000)⟩⟩, ⟨.polynomial 1, [9, 91, 89], ⟨345, true, (170889/500000)⟩⟩, ⟨.polynomial 60, [90, 38, 11], ⟨145, true, (356477/1000000)⟩⟩]
def state90 : List Endpoint := [⟨145, true, (356477/1000000)⟩, ⟨345, true, (170889/500000)⟩, ⟨129, true, (8631/25000)⟩, ⟨124, true, (26611/50000)⟩, ⟨245, true, (105007/250000)⟩, ⟨45, true, (85721/200000)⟩, ⟨38, true, (362449/1000000)⟩, ⟨35, true, (552323/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨145, true, (356477/1000000)⟩, ⟨345, true, (170889/500000)⟩, ⟨129, true, (8631/25000)⟩, ⟨124, true, (26611/50000)⟩, ⟨245, true, (105007/250000)⟩, ⟨45, true, (85721/200000)⟩, ⟨38, true, (362449/1000000)⟩, ⟨35, true, (552323/1000000)⟩, ⟨34, true, (402889/1000000)⟩, ⟨67, true, (126379/1000000)⟩, ⟨247, false, (440761/1000000)⟩, ⟨179, true, (152813/1000000)⟩, ⟨579, true, (621/6250)⟩, ⟨137, false, (264453/500000)⟩, ⟨256, false, (349139/1000000)⟩, ⟨356, true, (284637/1000000)⟩, ⟨135, false, (131791/200000)⟩, ⟨134, false, (160929/250000)⟩, ⟨149, false, (257083/500000)⟩, ⟨139, false, (123981/200000)⟩, ⟨259, false, (356433/500000)⟩, ⟨125, true, (45517/100000)⟩, ⟨257, true, (27437/200000)⟩, ⟨147, true, (25649/200000)⟩, ⟨259, true, (317323/1000000)⟩, ⟨47, true, (170619/1000000)⟩, ⟨58, true, (200603/500000)⟩, ⟨379, true, (64761/250000)⟩, ⟨249, true, (504837/1000000)⟩, ⟨256, true, (15171/100000)⟩, ⟨149, true, (111649/500000)⟩, ⟨46, true, (107951/1000000)⟩, ⟨15, true, (108251/1000000)⟩, ⟨59, true, (63861/500000)⟩, ⟨148, true, (29369/200000)⟩, ⟨234, true, (98671/1000000)⟩, ⟨147, false, (57687/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 15, 16, 17, 18, 19, 24, 25, 27, 29, 31, 32, 38, 39, 40, 41, 42, 43, 44, 46, 47, 51, 54, 58, 61, 63, 69, 71, 72, 73, 74, 75, 77, 78, 79, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 61, [53, 50, 12], ⟨459, true, (3567/12500)⟩⟩, ⟨.polynomial 6, [8, 58, 7, 2, 47], ⟨358, true, (223519/1000000)⟩⟩, ⟨.polynomial 7, [37, 58, 65, 3, 19], ⟨235, true, (433/2000)⟩⟩, ⟨.polynomial 106, [0, 60, 64, 4, 43], ⟨234, true, (99037/1000000)⟩⟩, ⟨.polynomial 82, [12, 55, 29, 61, 41], ⟨48, true, (145829/1000000)⟩⟩, ⟨.polynomial 100, [1, 39, 8, 62, 22], ⟨248, true, (24871/250000)⟩⟩, ⟨.polynomial 110, [10, 56, 34, 59, 44], ⟨247, true, (190141/1000000)⟩⟩, ⟨.polynomial 111, [1, 57, 35, 58, 17], ⟨489, true, (12751/100000)⟩⟩]
def state91 : List Endpoint := [⟨489, true, (12751/100000)⟩, ⟨247, true, (190141/1000000)⟩, ⟨248, true, (24871/250000)⟩, ⟨48, true, (145829/1000000)⟩, ⟨234, true, (99037/1000000)⟩, ⟨235, true, (433/2000)⟩, ⟨358, true, (223519/1000000)⟩, ⟨459, true, (3567/12500)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 11, [9, 31, 66, 61, 47], ⟨347, true, (155949/1000000)⟩⟩, ⟨.polynomial 14, [16, 62, 14, 64, 50], ⟨57, true, (165341/1000000)⟩⟩, ⟨.polynomial 108, [17, 9, 43, 11, 54], ⟨359, true, (145843/500000)⟩⟩, ⟨.polynomial 15, [16, 60, 43, 10, 50], ⟨59, true, (128723/1000000)⟩⟩, ⟨.polynomial 101, [34, 11, 36, 65, 55], ⟨579, true, (6219/62500)⟩⟩, ⟨.polynomial 17, [69, 66, 68, 13, 54], ⟨157, true, (27053/200000)⟩⟩, ⟨.polynomial 21, [82, 63, 79, 70, 33], ⟨15, true, (108769/1000000)⟩⟩, ⟨.polynomial 63, [78, 45, 17, 73, 57], ⟨139, true, (25067/100000)⟩⟩]
def state92 : List Endpoint := [⟨139, true, (25067/100000)⟩, ⟨15, true, (108769/1000000)⟩, ⟨157, true, (27053/200000)⟩, ⟨579, true, (6219/62500)⟩, ⟨59, true, (128723/1000000)⟩, ⟨359, true, (145843/500000)⟩, ⟨57, true, (165341/1000000)⟩, ⟨347, true, (155949/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 64, [17, 82, 16, 83, 72, 47, 33], ⟨56, true, (43919/250000)⟩⟩, ⟨.polynomial 65, [18, 81, 69, 84, 74, 0, 57], ⟨46, true, (108293/1000000)⟩⟩, ⟨.polynomial 94, [29, 85, 45, 84, 2, 27, 31], ⟨69, true, (66157/500000)⟩⟩, ⟨.polynomial 67, [17, 88, 45, 81, 25, 48, 64], ⟨268, true, (133151/1000000)⟩⟩, ⟨.polynomial 68, [21, 80, 20, 82, 78, 49, 36], ⟨246, true, (202233/1000000)⟩⟩, ⟨.polynomial 28, [21, 80, 70, 0, 20, 81, 35], ⟨149, true, (112417/500000)⟩⟩, ⟨.polynomial 28, [22, 81, 71, 1, 21, 82, 40], ⟨256, true, (152671/1000000)⟩⟩, ⟨.polynomial 71, [30, 46, 8, 14, 91, 76, 39], ⟨47, true, (172609/1000000)⟩⟩]
def state93 : List Endpoint := [⟨47, true, (172609/1000000)⟩, ⟨256, true, (152671/1000000)⟩, ⟨149, true, (112417/500000)⟩, ⟨246, true, (202233/1000000)⟩, ⟨268, true, (133151/1000000)⟩, ⟨69, true, (66157/500000)⟩, ⟨46, true, (108293/1000000)⟩, ⟨56, true, (43919/250000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨47, true, (172609/1000000)⟩, ⟨256, true, (152671/1000000)⟩, ⟨149, true, (112417/500000)⟩, ⟨246, true, (202233/1000000)⟩, ⟨268, true, (133151/1000000)⟩, ⟨69, true, (66157/500000)⟩, ⟨46, true, (108293/1000000)⟩, ⟨56, true, (43919/250000)⟩, ⟨157, true, (27053/200000)⟩, ⟨579, true, (6219/62500)⟩, ⟨59, true, (128723/1000000)⟩, ⟨359, true, (145843/500000)⟩, ⟨57, true, (165341/1000000)⟩, ⟨347, true, (155949/1000000)⟩, ⟨489, true, (12751/100000)⟩, ⟨247, true, (190141/1000000)⟩, ⟨248, true, (24871/250000)⟩, ⟨48, true, (145829/1000000)⟩, ⟨234, true, (99037/1000000)⟩, ⟨129, true, (8631/25000)⟩, ⟨124, true, (26611/50000)⟩, ⟨38, true, (362449/1000000)⟩, ⟨356, true, (284637/1000000)⟩, ⟨134, false, (160929/250000)⟩, ⟨259, false, (356433/500000)⟩, ⟨125, true, (45517/100000)⟩, ⟨147, false, (57687/200000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 26, 27, 30, 39, 41, 44, 45, 60, 65, 67, 71, 72, 73, 74, 75, 77, 78, 79, 81, 83, 84, 87, 88, 91, 93, 94] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 72, [25, 32, 31, 15, 19, 34, 26], ⟨259, true, (319383/1000000)⟩⟩, ⟨.polynomial 72, [26, 33, 32, 16, 20, 35, 25], ⟨147, true, (64613/500000)⟩⟩, ⟨.polynomial 36, [20, 10, 22, 38, 42, 36, 25], ⟨257, true, (13801/100000)⟩⟩, ⟨.polynomial 112, [46, 9, 6], ⟨24, true, (201763/500000)⟩⟩, ⟨.polynomial 113, [47, 11, 5], ⟨25, true, (421347/1000000)⟩⟩, ⟨.polynomial 114, [48, 46, 9], ⟨28, true, (319151/1000000)⟩⟩, ⟨.polynomial 115, [49, 11, 44], ⟨29, true, (159157/500000)⟩⟩, ⟨.polynomial 88, [49, 14, 29], ⟨35, true, (553313/1000000)⟩⟩]
def state94 : List Endpoint := [⟨35, true, (553313/1000000)⟩, ⟨29, true, (159157/500000)⟩, ⟨28, true, (319151/1000000)⟩, ⟨25, true, (421347/1000000)⟩, ⟨24, true, (201763/500000)⟩, ⟨257, true, (13801/100000)⟩, ⟨147, true, (64613/500000)⟩, ⟨259, true, (319383/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 40, [8, 20, 42], ⟨45, true, (8619/20000)⟩⟩, ⟨.polynomial 44, [22, 45, 43], ⟨345, true, (341949/1000000)⟩⟩, ⟨.polynomial 45, [44, 8, 18], ⟨145, true, (357491/1000000)⟩⟩, ⟨.polynomial 46, [45, 43, 20], ⟨459, true, (4461/15625)⟩⟩, ⟨.polynomial 48, [1], ⟨134, false, (642509/1000000)⟩⟩, ⟨.polynomial 49, [3], ⟨135, false, (658051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [44, 17, 20, 57, 24, 13, 2], ⟨569, true, (91623/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [44, 53, 20, 58, 32, 31, 29], ⟨468, true, (112069/1000000)⟩⟩]
def state95 : List Endpoint := [⟨468, true, (112069/1000000)⟩, ⟨569, true, (91623/500000)⟩, ⟨135, false, (658051/1000000)⟩, ⟨134, false, (642509/1000000)⟩, ⟨459, true, (4461/15625)⟩, ⟨145, true, (357491/1000000)⟩, ⟨345, true, (341949/1000000)⟩, ⟨45, true, (8619/20000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [45, 54, 21, 59, 28, 13, 25], ⟨567, true, (29979/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [44, 51, 53, 30, 9, 8], ⟨57, true, (165903/1000000)⟩⟩]
def state96 : List Endpoint := [⟨57, true, (165903/1000000)⟩, ⟨567, true, (29979/250000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-159157/500000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-362449/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-145829/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-319383/1000000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-8631/25000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [((658051/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((642509/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-145843/500000),[])]
def factor11 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((658051/1000000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((11164/15625),[]), (1,[3, 12])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-112417/500000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-112069/1000000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-202233/1000000),[])]
def factor18 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-165903/1000000),[])]
def factor21 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-29979/250000),[])]
def factor22 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-64613/500000),[])]
def factor23 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-152671/1000000),[])]
def factor26 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[6]), (-1,[1])]
def factor34 : Polynomial := [(1,[7]), (-1,[0])]
def factor35 : Polynomial := [(1,[4]),(-1,[3])]
def factor36 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation37
def factor37 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation38
def factor38 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (0,2,9,1) [6] false
end CoordinateRelation39
def factor39 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation40
def terms : SignedPoly := [((-2697/5000),[]), (1,[(2,4,5)]), (1,[(2,5,1)]), (1,[(4,6,7)]), (-1,[(1,6,7)])]
end CoordinateRelation40
def factor40 : Polynomial := [((2303/5000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 5]), (-1,[1, 5]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8]), (1,[5, 6]), (-1,[5, 8])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation41
def factor41 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation42
def factor42 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation43
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation43
def factor43 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
namespace CoordinateRelation44
def terms : SignedPoly := earSupportTerms (4,5,9,6,2) true (627264/390625)
end CoordinateRelation44
def factor44 : Polynomial := [((-1430931/1562500),[7]), ((-69/100),[1, 7]), ((1430931/1562500),[3, 6]), ((-1430931/1562500),[1, 3]), ((627264/390625),[1]), ((627264/390625),[4, 7]), ((-627264/390625),[6])]
def factor45 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-319151/1000000),[])]
def factor46 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-201763/500000),[])]
def factor47 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-421347/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state96, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (159157/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((159157/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (362449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((362449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (145829/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((145829/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (319383/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((319383/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (8631/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((8631/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (341949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((341949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (642509/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((642509/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (145843/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((145843/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (658051/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((658051/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (4461/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((4461/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (112417/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((112417/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (112069/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((112069/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (202233/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((202233/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (165903/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((165903/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (29979/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((29979/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (64613/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((64613/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (152671/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((152671/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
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
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation40.terms (by
      have hSpread := p.quad_spread (i := 1) (j := 4) (k := 5) (l := 7) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 2) (b := 4)
          (c := 5) (d := 1) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 2) (b := 4) (c := 5) (d := 1) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 2) (b := 4) (c := 5) (d := 1) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (4,1,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (4,1,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (2,5,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (2,5,7)) (sg := false) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := le_abs_self (sarea (W 1) (W 6) (W 7)-sarea (W 4) (W 6) (W 7))
      norm_num [CoordinateRelation40.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation42.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation42.rel.index facts true).getD [] = (CoordinateRelation42.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.rel.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation43.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation43.rel.index facts true).getD [] = (CoordinateRelation43.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.rel.terms) hs (by decide +kernel) hr
    unfold factor43
    norm_num [CoordinateRelation43.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 4 5 9 6 2 true (5343/10000) (107/250) (3049/10000) (627264/390625)
      (by decide +kernel) (by norm_num)
      (square_floor hs (4,5,9) true (5343/10000) (4461/15625) (by decide) (by decide +kernel) (by norm_num) (hb (⟨459, true, (4461/15625)⟩) (by decide +kernel)))
      (square_floor hs (5,9,6) true (107/250) (91623/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨569, true, (91623/500000)⟩) (by decide +kernel)))
      (square_floor hs (9,6,2) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨269, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation44.terms) hs (by decide +kernel) hr
    have hU := hb (⟨245, false, (69/100)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,4,5)) ≤ (((69/100):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,4,6)) :=
      Bracket.read_sound (b := (2,4,6)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,4,6)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor44
    norm_num [CoordinateRelation44.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨28, true, (319151/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((319151/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (201763/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((201763/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (421347/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((421347/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((280569/1000000),(31297/100000)), ((178949/500000),(391163/1000000)), ((637173/1000000),(172079/250000)), ((272237/500000),(613991/1000000)), ((12893/25000),(83501/125000)), ((360559/500000),(389499/500000)), ((278611/1000000),(603/1600)), ((21247/125000),(355513/1000000)), ((294149/500000),(856703/1000000)), ((135637/200000),(435733/500000)), ((936969/1000000),1), ((328771/1000000),(189601/500000)), ((206773/1000000),(54243/200000)), ((449899/500000),(957351/1000000))]

def box0 : Box := [((64211/500000),(41603/100000)), ((16879/125000),(529207/1000000)), ((26679/50000),(51609/62500)), ((461441/1000000),(212327/250000)), ((108279/250000),(212327/250000)), ((8556/15625),(435799/500000)), ((2688/15625),(142783/250000)), ((141667/1000000),(41603/100000)), ((383367/1000000),(220/251)), ((540111/1000000),(220/251)), ((770837/1000000),1), ((78903/250000),(31657/55000)), ((38649/200000),(21197/40000)), ((180589/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(64211/500000)⟩, ⟨1,1,true,(16879/125000)⟩, ⟨2,11,true,(78903/250000)⟩, ⟨3,3,true,(461441/1000000)⟩, ⟨4,1,false,(529207/1000000)⟩, ⟨5,12,false,(21197/40000)⟩, ⟨6,12,true,(38649/200000)⟩, ⟨7,2,false,(51609/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((64211/500000),(41603/100000)), ((16879/125000),(529207/1000000)), ((26679/50000),(51609/62500)), ((515003/1000000),(613991/1000000)), ((30619/62500),(76089/100000)), ((8556/15625),(435799/500000)), ((2688/15625),(142783/250000)), ((141667/1000000),(41603/100000)), ((383367/1000000),(220/251)), ((540111/1000000),(220/251)), ((816407/1000000),1), ((78903/250000),(31657/55000)), ((38649/200000),(248799/500000)), ((180589/250000),1)]
def cutGroup1 : List Cut := [⟨7,3,true,(515003/1000000)⟩, ⟨7,10,true,(816407/1000000)⟩, ⟨8,4,false,(77527/100000)⟩, ⟨9,3,false,(725487/1000000)⟩, ⟨10,12,false,(248799/500000)⟩, ⟨11,4,false,(76089/100000)⟩, ⟨12,3,false,(613991/1000000)⟩, ⟨12,4,true,(30619/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((64211/500000),(41603/100000)), ((16879/125000),(529207/1000000)), ((26679/50000),(51609/62500)), ((515003/1000000),(613991/1000000)), ((30619/62500),(76089/100000)), ((8556/15625),(389499/500000)), ((2688/15625),(17381/31250)), ((141667/1000000),(41603/100000)), ((383367/1000000),(220/251)), ((540111/1000000),(220/251)), ((816407/1000000),1), ((78903/250000),(478637/1000000)), ((38649/200000),(309101/1000000)), ((78471/100000),(957351/1000000))]
def cutGroup2 : List Cut := [⟨12,12,false,(309101/1000000)⟩, ⟨12,13,false,(957351/1000000)⟩, ⟨13,5,false,(829831/1000000)⟩, ⟨13,13,true,(762347/1000000)⟩, ⟨14,5,false,(389499/500000)⟩, ⟨14,13,true,(78471/100000)⟩, ⟨15,11,false,(478637/1000000)⟩, ⟨16,6,false,(17381/31250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((64211/500000),(41603/100000)), ((16879/125000),(529207/1000000)), ((26679/50000),(51609/62500)), ((515003/1000000),(613991/1000000)), ((30619/62500),(76089/100000)), ((8556/15625),(389499/500000)), ((2688/15625),(259417/500000)), ((160357/1000000),(355513/1000000)), ((444919/1000000),(856703/1000000)), ((648897/1000000),(220/251)), ((816407/1000000),1), ((78903/250000),(478637/1000000)), ((38649/200000),(309101/1000000)), ((78471/100000),(957351/1000000))]
def cutGroup3 : List Cut := [⟨17,6,false,(259417/500000)⟩, ⟨18,8,false,(86643/100000)⟩, ⟨19,8,false,(856703/1000000)⟩, ⟨20,8,true,(388189/1000000)⟩, ⟨21,8,true,(444919/1000000)⟩, ⟨22,9,true,(648897/1000000)⟩, ⟨23,7,true,(160357/1000000)⟩, ⟨24,7,false,(355513/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((21247/125000),(41603/100000)), ((278611/1000000),(529207/1000000)), ((26679/50000),(172079/250000)), ((515003/1000000),(613991/1000000)), ((30619/62500),(76089/100000)), ((8556/15625),(389499/500000)), ((192791/1000000),(395197/1000000)), ((160357/1000000),(355513/1000000)), ((294149/500000),(856703/1000000)), ((135637/200000),(220/251)), ((816407/1000000),1), ((78903/250000),(478637/1000000)), ((38649/200000),(309101/1000000)), ((78471/100000),(957351/1000000))]
def cutGroup4 : List Cut := [⟨25,6,false,(458903/1000000)⟩, ⟨26,6,true,(192791/1000000)⟩, ⟨27,1,true,(278611/1000000)⟩, ⟨27,6,false,(395197/1000000)⟩, ⟨28,8,true,(294149/500000)⟩, ⟨29,9,true,(135637/200000)⟩, ⟨30,0,true,(21247/125000)⟩, ⟨31,2,false,(172079/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((21247/125000),(355513/1000000)), ((278611/1000000),(24633/62500)), ((26679/50000),(172079/250000)), ((515003/1000000),(613991/1000000)), ((515003/1000000),(172079/250000)), ((8556/15625),(389499/500000)), ((278611/1000000),(395197/1000000)), ((21247/125000),(355513/1000000)), ((294149/500000),(856703/1000000)), ((135637/200000),(220/251)), ((816407/1000000),1), ((78903/250000),(2073/5000)), ((38649/200000),(309101/1000000)), ((78471/100000),(957351/1000000))]
def cutGroup5 : List Cut := [⟨31,11,false,(2073/5000)⟩, ⟨32,4,false,(172079/250000)⟩, ⟨33,1,false,(395197/1000000)⟩, ⟨33,6,true,(278611/1000000)⟩, ⟨34,0,false,(355513/1000000)⟩, ⟨34,7,true,(21247/125000)⟩, ⟨35,4,true,(515003/1000000)⟩, ⟨36,1,false,(24633/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((113409/500000),(31297/100000)), ((71253/250000),(24633/62500)), ((637173/1000000),(172079/250000)), ((515671/1000000),(613991/1000000)), ((515003/1000000),(172079/250000)), ((360559/500000),(389499/500000)), ((278611/1000000),(395197/1000000)), ((21247/125000),(355513/1000000)), ((294149/500000),(856703/1000000)), ((135637/200000),(220/251)), ((816407/1000000),1), ((81077/250000),(2073/5000)), ((206773/1000000),(309101/1000000)), ((78471/100000),(957351/1000000))]
def cutGroup6 : List Cut := [⟨36,3,true,(515671/1000000)⟩, ⟨37,0,false,(31297/100000)⟩, ⟨37,2,true,(637173/1000000)⟩, ⟨37,5,true,(360559/500000)⟩, ⟨38,0,true,(113409/500000)⟩, ⟨38,11,true,(81077/250000)⟩, ⟨39,1,true,(71253/250000)⟩, ⟨39,12,true,(206773/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((113409/500000),(31297/100000)), ((71253/250000),(24633/62500)), ((637173/1000000),(172079/250000)), ((515671/1000000),(613991/1000000)), ((12893/25000),(83501/125000)), ((360559/500000),(389499/500000)), ((278611/1000000),(603/1600)), ((21247/125000),(355513/1000000)), ((294149/500000),(856703/1000000)), ((135637/200000),(435733/500000)), ((169399/200000),1), ((81077/250000),(189601/500000)), ((206773/1000000),(54243/200000)), ((856659/1000000),(957351/1000000))]
def cutGroup7 : List Cut := [⟨40,9,false,(435733/500000)⟩, ⟨41,4,false,(83501/125000)⟩, ⟨41,10,true,(169399/200000)⟩, ⟨42,4,true,(12893/25000)⟩, ⟨42,13,true,(856659/1000000)⟩, ⟨43,11,false,(189601/500000)⟩, ⟨43,12,false,(54243/200000)⟩, ⟨44,6,false,(603/1600)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((280569/1000000),(31297/100000)), ((154491/500000),(391163/1000000)), ((637173/1000000),(172079/250000)), ((272237/500000),(613991/1000000)), ((12893/25000),(83501/125000)), ((360559/500000),(389499/500000)), ((278611/1000000),(603/1600)), ((21247/125000),(355513/1000000)), ((294149/500000),(856703/1000000)), ((135637/200000),(435733/500000)), ((936969/1000000),1), ((328771/1000000),(189601/500000)), ((206773/1000000),(54243/200000)), ((856659/1000000),(957351/1000000))]
def cutGroup8 : List Cut := [⟨0,0,true,(46119/200000)⟩, ⟨0,1,false,(391163/1000000)⟩, ⟨45,0,true,(280569/1000000)⟩, ⟨45,10,true,(936969/1000000)⟩, ⟨45,11,true,(328771/1000000)⟩, ⟨46,1,true,(300829/1000000)⟩, ⟨46,3,true,(272237/500000)⟩, ⟨47,1,true,(154491/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨1,1,true,(178949/500000)⟩, ⟨1,13,true,(449899/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state96, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state96, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor2.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor2 (by simp [coordinateFactors])) (by decide +kernel)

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS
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
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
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
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  exact coordinate_false p hbox hs hstate96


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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpppm.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpppmmmp
