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

/-! The scalar contradiction of the AB/EF route Rmpppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpppmpmp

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,3,9) false, Bracket.fact (7,2,9) false, Bracket.fact (7,2,5) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,8,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,3,9) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 6, false, false⟩, ⟨6, .central true, .hull 4, .hull 6, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩]) ht11 (by rfl)
  let tb21 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: tb19
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht19 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨459, false, (22618040829/50000000000)⟩, ⟨458, false, (11982267481/31250000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨134, false, (4298522509/5000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1249524963931/5500000000000)⟩, ⟨156, true, (16851021447/125000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (8729683500151/60500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (1606366247781/5500000000000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨34, true, (7274782403/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (22618040829/50000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,3,9) true (724173/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((724173/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (315593869227/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((315593869227/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (39450144273/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((39450144273/62500000000))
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
    cap_seed hs (0,3,1) true (39450144273/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((39450144273/62500000000))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (13937993079/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-13937993079/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (7817165789/34375000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-7817165789/34375000000))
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,8,9) true (8729683500151/60500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-8729683500151/60500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (0,3,4) true (7274782403/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-7274782403/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [[(1,[345, 579]), (-1,[357, 459]), (-1,[359, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(1,[247, 579]), (-1,[257, 479]), (-1,[279, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(1,[145, 679]), (-1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,5,8,9⟩
def clause : Clause := [[(1,[35, 389]), (-1,[38, 359]), (-1,[39, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(1,[247, 789]), (-1,[278, 479]), (-1,[279, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (5,9,0,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,5,7,9⟩
def clause : Clause := [[(-1,[245, 479]), (1,[247, 459]), (-1,[249, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,2,4,7,9⟩
def clause : Clause := [[(1,[245, 579]), (-1,[257, 459]), (-1,[259, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (5,6,2,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,0,5,7,9⟩
def clause : Clause := [[(-1,[45, 479]), (1,[47, 459]), (-1,[49, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 5 6 8 9
def clause : Clause := [[(-1,[568, 139]), (1,[689, 135]), (-1,[589, 136]), (-1,[569, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause]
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
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.1
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.2
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    support_pent_clause p.domain hs (5,9,0,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,6,2,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [52, 49, 27], ⟨125, true, (40101/125000)⟩⟩, ⟨.polynomial 1, [10, 39, 34], ⟨347, false, (73149/200000)⟩⟩, ⟨.polynomial 2, [2, 35, 30], ⟨579, false, (266361/1000000)⟩⟩, ⟨.polynomial 3, [72, 65, 70, 66, 21], ⟨18, true, (25299/200000)⟩⟩, ⟨.polynomial 4, [74, 63, 72, 66, 20], ⟨56, true, (33043/250000)⟩⟩, ⟨.polynomial 5, [75, 46, 72, 48, 24], ⟨358, true, (7881/50000)⟩⟩, ⟨.polynomial 6, [77, 43, 74, 48, 23], ⟨346, true, (109229/1000000)⟩⟩, ⟨.polynomial 7, [74, 47, 73, 48, 26], ⟨389, true, (5701/50000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (5701/50000)⟩, ⟨346, true, (109229/1000000)⟩, ⟨358, true, (7881/50000)⟩, ⟨56, true, (33043/250000)⟩, ⟨18, true, (25299/200000)⟩, ⟨579, false, (266361/1000000)⟩, ⟨347, false, (73149/200000)⟩, ⟨125, true, (40101/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 49, 63, 50, 12], ⟨234, true, (19661/200000)⟩⟩, ⟨.polynomial 9, [52, 39, 51, 42, 11], ⟨347, true, (123411/1000000)⟩⟩, ⟨.polynomial 10, [52, 39, 51, 40, 8], ⟨148, true, (34541/250000)⟩⟩, ⟨.polynomial 11, [81, 44, 76, 49, 20], ⟨57, true, (406/3125)⟩⟩, ⟨.polynomial 12, [77, 37, 75, 43, 14], ⟨59, true, (18883/200000)⟩⟩, ⟨.polynomial 13, [52, 46, 51, 48, 22], ⟨157, true, (24441/200000)⟩⟩, ⟨.polynomial 14, [57, 39, 53, 45, 16], ⟨359, true, (273609/1000000)⟩⟩, ⟨.polynomial 15, [53, 46, 0, 48, 24], ⟨579, true, (18629/200000)⟩⟩]
def state1 : List Endpoint := [⟨579, true, (18629/200000)⟩, ⟨359, true, (273609/1000000)⟩, ⟨157, true, (24441/200000)⟩, ⟨59, true, (18883/200000)⟩, ⟨57, true, (406/3125)⟩, ⟨148, true, (34541/250000)⟩, ⟨347, true, (123411/1000000)⟩, ⟨234, true, (19661/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [85, 51, 79, 58, 23], ⟨14, true, (140967/1000000)⟩⟩, ⟨.polynomial 17, [86, 42, 77, 56, 20], ⟨15, true, (97719/1000000)⟩⟩, ⟨.polynomial 18, [69, 46, 63, 51, 15], ⟨247, true, (129883/1000000)⟩⟩, ⟨.polynomial 19, [18, 78, 68, 81, 71, 15, 39], ⟨156, true, (27463/200000)⟩⟩, ⟨.polynomial 20, [72, 78, 66, 82, 70, 79, 40], ⟨569, true, (16607/125000)⟩⟩, ⟨.polynomial 21, [64, 70, 56, 77, 63, 73, 28], ⟨246, true, (6901/62500)⟩⟩, ⟨.polynomial 22, [61, 86, 4, 15, 91, 56, 40], ⟨146, true, (76529/500000)⟩⟩, ⟨.polynomial 23, [93, 51, 10, 13, 89, 56, 28], ⟨47, true, (4603/40000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (4603/40000)⟩, ⟨146, true, (76529/500000)⟩, ⟨246, true, (6901/62500)⟩, ⟨569, true, (16607/125000)⟩, ⟨156, true, (27463/200000)⟩, ⟨247, true, (129883/1000000)⟩, ⟨15, true, (97719/1000000)⟩, ⟨14, true, (140967/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [15, 10, 78, 62, 81, 57, 32], ⟨257, true, (19363/200000)⟩⟩, ⟨.polynomial 25, [5, 53, 2, 9, 59, 49, 27], ⟨679, true, (4819/50000)⟩⟩, ⟨.polynomial 26, [2, 14, 59], ⟨45, true, (67599/200000)⟩⟩, ⟨.polynomial 27, [8, 2, 60], ⟨245, true, (159849/500000)⟩⟩, ⟨.polynomial 28, [80, 74, 7], ⟨259, true, (39857/125000)⟩⟩, ⟨.polynomial 29, [77, 75, 3], ⟨279, true, (14119/50000)⟩⟩, ⟨.polynomial 30, [20, 68, 63], ⟨345, true, (309411/1000000)⟩⟩, ⟨.polynomial 31, [64, 61, 17], ⟨145, true, (61641/200000)⟩⟩]
def state3 : List Endpoint := [⟨145, true, (61641/200000)⟩, ⟨345, true, (309411/1000000)⟩, ⟨279, true, (14119/50000)⟩, ⟨259, true, (39857/125000)⟩, ⟨245, true, (159849/500000)⟩, ⟨45, true, (67599/200000)⟩, ⟨679, true, (4819/50000)⟩, ⟨257, true, (19363/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [65, 60, 16], ⟨459, true, (55829/200000)⟩⟩, ⟨.polynomial 33, [4, 54], ⟨59, true, (14009/125000)⟩⟩, ⟨.polynomial 34, [7, 34], ⟨49, true, (23567/125000)⟩⟩, ⟨.polynomial 35, [7, 36], ⟨258, true, (199871/1000000)⟩⟩, ⟨.polynomial 36, [4], ⟨134, false, (138359/200000)⟩⟩, ⟨.polynomial 37, [6], ⟨135, false, (690589/1000000)⟩⟩, ⟨.polynomial 38, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 39, [], ⟨159, false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (690589/1000000)⟩, ⟨134, false, (138359/200000)⟩, ⟨258, true, (199871/1000000)⟩, ⟨49, true, (23567/125000)⟩, ⟨59, true, (14009/125000)⟩, ⟨459, true, (55829/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (690589/1000000)⟩, ⟨134, false, (138359/200000)⟩, ⟨258, true, (199871/1000000)⟩, ⟨49, true, (23567/125000)⟩, ⟨59, true, (14009/125000)⟩, ⟨459, true, (55829/200000)⟩, ⟨145, true, (61641/200000)⟩, ⟨345, true, (309411/1000000)⟩, ⟨279, true, (14119/50000)⟩, ⟨259, true, (39857/125000)⟩, ⟨45, true, (67599/200000)⟩, ⟨257, true, (19363/200000)⟩, ⟨47, true, (4603/40000)⟩, ⟨246, true, (6901/62500)⟩, ⟨15, true, (97719/1000000)⟩, ⟨14, true, (140967/1000000)⟩, ⟨359, true, (273609/1000000)⟩, ⟨148, true, (34541/250000)⟩, ⟨347, true, (123411/1000000)⟩, ⟨234, true, (19661/200000)⟩, ⟨389, true, (5701/50000)⟩, ⟨358, true, (7881/50000)⟩, ⟨56, true, (33043/250000)⟩, ⟨579, false, (266361/1000000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1249524963931/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 22, 23, 25, 29, 30, 31, 32, 34, 35, 37, 38, 40, 42, 43, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 76, 77, 78, 79, 81, 82, 84, 86, 87, 89, 92, 93, 94, 95, 96, 97, 99, 100, 101, 104, 106, 107, 108, 109, 110, 112, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [44, 15, 73, 79, 6, 11, 7], ⟨569, true, (41471/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [44, 65, 25, 80, 76, 68, 24], ⟨368, true, (128131/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [44, 64, 72, 81, 19, 68, 21], ⟨146, true, (203433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [42, 58, 75, 79, 15, 12, 11], ⟨456, true, (312771/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [42, 2, 74, 80, 20, 61, 52], ⟨156, true, (178279/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [41, 60, 68, 73, 65, 27, 50], ⟨689, true, (61751/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [41, 60, 67, 74, 86, 83, 77], ⟨16, true, (58443/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,9, false⟩, [40, 4, 70, 22, 17, 56, 53], ⟨679, true, (137343/1000000)⟩⟩]
def state5 : List Endpoint := [⟨679, true, (137343/1000000)⟩, ⟨16, true, (58443/500000)⟩, ⟨689, true, (61751/500000)⟩, ⟨156, true, (178279/1000000)⟩, ⟨456, true, (312771/1000000)⟩, ⟨146, true, (203433/1000000)⟩, ⟨368, true, (128131/1000000)⟩, ⟨569, true, (41471/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [40, 3, 71, 72, 29, 17, 67], ⟨346, true, (163089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [40, 62, 65, 29, 87, 21], ⟨57, true, (17483/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [41, 63, 66, 30, 84, 15, 16], ⟨79, true, (153097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [42, 64, 67, 31, 32, 45], ⟨247, false, (440823/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [43, 65, 68, 32, 80, 27, 76], ⟨267, true, (19187/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [44, 66, 69, 33, 70, 21], ⟨157, true, (15891/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [45, 67, 70, 34, 32, 21], ⟨579, true, (9317/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [43, 1, 66, 68, 24, 74], ⟨347, true, (32139/250000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (32139/250000)⟩, ⟨579, true, (9317/100000)⟩, ⟨157, true, (15891/125000)⟩, ⟨267, true, (19187/200000)⟩, ⟨247, false, (440823/1000000)⟩, ⟨79, true, (153097/1000000)⟩, ⟨57, true, (17483/125000)⟩, ⟨346, true, (163089/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [43, 1, 65, 69, 81, 20, 76], ⟨278, true, (15321/100000)⟩⟩, ⟨.polynomial 40, [93, 10, 72], ⟨13, true, (151443/500000)⟩⟩, ⟨.polynomial 41, [94, 88, 16], ⟨38, true, (314131/1000000)⟩⟩, ⟨.polynomial 42, [33, 9, 72], ⟨45, true, (347939/1000000)⟩⟩, ⟨.polynomial 43, [84, 81, 19], ⟨259, true, (87971/250000)⟩⟩, ⟨.polynomial 44, [8, 82, 13], ⟨279, true, (163139/500000)⟩⟩, ⟨.polynomial 45, [84, 83, 16], ⟨289, true, (154751/500000)⟩⟩, ⟨.polynomial 1, [7, 79, 76], ⟨345, true, (78639/250000)⟩⟩]
def state7 : List Endpoint := [⟨345, true, (78639/250000)⟩, ⟨289, true, (154751/500000)⟩, ⟨279, true, (163139/500000)⟩, ⟨259, true, (87971/250000)⟩, ⟨45, true, (347939/1000000)⟩, ⟨38, true, (314131/1000000)⟩, ⟨13, true, (151443/500000)⟩, ⟨278, true, (15321/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨345, true, (78639/250000)⟩, ⟨289, true, (154751/500000)⟩, ⟨279, true, (163139/500000)⟩, ⟨259, true, (87971/250000)⟩, ⟨45, true, (347939/1000000)⟩, ⟨38, true, (314131/1000000)⟩, ⟨13, true, (151443/500000)⟩, ⟨278, true, (15321/100000)⟩, ⟨579, true, (9317/100000)⟩, ⟨157, true, (15891/125000)⟩, ⟨247, false, (440823/1000000)⟩, ⟨79, true, (153097/1000000)⟩, ⟨346, true, (163089/1000000)⟩, ⟨16, true, (58443/500000)⟩, ⟨456, true, (312771/1000000)⟩, ⟨569, true, (41471/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (690589/1000000)⟩, ⟨134, false, (138359/200000)⟩, ⟨59, true, (14009/125000)⟩, ⟨257, true, (19363/200000)⟩, ⟨359, true, (273609/1000000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨579, false, (266361/1000000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 17, 20, 23, 24, 25, 26, 27, 30, 37, 42, 43, 45, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 102, 103, 104, 105] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 46, [48, 46, 9], ⟨145, true, (39141/125000)⟩⟩, ⟨.polynomial 2, [49, 45, 9], ⟨459, true, (27917/100000)⟩⟩, ⟨.polynomial 5, [71, 55, 7, 2, 40], ⟨358, true, (11523/62500)⟩⟩, ⟨.polynomial 47, [8, 25, 70, 0, 40], ⟨389, true, (40441/250000)⟩⟩, ⟨.polynomial 9, [4, 50, 58, 52, 32], ⟨347, true, (129427/1000000)⟩⟩, ⟨.polynomial 11, [74, 53, 9, 56, 36], ⟨57, true, (7077/50000)⟩⟩, ⟨.polynomial 13, [58, 54, 57, 5, 37], ⟨157, true, (63979/500000)⟩⟩, ⟨.polynomial 14, [7, 50, 59, 5, 35], ⟨359, true, (279763/1000000)⟩⟩]
def state8 : List Endpoint := [⟨359, true, (279763/1000000)⟩, ⟨157, true, (63979/500000)⟩, ⟨57, true, (7077/50000)⟩, ⟨347, true, (129427/1000000)⟩, ⟨389, true, (40441/250000)⟩, ⟨358, true, (11523/62500)⟩, ⟨459, true, (27917/100000)⟩, ⟨145, true, (39141/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [59, 6, 0, 56, 39], ⟨579, true, (94211/1000000)⟩⟩, ⟨.polynomial 17, [15, 52, 74, 61, 38], ⟨15, true, (50469/500000)⟩⟩, ⟨.polynomial 17, [16, 53, 75, 62, 45], ⟨139, true, (110341/1000000)⟩⟩, ⟨.polynomial 18, [32, 55, 13, 59, 36], ⟨247, true, (147723/1000000)⟩⟩, ⟨.polynomial 48, [19, 56, 14, 57, 22], ⟨789, true, (101157/1000000)⟩⟩, ⟨.polynomial 49, [13, 26, 12, 81, 65, 79, 32], ⟨56, true, (155201/1000000)⟩⟩, ⟨.polynomial 50, [14, 78, 61, 82, 67, 0, 44], ⟨46, true, (99831/1000000)⟩⟩, ⟨.polynomial 21, [15, 72, 14, 77, 69, 73, 33], ⟨246, true, (72589/500000)⟩⟩]
def state9 : List Endpoint := [⟨246, true, (72589/500000)⟩, ⟨46, true, (99831/1000000)⟩, ⟨56, true, (155201/1000000)⟩, ⟨789, true, (101157/1000000)⟩, ⟨247, true, (147723/1000000)⟩, ⟨139, true, (110341/1000000)⟩, ⟨15, true, (50469/500000)⟩, ⟨579, true, (94211/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [20, 5, 14, 22, 36, 70, 34], ⟨49, true, (251121/1000000)⟩⟩, ⟨.polynomial 52, [31, 6, 32, 71, 15, 67, 35], ⟨469, true, (195749/1000000)⟩⟩, ⟨.polynomial 53, [87, 64, 8, 13, 24, 66, 36], ⟨47, true, (125933/1000000)⟩⟩, ⟨.polynomial 24, [43, 12, 79, 70, 82, 67, 38], ⟨257, true, (121131/1000000)⟩⟩, ⟨.polynomial 54, [88, 5, 32], ⟨34, true, (4449/12500)⟩⟩, ⟨.polynomial 26, [2, 15, 69], ⟨45, true, (360473/1000000)⟩⟩, ⟨.polynomial 27, [10, 2, 70], ⟨245, true, (180927/500000)⟩⟩, ⟨.polynomial 55, [7, 78, 5], ⟨249, true, (433927/1000000)⟩⟩]
def state10 : List Endpoint := [⟨249, true, (433927/1000000)⟩, ⟨245, true, (180927/500000)⟩, ⟨45, true, (360473/1000000)⟩, ⟨34, true, (4449/12500)⟩, ⟨257, true, (121131/1000000)⟩, ⟨47, true, (125933/1000000)⟩, ⟨469, true, (195749/1000000)⟩, ⟨49, true, (251121/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [19, 75, 72], ⟨345, true, (315427/1000000)⟩⟩, ⟨.polynomial 56, [43, 17, 41], ⟨139, false, (329913/500000)⟩⟩, ⟨.polynomial 31, [74, 72, 19], ⟨145, true, (156979/500000)⟩⟩, ⟨.polynomial 32, [75, 71, 18], ⟨459, true, (280211/1000000)⟩⟩, ⟨.polynomial 57, [45], ⟨358, true, (1/5)⟩⟩, ⟨.polynomial 33, [32, 69], ⟨59, true, (123681/1000000)⟩⟩, ⟨.polynomial 58, [2, 47], ⟨589, true, (212007/1000000)⟩⟩, ⟨.polynomial 35, [8, 48], ⟨258, true, (136889/500000)⟩⟩]
def state11 : List Endpoint := [⟨258, true, (136889/500000)⟩, ⟨589, true, (212007/1000000)⟩, ⟨59, true, (123681/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨459, true, (280211/1000000)⟩, ⟨145, true, (156979/500000)⟩, ⟨139, false, (329913/500000)⟩, ⟨345, true, (315427/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 36, [5], ⟨134, false, (343021/500000)⟩⟩, ⟨.polynomial 37, [8], ⟨135, false, (684573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 18, 19, 104, 39, 95, 87], ⟨368, true, (142687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [75, 93, 21, 105, 14, 59, 10], ⟨346, true, (164853/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [75, 92, 100, 106, 6, 39, 5], ⟨569, true, (91233/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [76, 93, 101, 107, 48, 39, 24], ⟨679, true, (38153/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [72, 88, 95, 100, 15, 13, 11], ⟨456, true, (321231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [73, 89, 96, 101, 40, 35, 81], ⟨689, true, (135031/1000000)⟩⟩]
def state12 : List Endpoint := [⟨689, true, (135031/1000000)⟩, ⟨456, true, (321231/1000000)⟩, ⟨679, true, (38153/250000)⟩, ⟨569, true, (91233/500000)⟩, ⟨346, true, (164853/1000000)⟩, ⟨368, true, (142687/1000000)⟩, ⟨135, false, (684573/1000000)⟩, ⟨134, false, (343021/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨689, true, (135031/1000000)⟩, ⟨456, true, (321231/1000000)⟩, ⟨679, true, (38153/250000)⟩, ⟨569, true, (91233/500000)⟩, ⟨346, true, (164853/1000000)⟩, ⟨368, true, (142687/1000000)⟩, ⟨135, false, (684573/1000000)⟩, ⟨134, false, (343021/500000)⟩, ⟨258, true, (136889/500000)⟩, ⟨59, true, (123681/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨459, true, (280211/1000000)⟩, ⟨145, true, (156979/500000)⟩, ⟨139, false, (329913/500000)⟩, ⟨345, true, (315427/1000000)⟩, ⟨249, true, (433927/1000000)⟩, ⟨245, true, (180927/500000)⟩, ⟨45, true, (360473/1000000)⟩, ⟨257, true, (121131/1000000)⟩, ⟨47, true, (125933/1000000)⟩, ⟨49, true, (251121/1000000)⟩, ⟨246, true, (72589/500000)⟩, ⟨46, true, (99831/1000000)⟩, ⟨247, true, (147723/1000000)⟩, ⟨359, true, (279763/1000000)⟩, ⟨347, true, (129427/1000000)⟩, ⟨289, true, (154751/500000)⟩, ⟨259, true, (87971/250000)⟩, ⟨13, true, (151443/500000)⟩, ⟨247, false, (440823/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 28, 32, 35, 41, 43, 46, 50, 57, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [39, 54, 60, 67, 75, 28, 70], ⟨16, true, (59977/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [39, 54, 19, 24, 28, 12], ⟨579, true, (96619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [39, 55, 58, 27, 75, 19], ⟨57, true, (143653/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [40, 56, 59, 28, 74, 23, 12], ⟨79, true, (171341/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [41, 57, 60, 29, 71, 25, 67], ⟨267, true, (50897/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [42, 58, 61, 30, 62, 17], ⟨157, true, (64049/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [41, 0, 57, 59, 20, 65], ⟨347, true, (64787/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [41, 5, 56, 60, 23, 22], ⟨247, true, (163603/1000000)⟩⟩]
def state13 : List Endpoint := [⟨247, true, (163603/1000000)⟩, ⟨347, true, (64787/500000)⟩, ⟨157, true, (64049/500000)⟩, ⟨267, true, (50897/500000)⟩, ⟨79, true, (171341/1000000)⟩, ⟨57, true, (143653/1000000)⟩, ⟨579, true, (96619/1000000)⟩, ⟨16, true, (59977/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [42, 6, 57, 61, 72, 16, 34], ⟨278, true, (43669/250000)⟩⟩, ⟨.polynomial 40, [81, 8, 64], ⟨13, true, (152977/500000)⟩⟩, ⟨.polynomial 41, [82, 79, 15], ⟨38, true, (328687/1000000)⟩⟩, ⟨.polynomial 42, [30, 8, 64], ⟨45, true, (181293/500000)⟩⟩, ⟨.polynomial 59, [4, 30, 65], ⟨245, true, (188867/500000)⟩⟩, ⟨.polynomial 43, [76, 73, 16], ⟨259, true, (184233/500000)⟩⟩, ⟨.polynomial 44, [9, 74, 16], ⟨279, true, (173703/500000)⟩⟩, ⟨.polynomial 45, [76, 75, 15], ⟨289, true, (321031/1000000)⟩⟩]
def state14 : List Endpoint := [⟨289, true, (321031/1000000)⟩, ⟨279, true, (173703/500000)⟩, ⟨259, true, (184233/500000)⟩, ⟨245, true, (188867/500000)⟩, ⟨45, true, (181293/500000)⟩, ⟨38, true, (328687/1000000)⟩, ⟨13, true, (152977/500000)⟩, ⟨278, true, (43669/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 1, [9, 72, 69], ⟨345, true, (157787/500000)⟩⟩, ⟨.polynomial 46, [70, 68, 11], ⟨145, true, (157049/500000)⟩⟩, ⟨.polynomial 2, [71, 67, 16], ⟨459, true, (282619/1000000)⟩⟩, ⟨.polynomial 47, [8, 43, 90, 29, 62], ⟨389, true, (17397/100000)⟩⟩, ⟨.polynomial 60, [7, 69, 35, 73, 54], ⟨247, true, (166867/1000000)⟩⟩, ⟨.polynomial 9, [4, 72, 80, 74, 56], ⟨347, true, (129599/1000000)⟩⟩, ⟨.polynomial 11, [95, 75, 10, 78, 59], ⟨57, true, (144009/1000000)⟩⟩, ⟨.polynomial 61, [41, 4, 9, 76, 61], ⟨579, true, (99277/1000000)⟩⟩]
def state15 : List Endpoint := [⟨579, true, (99277/1000000)⟩, ⟨57, true, (144009/1000000)⟩, ⟨347, true, (129599/1000000)⟩, ⟨247, true, (166867/1000000)⟩, ⟨389, true, (17397/100000)⟩, ⟨459, true, (282619/1000000)⟩, ⟨145, true, (157049/500000)⟩, ⟨345, true, (157787/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 13, [81, 77, 80, 6, 61], ⟨157, true, (128121/1000000)⟩⟩, ⟨.polynomial 14, [8, 73, 82, 6, 60], ⟨359, true, (141367/500000)⟩⟩, ⟨.polynomial 17, [16, 74, 96, 83, 39], ⟨15, true, (105987/1000000)⟩⟩, ⟨.polynomial 17, [17, 75, 97, 84, 68], ⟨139, true, (110793/1000000)⟩⟩, ⟨.polynomial 48, [19, 77, 13, 78, 57], ⟨789, true, (110143/1000000)⟩⟩, ⟨.polynomial 49, [12, 28, 11, 101, 86, 51, 36], ⟨56, true, (8133/50000)⟩⟩, ⟨.polynomial 50, [13, 99, 82, 102, 88, 0, 66], ⟨46, true, (20267/200000)⟩⟩, ⟨.polynomial 21, [14, 93, 13, 98, 90, 94, 37], ⟨246, true, (36681/250000)⟩⟩]
def state16 : List Endpoint := [⟨246, true, (36681/250000)⟩, ⟨46, true, (20267/200000)⟩, ⟨56, true, (8133/50000)⟩, ⟨789, true, (110143/1000000)⟩, ⟨139, true, (110793/1000000)⟩, ⟨15, true, (105987/1000000)⟩, ⟨359, true, (141367/500000)⟩, ⟨157, true, (128121/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨246, true, (36681/250000)⟩, ⟨46, true, (20267/200000)⟩, ⟨56, true, (8133/50000)⟩, ⟨789, true, (110143/1000000)⟩, ⟨139, true, (110793/1000000)⟩, ⟨15, true, (105987/1000000)⟩, ⟨359, true, (141367/500000)⟩, ⟨157, true, (128121/1000000)⟩, ⟨579, true, (99277/1000000)⟩, ⟨57, true, (144009/1000000)⟩, ⟨347, true, (129599/1000000)⟩, ⟨247, true, (166867/1000000)⟩, ⟨389, true, (17397/100000)⟩, ⟨459, true, (282619/1000000)⟩, ⟨289, true, (321031/1000000)⟩, ⟨279, true, (173703/500000)⟩, ⟨259, true, (184233/500000)⟩, ⟨45, true, (181293/500000)⟩, ⟨38, true, (328687/1000000)⟩, ⟨13, true, (152977/500000)⟩, ⟨79, true, (171341/1000000)⟩, ⟨456, true, (321231/1000000)⟩, ⟨569, true, (91233/500000)⟩, ⟨346, true, (164853/1000000)⟩, ⟨135, false, (684573/1000000)⟩, ⟨134, false, (343021/500000)⟩, ⟨59, true, (123681/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨247, false, (440823/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 28, 33, 35, 36, 38, 39, 41, 42, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [17, 4, 13, 19, 26, 58, 24], ⟨49, true, (133179/500000)⟩⟩, ⟨.polynomial 52, [22, 5, 23, 59, 14, 55, 25], ⟨469, true, (210423/1000000)⟩⟩, ⟨.polynomial 53, [74, 52, 7, 12, 21, 54, 26], ⟨47, true, (64219/500000)⟩⟩, ⟨.polynomial 24, [34, 10, 67, 58, 70, 55, 28], ⟨257, true, (12217/100000)⟩⟩, ⟨.polynomial 54, [75, 5, 27], ⟨34, true, (89797/250000)⟩⟩, ⟨.polynomial 26, [2, 14, 57], ⟨45, true, (365447/1000000)⟩⟩, ⟨.polynomial 27, [17, 2, 58], ⟨245, true, (382037/1000000)⟩⟩, ⟨.polynomial 55, [7, 66, 5], ⟨249, true, (450147/1000000)⟩⟩]
def state17 : List Endpoint := [⟨249, true, (450147/1000000)⟩, ⟨245, true, (382037/1000000)⟩, ⟨45, true, (365447/1000000)⟩, ⟨34, true, (89797/250000)⟩, ⟨257, true, (12217/100000)⟩, ⟨47, true, (64219/500000)⟩, ⟨469, true, (210423/1000000)⟩, ⟨49, true, (133179/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [18, 63, 60], ⟨345, true, (315599/1000000)⟩⟩, ⟨.polynomial 31, [61, 59, 16], ⟨145, true, (314121/1000000)⟩⟩, ⟨.polynomial 32, [62, 58, 18], ⟨459, true, (285277/1000000)⟩⟩, ⟨.polynomial 33, [27, 55], ⟨59, true, (12951/100000)⟩⟩, ⟨.polynomial 58, [1, 41], ⟨589, true, (1349/6250)⟩⟩, ⟨.polynomial 35, [6, 42], ⟨258, true, (36131/125000)⟩⟩, ⟨.polynomial 62, [35, 43], ⟨568, true, (121521/500000)⟩⟩, ⟨.polynomial 36, [5], ⟨134, false, (685879/1000000)⟩⟩]
def state18 : List Endpoint := [⟨134, false, (685879/1000000)⟩, ⟨568, true, (121521/500000)⟩, ⟨258, true, (36131/125000)⟩, ⟨589, true, (1349/6250)⟩, ⟨59, true, (12951/100000)⟩, ⟨459, true, (285277/1000000)⟩, ⟨145, true, (314121/1000000)⟩, ⟨345, true, (315599/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 37, [7], ⟨135, false, (684401/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [62, 17, 18, 90, 35, 82, 74], ⟨368, true, (73261/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [62, 80, 20, 91, 13, 49, 9], ⟨346, true, (33067/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [62, 79, 87, 92, 7, 35, 6], ⟨569, true, (94961/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [63, 80, 88, 93, 40, 35, 23], ⟨679, true, (165573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [60, 75, 82, 87, 14, 12, 11], ⟨456, true, (64869/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [61, 76, 83, 88, 36, 34, 68], ⟨689, true, (4329/31250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [61, 76, 82, 89, 97, 42, 92], ⟨16, true, (30087/250000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (30087/250000)⟩, ⟨689, true, (4329/31250)⟩, ⟨456, true, (64869/200000)⟩, ⟨679, true, (165573/1000000)⟩, ⟨569, true, (94961/500000)⟩, ⟨346, true, (33067/200000)⟩, ⟨368, true, (73261/500000)⟩, ⟨135, false, (684401/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 5,9, false⟩, [61, 76, 20, 35, 40, 13], ⟨579, true, (100173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [61, 77, 80, 35, 97, 19], ⟨57, true, (144491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [62, 78, 81, 36, 96, 25, 14], ⟨79, true, (88887/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [63, 79, 82, 37, 93, 27, 89], ⟨267, true, (20411/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [64, 80, 83, 38, 84, 18], ⟨157, true, (41/320)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [63, 0, 79, 81, 20, 87], ⟨347, true, (129603/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [63, 5, 78, 82, 24, 29], ⟨47, true, (129891/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [64, 6, 79, 83, 24, 23], ⟨247, true, (171087/1000000)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (171087/1000000)⟩, ⟨47, true, (129891/1000000)⟩, ⟨347, true, (129603/1000000)⟩, ⟨157, true, (41/320)⟩, ⟨267, true, (20411/200000)⟩, ⟨79, true, (88887/500000)⟩, ⟨57, true, (144491/1000000)⟩, ⟨579, true, (100173/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨247, true, (171087/1000000)⟩, ⟨47, true, (129891/1000000)⟩, ⟨347, true, (129603/1000000)⟩, ⟨157, true, (41/320)⟩, ⟨267, true, (20411/200000)⟩, ⟨79, true, (88887/500000)⟩, ⟨57, true, (144491/1000000)⟩, ⟨579, true, (100173/1000000)⟩, ⟨16, true, (30087/250000)⟩, ⟨689, true, (4329/31250)⟩, ⟨456, true, (64869/200000)⟩, ⟨679, true, (165573/1000000)⟩, ⟨569, true, (94961/500000)⟩, ⟨346, true, (33067/200000)⟩, ⟨368, true, (73261/500000)⟩, ⟨135, false, (684401/1000000)⟩, ⟨134, false, (685879/1000000)⟩, ⟨568, true, (121521/500000)⟩, ⟨258, true, (36131/125000)⟩, ⟨59, true, (12951/100000)⟩, ⟨249, true, (450147/1000000)⟩, ⟨257, true, (12217/100000)⟩, ⟨49, true, (133179/500000)⟩, ⟨46, true, (20267/200000)⟩, ⟨359, true, (141367/500000)⟩, ⟨289, true, (321031/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨247, false, (440823/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 24, 28, 31, 33, 38, 46, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [32, 7, 46, 50, 60, 18, 25], ⟨278, true, (36037/200000)⟩⟩, ⟨.polynomial 40, [69, 9, 53], ⟨13, true, (76587/250000)⟩⟩, ⟨.polynomial 41, [70, 67, 16], ⟨38, true, (166261/500000)⟩⟩, ⟨.polynomial 42, [4, 9, 53], ⟨45, true, (183691/500000)⟩⟩, ⟨.polynomial 59, [4, 25, 54], ⟨245, true, (386257/1000000)⟩⟩, ⟨.polynomial 43, [64, 62, 17], ⟨259, true, (187961/500000)⟩⟩, ⟨.polynomial 44, [10, 63, 17], ⟨279, true, (90157/250000)⟩⟩, ⟨.polynomial 1, [9, 60, 57], ⟨345, true, (315603/1000000)⟩⟩]
def state21 : List Endpoint := [⟨345, true, (315603/1000000)⟩, ⟨279, true, (90157/250000)⟩, ⟨259, true, (187961/500000)⟩, ⟨245, true, (386257/1000000)⟩, ⟨45, true, (183691/500000)⟩, ⟨38, true, (166261/500000)⟩, ⟨13, true, (76587/250000)⟩, ⟨278, true, (36037/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 46, [58, 56, 11], ⟨145, true, (2513/8000)⟩⟩, ⟨.polynomial 2, [59, 55, 16], ⟨459, true, (286173/1000000)⟩⟩, ⟨.polynomial 47, [7, 34, 77, 36, 50], ⟨389, true, (44099/250000)⟩⟩, ⟨.polynomial 63, [7, 57, 33, 61, 43], ⟨47, true, (130289/1000000)⟩⟩, ⟨.polynomial 60, [7, 58, 32, 62, 44], ⟨247, true, (85977/500000)⟩⟩, ⟨.polynomial 9, [5, 61, 69, 63, 46], ⟨347, true, (32401/250000)⟩⟩, ⟨.polynomial 11, [83, 64, 10, 67, 49], ⟨57, true, (144817/1000000)⟩⟩, ⟨.polynomial 13, [69, 65, 68, 6, 50], ⟨157, true, (64063/500000)⟩⟩]
def state22 : List Endpoint := [⟨157, true, (64063/500000)⟩, ⟨57, true, (144817/1000000)⟩, ⟨347, true, (32401/250000)⟩, ⟨247, true, (85977/500000)⟩, ⟨47, true, (130289/1000000)⟩, ⟨389, true, (44099/250000)⟩, ⟨459, true, (286173/1000000)⟩, ⟨145, true, (2513/8000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 14, [8, 61, 70, 6, 49], ⟨359, true, (285623/1000000)⟩⟩, ⟨.polynomial 17, [15, 62, 83, 71, 55], ⟨139, true, (110851/1000000)⟩⟩, ⟨.polynomial 18, [39, 64, 11, 68, 45], ⟨579, true, (20371/200000)⟩⟩, ⟨.polynomial 48, [18, 65, 12, 66, 46], ⟨789, true, (57047/500000)⟩⟩, ⟨.polynomial 64, [79, 17, 37, 92, 38, 88, 60], ⟨268, true, (3787/40000)⟩⟩, ⟨.polynomial 49, [13, 29, 12, 89, 75, 44, 37], ⟨56, true, (81933/500000)⟩⟩, ⟨.polynomial 50, [14, 87, 71, 90, 77, 0, 56], ⟨46, true, (50777/500000)⟩⟩, ⟨.polynomial 21, [15, 81, 14, 86, 79, 82, 38], ⟨246, true, (9173/62500)⟩⟩]
def state23 : List Endpoint := [⟨246, true, (9173/62500)⟩, ⟨46, true, (50777/500000)⟩, ⟨56, true, (81933/500000)⟩, ⟨268, true, (3787/40000)⟩, ⟨789, true, (57047/500000)⟩, ⟨579, true, (20371/200000)⟩, ⟨139, true, (110851/1000000)⟩, ⟨359, true, (285623/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 51, [20, 6, 14, 22, 43, 80, 39], ⟨49, true, (136411/500000)⟩⟩, ⟨.polynomial 52, [35, 7, 37, 81, 15, 77, 40], ⟨469, true, (216397/1000000)⟩⟩, ⟨.polynomial 24, [56, 10, 87, 79, 90, 76, 42], ⟨257, true, (611/5000)⟩⟩, ⟨.polynomial 54, [95, 4, 40], ⟨34, true, (359889/1000000)⟩⟩, ⟨.polynomial 26, [16, 13, 78], ⟨45, true, (184053/500000)⟩⟩, ⟨.polynomial 27, [16, 2, 79], ⟨245, true, (193577/500000)⟩⟩, ⟨.polynomial 55, [6, 87, 4], ⟨249, true, (91233/200000)⟩⟩, ⟨.polynomial 65, [10, 88, 40], ⟨289, true, (326203/1000000)⟩⟩]
def state24 : List Endpoint := [⟨289, true, (326203/1000000)⟩, ⟨249, true, (91233/200000)⟩, ⟨245, true, (193577/500000)⟩, ⟨45, true, (184053/500000)⟩, ⟨34, true, (359889/1000000)⟩, ⟨257, true, (611/5000)⟩, ⟨469, true, (216397/1000000)⟩, ⟨49, true, (136411/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨289, true, (326203/1000000)⟩, ⟨249, true, (91233/200000)⟩, ⟨245, true, (193577/500000)⟩, ⟨45, true, (184053/500000)⟩, ⟨34, true, (359889/1000000)⟩, ⟨257, true, (611/5000)⟩, ⟨49, true, (136411/500000)⟩, ⟨246, true, (9173/62500)⟩, ⟨46, true, (50777/500000)⟩, ⟨56, true, (81933/500000)⟩, ⟨268, true, (3787/40000)⟩, ⟨789, true, (57047/500000)⟩, ⟨579, true, (20371/200000)⟩, ⟨359, true, (285623/1000000)⟩, ⟨157, true, (64063/500000)⟩, ⟨347, true, (32401/250000)⟩, ⟨389, true, (44099/250000)⟩, ⟨279, true, (90157/250000)⟩, ⟨259, true, (187961/500000)⟩, ⟨38, true, (166261/500000)⟩, ⟨13, true, (76587/250000)⟩, ⟨79, true, (88887/500000)⟩, ⟨456, true, (64869/200000)⟩, ⟨358, true, (1/5)⟩, ⟨247, false, (440823/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 21, 25, 26, 29, 30, 37, 42, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [15, 49, 46], ⟨345, true, (78901/250000)⟩⟩, ⟨.polynomial 31, [47, 45, 15], ⟨145, true, (157063/500000)⟩⟩, ⟨.polynomial 32, [48, 44, 14], ⟨459, true, (57571/200000)⟩⟩, ⟨.polynomial 33, [21, 41], ⟨59, true, (13213/100000)⟩⟩, ⟨.polynomial 58, [1, 29], ⟨589, true, (21779/100000)⟩⟩, ⟨.polynomial 35, [7, 30], ⟨258, true, (7323/25000)⟩⟩, ⟨.polynomial 62, [28, 31], ⟨568, true, (122699/500000)⟩⟩, ⟨.polynomial 36, [5], ⟨134, false, (342937/500000)⟩⟩]
def state25 : List Endpoint := [⟨134, false, (342937/500000)⟩, ⟨568, true, (122699/500000)⟩, ⟨258, true, (7323/25000)⟩, ⟨589, true, (21779/100000)⟩, ⟨59, true, (13213/100000)⟩, ⟨459, true, (57571/200000)⟩, ⟨145, true, (157063/500000)⟩, ⟨345, true, (78901/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [7], ⟨135, false, (171099/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [48, 16, 17, 75, 28, 67, 60], ⟨368, true, (147409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [48, 65, 19, 76, 14, 37, 9], ⟨346, true, (82717/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [48, 21, 72, 77, 7, 29, 6], ⟨569, true, (38663/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [49, 22, 73, 78, 33, 29, 23], ⟨679, true, (171919/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [46, 61, 67, 72, 15, 12, 11], ⟨456, true, (325103/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [47, 62, 68, 73, 14, 30, 54], ⟨689, true, (2182/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [47, 62, 68, 74, 82, 35, 77], ⟨16, true, (60199/500000)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (60199/500000)⟩, ⟨689, true, (2182/15625)⟩, ⟨456, true, (325103/1000000)⟩, ⟨679, true, (171919/1000000)⟩, ⟨569, true, (38663/200000)⟩, ⟨346, true, (82717/500000)⟩, ⟨368, true, (147409/1000000)⟩, ⟨135, false, (171099/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [47, 62, 65, 31, 81, 19], ⟨57, true, (144939/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [48, 63, 66, 32, 80, 23, 13], ⟨79, true, (903/5000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [49, 64, 67, 33, 77, 25, 73], ⟨267, true, (51031/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [48, 31, 61, 65, 22, 25], ⟨47, true, (131767/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [49, 32, 62, 66, 22, 21], ⟨247, true, (2709/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [50, 33, 63, 67, 77, 15, 21], ⟨278, true, (45511/250000)⟩⟩, ⟨.polynomial 40, [86, 6, 70], ⟨13, true, (153199/500000)⟩⟩, ⟨.polynomial 41, [87, 84, 13], ⟨38, true, (333409/1000000)⟩⟩]
def state27 : List Endpoint := [⟨38, true, (333409/1000000)⟩, ⟨13, true, (153199/500000)⟩, ⟨278, true, (45511/250000)⟩, ⟨247, true, (2709/15625)⟩, ⟨47, true, (131767/1000000)⟩, ⟨267, true, (51031/500000)⟩, ⟨79, true, (903/5000)⟩, ⟨57, true, (144939/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 42, [4, 7, 70], ⟨45, true, (184853/500000)⟩⟩, ⟨.polynomial 59, [4, 30, 71], ⟨245, true, (12143/31250)⟩⟩, ⟨.polynomial 43, [81, 79, 14], ⟨259, true, (75863/200000)⟩⟩, ⟨.polynomial 44, [8, 80, 14], ⟨279, true, (366981/1000000)⟩⟩, ⟨.polynomial 47, [4, 41, 91, 51, 64], ⟨389, true, (88913/500000)⟩⟩, ⟨.polynomial 63, [4, 71, 35, 75, 58], ⟨47, true, (2064/15625)⟩⟩, ⟨.polynomial 60, [4, 72, 31, 76, 59], ⟨247, true, (43417/250000)⟩⟩, ⟨.polynomial 11, [96, 77, 6, 80, 62], ⟨57, true, (145209/1000000)⟩⟩]
def state28 : List Endpoint := [⟨57, true, (145209/1000000)⟩, ⟨247, true, (43417/250000)⟩, ⟨47, true, (2064/15625)⟩, ⟨389, true, (88913/500000)⟩, ⟨279, true, (366981/1000000)⟩, ⟨259, true, (75863/200000)⟩, ⟨245, true, (12143/31250)⟩, ⟨45, true, (184853/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 17, [9, 73, 94, 82, 66], ⟨139, true, (110859/1000000)⟩⟩, ⟨.polynomial 18, [38, 75, 5, 79, 57], ⟨579, true, (51601/500000)⟩⟩, ⟨.polynomial 48, [12, 76, 6, 77, 58], ⟨789, true, (115827/1000000)⟩⟩, ⟨.polynomial 64, [90, 11, 28, 103, 29, 99, 71], ⟨268, true, (47727/500000)⟩⟩, ⟨.polynomial 49, [35, 20, 34, 100, 86, 44, 28], ⟨56, true, (164033/1000000)⟩⟩, ⟨.polynomial 50, [36, 98, 82, 101, 88, 0, 67], ⟨46, true, (6349/62500)⟩⟩, ⟨.polynomial 21, [37, 92, 36, 97, 90, 93, 29], ⟨246, true, (14677/100000)⟩⟩, ⟨.polynomial 51, [14, 6, 36, 16, 35, 91, 30], ⟨49, true, (275703/1000000)⟩⟩]
def state29 : List Endpoint := [⟨49, true, (275703/1000000)⟩, ⟨246, true, (14677/100000)⟩, ⟨46, true, (6349/62500)⟩, ⟨56, true, (164033/1000000)⟩, ⟨268, true, (47727/500000)⟩, ⟨789, true, (115827/1000000)⟩, ⟨579, true, (51601/500000)⟩, ⟨139, true, (110859/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨49, true, (275703/1000000)⟩, ⟨246, true, (14677/100000)⟩, ⟨46, true, (6349/62500)⟩, ⟨56, true, (164033/1000000)⟩, ⟨268, true, (47727/500000)⟩, ⟨789, true, (115827/1000000)⟩, ⟨579, true, (51601/500000)⟩, ⟨139, true, (110859/1000000)⟩, ⟨57, true, (145209/1000000)⟩, ⟨247, true, (43417/250000)⟩, ⟨47, true, (2064/15625)⟩, ⟨389, true, (88913/500000)⟩, ⟨279, true, (366981/1000000)⟩, ⟨259, true, (75863/200000)⟩, ⟨38, true, (333409/1000000)⟩, ⟨13, true, (153199/500000)⟩, ⟨79, true, (903/5000)⟩, ⟨689, true, (2182/15625)⟩, ⟨456, true, (325103/1000000)⟩, ⟨569, true, (38663/200000)⟩, ⟨346, true, (82717/500000)⟩, ⟨135, false, (171099/250000)⟩, ⟨134, false, (342937/500000)⟩, ⟨459, true, (57571/200000)⟩, ⟨145, true, (157063/500000)⟩, ⟨345, true, (78901/250000)⟩, ⟨157, true, (64063/500000)⟩, ⟨347, true, (32401/250000)⟩, ⟨358, true, (1/5)⟩, ⟨247, false, (440823/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 22, 25, 26, 28, 29, 31, 32, 37, 38, 39, 54, 55, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 52, [18, 7, 19, 57, 23, 53, 21], ⟨469, true, (109493/500000)⟩⟩, ⟨.polynomial 24, [33, 27, 63, 55, 66, 52, 23], ⟨257, true, (122201/1000000)⟩⟩, ⟨.polynomial 54, [71, 4, 22], ⟨34, true, (180009/500000)⟩⟩, ⟨.polynomial 26, [13, 11, 54], ⟨45, true, (74061/200000)⟩⟩, ⟨.polynomial 27, [13, 2, 55], ⟨245, true, (388869/1000000)⟩⟩, ⟨.polynomial 55, [6, 63, 4], ⟨249, true, (114689/250000)⟩⟩, ⟨.polynomial 65, [10, 64, 23], ⟨289, true, (164051/500000)⟩⟩, ⟨.polynomial 32, [58, 54, 13], ⟨459, true, (144601/500000)⟩⟩]
def state30 : List Endpoint := [⟨459, true, (144601/500000)⟩, ⟨289, true, (164051/500000)⟩, ⟨249, true, (114689/250000)⟩, ⟨245, true, (388869/1000000)⟩, ⟨45, true, (74061/200000)⟩, ⟨34, true, (180009/500000)⟩, ⟨257, true, (122201/1000000)⟩, ⟨469, true, (109493/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 33, [21, 51], ⟨59, true, (133323/1000000)⟩⟩, ⟨.polynomial 58, [1, 39], ⟨589, true, (218809/1000000)⟩⟩, ⟨.polynomial 35, [5, 40], ⟨258, true, (294217/1000000)⟩⟩, ⟨.polynomial 62, [29, 41], ⟨568, true, (61493/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [56, 13, 14, 83, 26, 75, 68], ⟨368, true, (147611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [56, 73, 16, 84, 10, 45, 38], ⟨346, true, (165453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [56, 18, 80, 85, 5, 27, 4], ⟨569, true, (38977/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [57, 19, 81, 86, 31, 27, 20], ⟨679, true, (87409/500000)⟩⟩]
def state31 : List Endpoint := [⟨679, true, (87409/500000)⟩, ⟨569, true, (38977/200000)⟩, ⟨346, true, (165453/1000000)⟩, ⟨368, true, (147611/1000000)⟩, ⟨568, true, (61493/250000)⟩, ⟨258, true, (294217/1000000)⟩, ⟨589, true, (218809/1000000)⟩, ⟨59, true, (133323/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [54, 69, 75, 80, 11, 41, 40], ⟨456, true, (81339/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [55, 70, 76, 81, 10, 28, 62], ⟨689, true, (70069/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [55, 70, 76, 82, 90, 33, 85], ⟨16, true, (24081/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [55, 70, 73, 46, 89, 15], ⟨57, true, (14531/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [56, 71, 74, 47, 88, 20, 11], ⟨79, true, (45469/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [57, 72, 75, 48, 85, 22, 81], ⟨267, true, (102063/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [56, 28, 69, 73, 18, 22], ⟨47, true, (132811/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [57, 29, 70, 74, 18, 17], ⟨247, true, (174261/1000000)⟩⟩]
def state32 : List Endpoint := [⟨247, true, (174261/1000000)⟩, ⟨47, true, (132811/1000000)⟩, ⟨267, true, (102063/1000000)⟩, ⟨79, true, (45469/250000)⟩, ⟨57, true, (14531/100000)⟩, ⟨16, true, (24081/200000)⟩, ⟨689, true, (70069/500000)⟩, ⟨456, true, (81339/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [58, 30, 71, 75, 85, 13, 17], ⟨278, true, (182701/1000000)⟩⟩, ⟨.polynomial 40, [94, 6, 78], ⟨13, true, (61281/200000)⟩⟩, ⟨.polynomial 41, [95, 92, 13], ⟨38, true, (333611/1000000)⟩⟩, ⟨.polynomial 42, [4, 7, 78], ⟨45, true, (371121/1000000)⟩⟩, ⟨.polynomial 59, [4, 26, 79], ⟨245, true, (194731/500000)⟩⟩, ⟨.polynomial 43, [89, 87, 14], ⟨259, true, (76177/200000)⟩⟩, ⟨.polynomial 44, [8, 88, 14], ⟨279, true, (369881/1000000)⟩⟩, ⟨.polynomial 63, [3, 78, 31, 82, 65], ⟨47, true, (132979/1000000)⟩⟩]
def state33 : List Endpoint := [⟨47, true, (132979/1000000)⟩, ⟨279, true, (369881/1000000)⟩, ⟨259, true, (76177/200000)⟩, ⟨245, true, (194731/500000)⟩, ⟨45, true, (371121/1000000)⟩, ⟨38, true, (333611/1000000)⟩, ⟨13, true, (61281/200000)⟩, ⟨278, true, (182701/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨47, true, (132979/1000000)⟩, ⟨279, true, (369881/1000000)⟩, ⟨259, true, (76177/200000)⟩, ⟨245, true, (194731/500000)⟩, ⟨45, true, (371121/1000000)⟩, ⟨38, true, (333611/1000000)⟩, ⟨13, true, (61281/200000)⟩, ⟨278, true, (182701/1000000)⟩, ⟨267, true, (102063/1000000)⟩, ⟨79, true, (45469/250000)⟩, ⟨16, true, (24081/200000)⟩, ⟨689, true, (70069/500000)⟩, ⟨456, true, (81339/250000)⟩, ⟨569, true, (38977/200000)⟩, ⟨346, true, (165453/1000000)⟩, ⟨568, true, (61493/250000)⟩, ⟨258, true, (294217/1000000)⟩, ⟨59, true, (133323/1000000)⟩, ⟨459, true, (144601/500000)⟩, ⟨249, true, (114689/250000)⟩, ⟨257, true, (122201/1000000)⟩, ⟨246, true, (14677/100000)⟩, ⟨46, true, (6349/62500)⟩, ⟨135, false, (171099/250000)⟩, ⟨134, false, (342937/500000)⟩, ⟨145, true, (157063/500000)⟩, ⟨345, true, (78901/250000)⟩, ⟨157, true, (64063/500000)⟩, ⟨347, true, (32401/250000)⟩, ⟨358, true, (1/5)⟩, ⟨247, false, (440823/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (34541/250000)⟩, ⟨234, true, (19661/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15, 17, 18, 20, 21, 23, 24, 26, 30, 33, 34, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 60, [3, 46, 19, 50, 35], ⟨247, true, (174383/1000000)⟩⟩, ⟨.polynomial 11, [68, 51, 5, 53, 38], ⟨57, true, (145447/1000000)⟩⟩, ⟨.polynomial 17, [8, 47, 66, 55, 41], ⟨139, true, (5543/50000)⟩⟩, ⟨.polynomial 18, [23, 49, 4, 53, 33], ⟨579, true, (51907/500000)⟩⟩, ⟨.polynomial 48, [11, 50, 5, 51, 34], ⟨789, true, (116577/1000000)⟩⟩, ⟨.polynomial 64, [63, 10, 20, 75, 21, 71, 46], ⟨268, true, (95681/1000000)⟩⟩, ⟨.polynomial 49, [32, 16, 31, 72, 59, 28, 30], ⟨56, true, (20507/125000)⟩⟩, ⟨.polynomial 50, [33, 70, 56, 73, 61, 0, 43], ⟨46, true, (25397/250000)⟩⟩]
def state34 : List Endpoint := [⟨46, true, (25397/250000)⟩, ⟨56, true, (20507/125000)⟩, ⟨268, true, (95681/1000000)⟩, ⟨789, true, (116577/1000000)⟩, ⟨579, true, (51907/500000)⟩, ⟨139, true, (5543/50000)⟩, ⟨57, true, (145447/1000000)⟩, ⟨247, true, (174383/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 51, [12, 5, 26, 14, 25, 63, 31], ⟨49, true, (69331/250000)⟩⟩, ⟨.polynomial 52, [21, 6, 22, 64, 27, 60, 32], ⟨469, true, (55061/250000)⟩⟩, ⟨.polynomial 54, [76, 2, 24], ⟨34, true, (360041/1000000)⟩⟩, ⟨.polynomial 26, [11, 9, 61], ⟨45, true, (185713/500000)⟩⟩, ⟨.polynomial 27, [11, 32, 62], ⟨245, true, (24349/62500)⟩⟩, ⟨.polynomial 55, [34, 69, 3], ⟨249, true, (230007/500000)⟩⟩, ⟨.polynomial 65, [8, 70, 25], ⟨289, true, (328819/1000000)⟩⟩, ⟨.polynomial 32, [65, 61, 11], ⟨459, true, (144907/500000)⟩⟩]
def state35 : List Endpoint := [⟨459, true, (144907/500000)⟩, ⟨289, true, (328819/1000000)⟩, ⟨249, true, (230007/500000)⟩, ⟨245, true, (24349/62500)⟩, ⟨45, true, (185713/500000)⟩, ⟨34, true, (360041/1000000)⟩, ⟨469, true, (55061/250000)⟩, ⟨49, true, (69331/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 33, [18, 59], ⟨59, true, (1071/8000)⟩⟩, ⟨.polynomial 58, [1, 48], ⟨589, true, (27409/125000)⟩⟩, ⟨.polynomial 35, [5, 49], ⟨258, true, (147379/500000)⟩⟩, ⟨.polynomial 62, [31, 50], ⟨568, true, (246163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 41, 12, 88, 25, 80, 74], ⟨368, true, (147657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [64, 79, 14, 89, 10, 54, 47], ⟨346, true, (10341/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [64, 16, 85, 90, 5, 24, 4], ⟨569, true, (195609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [65, 17, 86, 91, 32, 24, 18], ⟨679, true, (176097/1000000)⟩⟩]
def state36 : List Endpoint := [⟨679, true, (176097/1000000)⟩, ⟨569, true, (195609/1000000)⟩, ⟨346, true, (10341/62500)⟩, ⟨368, true, (147657/1000000)⟩, ⟨568, true, (246163/1000000)⟩, ⟨258, true, (147379/500000)⟩, ⟨589, true, (27409/125000)⟩, ⟨59, true, (1071/8000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [62, 75, 81, 85, 11, 50, 49], ⟨456, true, (325461/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [62, 75, 77, 53, 92, 13], ⟨57, true, (145499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [63, 76, 78, 54, 91, 17, 9], ⟨79, true, (36503/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [62, 23, 73, 77, 15, 18], ⟨47, true, (1067/8000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [63, 24, 74, 78, 15, 14], ⟨247, true, (174667/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [64, 25, 75, 79, 88, 10, 14], ⟨278, true, (2287/12500)⟩⟩, ⟨.polynomial 41, [96, 93, 9], ⟨38, true, (333657/1000000)⟩⟩, ⟨.polynomial 42, [3, 5, 81], ⟨45, true, (185937/500000)⟩⟩]
def state37 : List Endpoint := [⟨45, true, (185937/500000)⟩, ⟨38, true, (333657/1000000)⟩, ⟨278, true, (2287/12500)⟩, ⟨247, true, (174667/1000000)⟩, ⟨47, true, (1067/8000)⟩, ⟨79, true, (36503/200000)⟩, ⟨57, true, (145499/1000000)⟩, ⟨456, true, (325461/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨45, true, (185937/500000)⟩, ⟨38, true, (333657/1000000)⟩, ⟨278, true, (2287/12500)⟩, ⟨247, true, (174667/1000000)⟩, ⟨79, true, (36503/200000)⟩, ⟨456, true, (325461/1000000)⟩, ⟨679, true, (176097/1000000)⟩, ⟨569, true, (195609/1000000)⟩, ⟨346, true, (10341/62500)⟩, ⟨568, true, (246163/1000000)⟩, ⟨258, true, (147379/500000)⟩, ⟨589, true, (27409/125000)⟩, ⟨59, true, (1071/8000)⟩, ⟨459, true, (144907/500000)⟩, ⟨249, true, (230007/500000)⟩, ⟨49, true, (69331/250000)⟩, ⟨46, true, (25397/250000)⟩, ⟨139, true, (5543/50000)⟩, ⟨13, true, (61281/200000)⟩, ⟨267, true, (102063/1000000)⟩, ⟨16, true, (24081/200000)⟩, ⟨257, true, (122201/1000000)⟩, ⟨246, true, (14677/100000)⟩, ⟨135, false, (171099/250000)⟩, ⟨134, false, (342937/500000)⟩, ⟨145, true, (157063/500000)⟩, ⟨345, true, (78901/250000)⟩, ⟨157, true, (64063/500000)⟩, ⟨347, true, (32401/250000)⟩, ⟨358, true, (1/5)⟩, ⟨247, false, (440823/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (34541/250000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 23, 24, 29, 38, 40, 42, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 59, [3, 21, 48], ⟨245, true, (97467/250000)⟩⟩, ⟨.polynomial 43, [57, 55, 8], ⟨259, true, (381609/1000000)⟩⟩, ⟨.polynomial 44, [21, 56, 8], ⟨279, true, (9279/25000)⟩⟩, ⟨.polynomial 66, [21, 32, 4, 54, 42], ⟨138, true, (123687/500000)⟩⟩, ⟨.polynomial 63, [4, 48, 19, 52, 38], ⟨47, true, (133467/1000000)⟩⟩, ⟨.polynomial 60, [4, 49, 19, 53, 39], ⟨247, true, (6989/40000)⟩⟩, ⟨.polynomial 11, [71, 54, 6, 56, 42], ⟨57, true, (72787/500000)⟩⟩, ⟨.polynomial 18, [28, 51, 4, 55, 37], ⟨579, true, (104083/1000000)⟩⟩]
def state38 : List Endpoint := [⟨579, true, (104083/1000000)⟩, ⟨57, true, (72787/500000)⟩, ⟨247, true, (6989/40000)⟩, ⟨47, true, (133467/1000000)⟩, ⟨138, true, (123687/500000)⟩, ⟨279, true, (9279/25000)⟩, ⟨259, true, (381609/1000000)⟩, ⟨245, true, (97467/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 48, [10, 52, 5, 53, 38], ⟨789, true, (58451/500000)⟩⟩, ⟨.polynomial 64, [65, 10, 18, 77, 19, 73, 48], ⟨268, true, (95767/1000000)⟩⟩, ⟨.polynomial 49, [36, 30, 35, 74, 61, 26, 34], ⟨56, true, (164059/1000000)⟩⟩, ⟨.polynomial 50, [37, 72, 58, 75, 63, 0, 46], ⟨46, true, (101589/1000000)⟩⟩, ⟨.polynomial 51, [12, 29, 25, 30, 24, 65, 35], ⟨49, true, (278083/1000000)⟩⟩, ⟨.polynomial 52, [18, 30, 20, 66, 26, 62, 36], ⟨469, true, (11041/50000)⟩⟩, ⟨.polynomial 67, [23, 31, 25, 63, 21, 10, 37], ⟨689, true, (35093/250000)⟩⟩, ⟨.polynomial 68, [81, 4, 71], ⟨25, true, (350059/1000000)⟩⟩]
def state39 : List Endpoint := [⟨25, true, (350059/1000000)⟩, ⟨689, true, (35093/250000)⟩, ⟨469, true, (11041/50000)⟩, ⟨49, true, (278083/1000000)⟩, ⟨46, true, (101589/1000000)⟩, ⟨56, true, (164059/1000000)⟩, ⟨268, true, (95767/1000000)⟩, ⟨789, true, (58451/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 54, [80, 4, 24], ⟨34, true, (72009/200000)⟩⟩, ⟨.polynomial 26, [12, 10, 65], ⟨45, true, (372041/1000000)⟩⟩, ⟨.polynomial 27, [12, 39, 66], ⟨245, true, (194963/500000)⟩⟩, ⟨.polynomial 55, [41, 73, 5], ⟨249, true, (46059/100000)⟩⟩, ⟨.polynomial 65, [10, 74, 5], ⟨289, true, (329139/1000000)⟩⟩, ⟨.polynomial 32, [69, 65, 13], ⟨459, true, (290083/1000000)⟩⟩, ⟨.polynomial 33, [20, 63], ⟨59, true, (134129/1000000)⟩⟩, ⟨.polynomial 58, [1, 54], ⟨589, true, (54869/250000)⟩⟩]
def state40 : List Endpoint := [⟨589, true, (54869/250000)⟩, ⟨59, true, (134129/1000000)⟩, ⟨459, true, (290083/1000000)⟩, ⟨289, true, (329139/1000000)⟩, ⟨249, true, (46059/100000)⟩, ⟨245, true, (194963/500000)⟩, ⟨45, true, (372041/1000000)⟩, ⟨34, true, (72009/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 35, [5, 55], ⟨258, true, (295017/1000000)⟩⟩, ⟨.polynomial 62, [30, 56], ⟨568, true, (246243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [68, 48, 14, 92, 27, 84, 78], ⟨368, true, (147667/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [67, 17, 88, 93, 4, 25, 3], ⟨569, true, (195941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [68, 18, 89, 94, 32, 25, 19], ⟨679, true, (176671/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [66, 78, 84, 88, 10, 55, 54], ⟨456, true, (40689/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [66, 78, 80, 58, 95, 12], ⟨57, true, (145603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [67, 79, 81, 59, 94, 18, 8], ⟨79, true, (45703/250000)⟩⟩]
def state41 : List Endpoint := [⟨79, true, (45703/250000)⟩, ⟨57, true, (145603/1000000)⟩, ⟨456, true, (40689/125000)⟩, ⟨679, true, (176671/1000000)⟩, ⟨569, true, (195941/1000000)⟩, ⟨368, true, (147667/1000000)⟩, ⟨568, true, (246243/1000000)⟩, ⟨258, true, (295017/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [66, 24, 76, 80, 14, 19], ⟨47, true, (133657/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [67, 25, 77, 81, 14, 13], ⟨247, true, (34971/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [68, 26, 78, 82, 91, 9, 13], ⟨278, true, (183079/1000000)⟩⟩, ⟨.polynomial 41, [99, 96, 8], ⟨38, true, (333667/1000000)⟩⟩, ⟨.polynomial 42, [3, 5, 84], ⟨45, true, (18613/50000)⟩⟩, ⟨.polynomial 59, [3, 58, 85], ⟨245, true, (48757/125000)⟩⟩, ⟨.polynomial 43, [94, 92, 10], ⟨259, true, (381941/1000000)⟩⟩, ⟨.polynomial 44, [58, 93, 10], ⟨279, true, (185867/500000)⟩⟩]
def state42 : List Endpoint := [⟨279, true, (185867/500000)⟩, ⟨259, true, (381941/1000000)⟩, ⟨245, true, (48757/125000)⟩, ⟨45, true, (18613/50000)⟩, ⟨38, true, (333667/1000000)⟩, ⟨278, true, (183079/1000000)⟩, ⟨247, true, (34971/200000)⟩, ⟨47, true, (133657/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨279, true, (185867/500000)⟩, ⟨259, true, (381941/1000000)⟩, ⟨245, true, (48757/125000)⟩, ⟨45, true, (18613/50000)⟩, ⟨38, true, (333667/1000000)⟩, ⟨278, true, (183079/1000000)⟩, ⟨79, true, (45703/250000)⟩, ⟨456, true, (40689/125000)⟩, ⟨569, true, (195941/1000000)⟩, ⟨568, true, (246243/1000000)⟩, ⟨258, true, (295017/1000000)⟩, ⟨589, true, (54869/250000)⟩, ⟨59, true, (134129/1000000)⟩, ⟨459, true, (290083/1000000)⟩, ⟨249, true, (46059/100000)⟩, ⟨34, true, (72009/200000)⟩, ⟨25, true, (350059/1000000)⟩, ⟨49, true, (278083/1000000)⟩, ⟨46, true, (101589/1000000)⟩, ⟨139, true, (5543/50000)⟩, ⟨13, true, (61281/200000)⟩, ⟨267, true, (102063/1000000)⟩, ⟨16, true, (24081/200000)⟩, ⟨257, true, (122201/1000000)⟩, ⟨246, true, (14677/100000)⟩, ⟨135, false, (171099/250000)⟩, ⟨134, false, (342937/500000)⟩, ⟨145, true, (157063/500000)⟩, ⟨345, true, (78901/250000)⟩, ⟨157, true, (64063/500000)⟩, ⟨347, true, (32401/250000)⟩, ⟨358, true, (1/5)⟩, ⟨247, false, (440823/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (34541/250000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 8, 10, 12, 14, 15, 16, 17, 18, 20, 23, 24, 27, 28, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 66, [20, 31, 4, 51, 40], ⟨138, true, (247379/1000000)⟩⟩, ⟨.polynomial 63, [4, 46, 18, 49, 37], ⟨47, true, (66851/500000)⟩⟩, ⟨.polynomial 60, [4, 47, 16, 50, 38], ⟨247, true, (87441/500000)⟩⟩, ⟨.polynomial 11, [68, 51, 6, 53, 40], ⟨57, true, (145639/1000000)⟩⟩, ⟨.polynomial 18, [27, 49, 4, 52, 36], ⟨579, true, (26051/250000)⟩⟩, ⟨.polynomial 48, [10, 50, 5, 51, 37], ⟨789, true, (14631/125000)⟩⟩, ⟨.polynomial 64, [62, 10, 15, 74, 16, 70, 46], ⟨268, true, (19161/200000)⟩⟩, ⟨.polynomial 51, [10, 26, 20, 27, 19, 60, 32], ⟨49, true, (278433/1000000)⟩⟩]
def state43 : List Endpoint := [⟨49, true, (278433/1000000)⟩, ⟨268, true, (19161/200000)⟩, ⟨789, true, (14631/125000)⟩, ⟨579, true, (26051/250000)⟩, ⟨57, true, (145639/1000000)⟩, ⟨247, true, (87441/500000)⟩, ⟨47, true, (66851/500000)⟩, ⟨138, true, (247379/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 52, [15, 27, 16, 61, 21, 57, 33], ⟨469, true, (55271/250000)⟩⟩, ⟨.polynomial 67, [18, 28, 20, 58, 17, 8, 34], ⟨689, true, (70267/500000)⟩⟩, ⟨.polynomial 26, [8, 6, 58], ⟨45, true, (372341/1000000)⟩⟩, ⟨.polynomial 27, [8, 34, 59], ⟨245, true, (390083/1000000)⟩⟩, ⟨.polynomial 55, [36, 66, 3], ⟨249, true, (230427/500000)⟩⟩, ⟨.polynomial 65, [6, 67, 3], ⟨289, true, (329339/1000000)⟩⟩, ⟨.polynomial 32, [62, 59, 9], ⟨459, true, (72551/250000)⟩⟩, ⟨.polynomial 33, [16, 57], ⟨59, true, (67123/500000)⟩⟩]
def state44 : List Endpoint := [⟨59, true, (67123/500000)⟩, ⟨459, true, (72551/250000)⟩, ⟨289, true, (329339/1000000)⟩, ⟨249, true, (230427/500000)⟩, ⟨245, true, (390083/1000000)⟩, ⟨45, true, (372341/1000000)⟩, ⟨689, true, (70267/500000)⟩, ⟨469, true, (55271/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 58, [1, 49], ⟨589, true, (219567/1000000)⟩⟩, ⟨.polynomial 35, [5, 50], ⟨258, true, (9223/31250)⟩⟩, ⟨.polynomial 62, [25, 51], ⟨568, true, (246281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [62, 43, 37, 85, 23, 77, 71], ⟨368, true, (14767/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [61, 13, 81, 86, 4, 21, 3], ⟨569, true, (196093/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [62, 14, 82, 87, 27, 21, 15], ⟨679, true, (17693/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [60, 71, 77, 81, 10, 50, 49], ⟨456, true, (65107/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [60, 71, 73, 53, 88, 12], ⟨57, true, (145653/1000000)⟩⟩]
def state45 : List Endpoint := [⟨57, true, (145653/1000000)⟩, ⟨456, true, (65107/200000)⟩, ⟨679, true, (17693/100000)⟩, ⟨569, true, (196093/1000000)⟩, ⟨368, true, (14767/100000)⟩, ⟨568, true, (246281/1000000)⟩, ⟨258, true, (9223/31250)⟩, ⟨589, true, (219567/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨57, true, (145653/1000000)⟩, ⟨456, true, (65107/200000)⟩, ⟨679, true, (17693/100000)⟩, ⟨569, true, (196093/1000000)⟩, ⟨368, true, (14767/100000)⟩, ⟨568, true, (246281/1000000)⟩, ⟨258, true, (9223/31250)⟩, ⟨59, true, (67123/500000)⟩, ⟨459, true, (72551/250000)⟩, ⟨289, true, (329339/1000000)⟩, ⟨249, true, (230427/500000)⟩, ⟨245, true, (390083/1000000)⟩, ⟨45, true, (372341/1000000)⟩, ⟨49, true, (278433/1000000)⟩, ⟨579, true, (26051/250000)⟩, ⟨34, true, (72009/200000)⟩, ⟨25, true, (350059/1000000)⟩, ⟨139, true, (5543/50000)⟩, ⟨13, true, (61281/200000)⟩, ⟨267, true, (102063/1000000)⟩, ⟨16, true, (24081/200000)⟩, ⟨257, true, (122201/1000000)⟩, ⟨135, false, (171099/250000)⟩, ⟨134, false, (342937/500000)⟩, ⟨157, true, (64063/500000)⟩, ⟨347, true, (32401/250000)⟩, ⟨247, false, (440823/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (34541/250000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 19, 39, 40, 43, 44, 45, 46, 47, 49, 50, 53, 54, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [31, 40, 42, 25, 53, 13, 7], ⟨79, true, (45737/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [31, 15, 38, 41, 13, 14], ⟨47, true, (133791/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [32, 16, 39, 42, 13, 12], ⟨247, true, (87471/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [33, 17, 40, 43, 51, 9, 12], ⟨278, true, (36629/200000)⟩⟩, ⟨.polynomial 41, [58, 55, 8], ⟨38, true, (33367/100000)⟩⟩, ⟨.polynomial 42, [3, 5, 45], ⟨45, true, (93111/250000)⟩⟩, ⟨.polynomial 59, [3, 27, 46], ⟨245, true, (390143/1000000)⟩⟩, ⟨.polynomial 43, [54, 52, 10], ⟨259, true, (382093/1000000)⟩⟩]
def state46 : List Endpoint := [⟨259, true, (382093/1000000)⟩, ⟨245, true, (390143/1000000)⟩, ⟨45, true, (93111/250000)⟩, ⟨38, true, (33367/100000)⟩, ⟨278, true, (36629/200000)⟩, ⟨247, true, (87471/500000)⟩, ⟨47, true, (133791/1000000)⟩, ⟨79, true, (45737/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 44, [27, 53, 10], ⟨279, true, (371993/1000000)⟩⟩, ⟨.polynomial 63, [3, 46, 22, 49, 39], ⟨47, true, (33453/250000)⟩⟩, ⟨.polynomial 60, [3, 47, 20, 50, 40], ⟨247, true, (87477/500000)⟩⟩, ⟨.polynomial 11, [66, 51, 5, 53, 42], ⟨57, true, (14567/100000)⟩⟩, ⟨.polynomial 18, [33, 49, 3, 52, 38], ⟨579, true, (104259/1000000)⟩⟩, ⟨.polynomial 48, [9, 50, 4, 51, 39], ⟨789, true, (29279/250000)⟩⟩, ⟨.polynomial 64, [61, 9, 19, 72, 20, 68, 47], ⟨268, true, (47911/500000)⟩⟩, ⟨.polynomial 51, [9, 32, 23, 33, 22, 59, 37], ⟨49, true, (139297/500000)⟩⟩]
def state47 : List Endpoint := [⟨49, true, (139297/500000)⟩, ⟨268, true, (47911/500000)⟩, ⟨789, true, (29279/250000)⟩, ⟨579, true, (104259/1000000)⟩, ⟨57, true, (14567/100000)⟩, ⟨247, true, (87477/500000)⟩, ⟨47, true, (33453/250000)⟩, ⟨279, true, (371993/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 26, [6, 4, 56], ⟨45, true, (186241/500000)⟩⟩, ⟨.polynomial 27, [6, 38, 57], ⟨245, true, (78031/200000)⟩⟩, ⟨.polynomial 32, [58, 55, 5], ⟨459, true, (290259/1000000)⟩⟩, ⟨.polynomial 33, [11, 54], ⟨59, true, (134299/1000000)⟩⟩, ⟨.polynomial 58, [1, 47], ⟨589, true, (219609/1000000)⟩⟩, ⟨.polynomial 35, [3, 48], ⟨258, true, (29519/100000)⟩⟩, ⟨.polynomial 62, [23, 49], ⟨568, true, (246299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [57, 8, 74, 79, 3, 15, 2], ⟨569, true, (196163/1000000)⟩⟩]
def state48 : List Endpoint := [⟨569, true, (196163/1000000)⟩, ⟨568, true, (246299/1000000)⟩, ⟨258, true, (29519/100000)⟩, ⟨589, true, (219609/1000000)⟩, ⟨59, true, (134299/1000000)⟩, ⟨459, true, (290259/1000000)⟩, ⟨245, true, (78031/200000)⟩, ⟨45, true, (186241/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨569, true, (196163/1000000)⟩, ⟨568, true, (246299/1000000)⟩, ⟨258, true, (29519/100000)⟩, ⟨45, true, (186241/500000)⟩, ⟨49, true, (139297/500000)⟩, ⟨268, true, (47911/500000)⟩, ⟨789, true, (29279/250000)⟩, ⟨579, true, (104259/1000000)⟩, ⟨279, true, (371993/1000000)⟩, ⟨38, true, (33367/100000)⟩, ⟨79, true, (45737/250000)⟩, ⟨34, true, (72009/200000)⟩, ⟨25, true, (350059/1000000)⟩, ⟨267, true, (102063/1000000)⟩, ⟨16, true, (24081/200000)⟩, ⟨257, true, (122201/1000000)⟩, ⟨135, false, (171099/250000)⟩, ⟨134, false, (342937/500000)⟩, ⟨157, true, (64063/500000)⟩, ⟨347, true, (32401/250000)⟩, ⟨247, false, (440823/1000000)⟩, ⟨148, true, (34541/250000)⟩, ⟨347, false, (73149/200000)⟩, ⟨459, false, (22618040829/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 7, 8, 9, 10, 11, 15, 19, 23, 39, 40, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [27, 5, 41, 45, 10, 8, 6], ⟨679, true, (177049/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [25, 33, 35, 20, 45, 4], ⟨57, true, (145677/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [25, 9, 31, 34, 5, 6], ⟨47, true, (133853/1000000)⟩⟩, ⟨.polynomial 42, [0, 1, 35], ⟨45, true, (37253/100000)⟩⟩, ⟨.polynomial 43, [42, 40, 4], ⟨259, true, (382163/1000000)⟩⟩, ⟨.polynomial 44, [18, 41, 4], ⟨279, true, (23257/62500)⟩⟩, ⟨.polynomial 69, [17, 36, 3, 41, 28], ⟨48, true, (62793/500000)⟩⟩, ⟨.polynomial 11, [51, 39, 3, 41, 31], ⟨57, true, (29137/200000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (29137/200000)⟩, ⟨48, true, (62793/500000)⟩, ⟨279, true, (23257/62500)⟩, ⟨259, true, (382163/1000000)⟩, ⟨45, true, (37253/100000)⟩, ⟨47, true, (133853/1000000)⟩, ⟨57, true, (145677/1000000)⟩, ⟨679, true, (177049/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 18, [23, 37, 2, 40, 28], ⟨579, true, (26071/250000)⟩⟩, ⟨.polynomial 64, [47, 18, 10, 56, 11, 52, 35], ⟨268, true, (9583/100000)⟩⟩, ⟨.polynomial 70, [55, 51, 0], ⟨28, true, (28183/100000)⟩⟩, ⟨.polynomial 32, [43, 40, 2], ⟨459, true, (72571/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [37, 45, 26, 55, 5, 47, 33], ⟨468, true, (20891/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [38, 46, 27, 56, 5, 47, 31], ⟨567, true, (105937/1000000)⟩⟩]
def state50 : List Endpoint := [⟨567, true, (105937/1000000)⟩, ⟨468, true, (20891/200000)⟩, ⟨459, true, (72571/250000)⟩, ⟨28, true, (28183/100000)⟩, ⟨268, true, (9583/100000)⟩, ⟨579, true, (26071/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-33367/100000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-382163/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((342937/500000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((171099/250000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((177429/250000),[]), (1,[3, 12])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-20891/200000),[])]
def factor10 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-105937/1000000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[7]), (-1,[0])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor28 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-28183/100000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor35 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-26071/250000),[])]
def factor36 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-102063/1000000),[])]
def factor37 : Polynomial := [(1,[2]),(-1,[4])]
def factor38 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-350059/1000000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation39
def factor39 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (33367/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((33367/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (382163/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((382163/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (342937/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((342937/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (171099/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((171099/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (72571/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((72571/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (20891/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((20891/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (105937/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((105937/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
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
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (28183/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((28183/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (26071/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((26071/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (102063/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((102063/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨25, true, (350059/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((350059/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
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

def terminalBox : Box := [((112713/500000),(227573/1000000)), ((176137/1000000),(88907/500000)), ((81081/125000),(12983/20000)), ((71437/125000),(602291/1000000)), ((75379/125000),(12983/20000)), ((752839/1000000),(376711/500000)), ((32539/125000),(79781/200000)), ((112713/500000),(52927/200000)), ((680527/1000000),(357481/500000)), ((29963/40000),(164561/200000)), ((93481/100000),1), ((337221/1000000),(23001/62500)), ((176137/1000000),(211543/1000000)), ((416693/500000),(463157/500000))]

def box0 : Box := [((64211/500000),(41603/100000)), ((25027/200000),(529207/1000000)), ((26679/50000),(420869/500000)), ((461067/1000000),(212327/250000)), ((498877/1000000),(212327/250000)), ((8556/15625),(435799/500000)), ((2688/15625),(142783/250000)), ((141667/1000000),(41603/100000)), ((383367/1000000),(220/251)), ((540111/1000000),(220/251)), ((786787/1000000),1), ((65419/250000),(31657/55000)), ((25027/200000),(93429/200000)), ((180589/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(64211/500000)⟩, ⟨1,11,true,(65419/250000)⟩, ⟨2,1,false,(529207/1000000)⟩, ⟨3,4,true,(498877/1000000)⟩, ⟨3,12,false,(93429/200000)⟩, ⟨4,2,false,(420869/500000)⟩, ⟨4,3,true,(461067/1000000)⟩, ⟨4,10,true,(786787/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((64211/500000),(41603/100000)), ((25027/200000),(529207/1000000)), ((26679/50000),(420869/500000)), ((461067/1000000),(65307/100000)), ((498877/1000000),(809001/1000000)), ((8556/15625),(864009/1000000)), ((2688/15625),(142783/250000)), ((141667/1000000),(41603/100000)), ((422887/1000000),(220/251)), ((540111/1000000),(220/251)), ((786787/1000000),1), ((65419/250000),(8233/15625)), ((25027/200000),(92193/250000)), ((732519/1000000),1)]
def cutGroup1 : List Cut := [⟨5,3,false,(403379/500000)⟩, ⟨6,4,false,(809001/1000000)⟩, ⟨7,3,false,(65307/100000)⟩, ⟨7,12,false,(92193/250000)⟩, ⟨8,5,false,(864009/1000000)⟩, ⟨8,13,true,(732519/1000000)⟩, ⟨9,11,false,(8233/15625)⟩, ⟨10,8,true,(422887/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((64211/500000),(41603/100000)), ((25027/200000),(529207/1000000)), ((26679/50000),(420869/500000)), ((461067/1000000),(65307/100000)), ((498877/1000000),(809001/1000000)), ((8556/15625),(864009/1000000)), ((43627/200000),(136077/250000)), ((29003/200000),(386359/1000000)), ((596163/1000000),(220/251)), ((60569/100000),(220/251)), ((786787/1000000),1), ((65419/250000),(8233/15625)), ((25027/200000),(92193/250000)), ((732519/1000000),1)]
def cutGroup2 : List Cut := [⟨11,9,true,(35297/62500)⟩, ⟨12,7,true,(29003/200000)⟩, ⟨13,7,false,(386359/1000000)⟩, ⟨14,6,false,(136077/250000)⟩, ⟨15,6,true,(11051/62500)⟩, ⟨16,6,true,(43627/200000)⟩, ⟨17,8,true,(596163/1000000)⟩, ⟨18,9,true,(60569/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((64889/500000),(386359/1000000)), ((64201/500000),(529207/1000000)), ((26679/50000),(190597/250000)), ((461067/1000000),(65307/100000)), ((498877/1000000),(190597/250000)), ((8556/15625),(427031/500000)), ((43627/200000),(136077/250000)), ((29003/200000),(386359/1000000)), ((596163/1000000),(220/251)), ((60569/100000),(220/251)), ((786787/1000000),1), ((65419/250000),(453679/1000000)), ((64201/500000),(92193/250000)), ((732519/1000000),1)]
def cutGroup3 : List Cut := [⟨19,0,true,(64889/500000)⟩, ⟨20,2,false,(190597/250000)⟩, ⟨20,11,false,(453679/1000000)⟩, ⟨21,4,false,(190597/250000)⟩, ⟨22,5,false,(427031/500000)⟩, ⟨23,12,true,(64201/500000)⟩, ⟨24,1,true,(64201/500000)⟩, ⟨25,0,false,(386359/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((75993/500000),(386359/1000000)), ((8279/62500),(430383/1000000)), ((272617/500000),(190597/250000)), ((461067/1000000),(65307/100000)), ((498877/1000000),(190597/250000)), ((152699/250000),(427031/500000)), ((43627/200000),(136077/250000)), ((29003/200000),(386359/1000000)), ((596163/1000000),(220/251)), ((60569/100000),(220/251)), ((786787/1000000),1), ((289723/1000000),(453679/1000000)), ((8279/62500),(92193/250000)), ((732519/1000000),1)]
def cutGroup4 : List Cut := [⟨26,1,false,(430383/1000000)⟩, ⟨27,2,true,(272617/500000)⟩, ⟨27,5,true,(152699/250000)⟩, ⟨0,0,true,(14669/100000)⟩, ⟨28,0,true,(75993/500000)⟩, ⟨29,1,true,(8279/62500)⟩, ⟨1,11,true,(289723/1000000)⟩, ⟨30,12,true,(8279/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((75993/500000),(386359/1000000)), ((8279/62500),(430383/1000000)), ((272617/500000),(744047/1000000)), ((494223/1000000),(80009/125000)), ((514627/1000000),(190597/250000)), ((152699/250000),(213091/250000)), ((43627/200000),(136077/250000)), ((29003/200000),(386359/1000000)), ((596163/1000000),(220/251)), ((60569/100000),(220/251)), ((889387/1000000),1), ((289723/1000000),(44857/100000)), ((8279/62500),(314113/1000000)), ((732519/1000000),1)]
def cutGroup5 : List Cut := [⟨3,4,true,(514627/1000000)⟩, ⟨4,2,false,(744047/1000000)⟩, ⟨4,3,true,(494223/1000000)⟩, ⟨4,10,true,(889387/1000000)⟩, ⟨4,11,false,(44857/100000)⟩, ⟨7,3,false,(80009/125000)⟩, ⟨7,12,false,(314113/1000000)⟩, ⟨8,5,false,(213091/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((75993/500000),(386359/1000000)), ((8279/62500),(430383/1000000)), ((272617/500000),(744047/1000000)), ((494223/1000000),(80009/125000)), ((514627/1000000),(190597/250000)), ((152699/250000),(213091/250000)), ((43627/200000),(244991/500000)), ((2376/15625),(386359/1000000)), ((596163/1000000),(787981/1000000)), ((305969/500000),(869889/1000000)), ((889387/1000000),1), ((289723/1000000),(44857/100000)), ((8279/62500),(314113/1000000)), ((200101/250000),1)]
def cutGroup6 : List Cut := [⟨8,13,true,(200101/250000)⟩, ⟨31,7,true,(2376/15625)⟩, ⟨32,6,false,(502199/1000000)⟩, ⟨33,8,false,(161839/200000)⟩, ⟨34,8,false,(787981/1000000)⟩, ⟨35,9,false,(869889/1000000)⟩, ⟨36,6,false,(244991/500000)⟩, ⟨11,9,true,(305969/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((2376/15625),(386359/1000000)), ((8279/62500),(430383/1000000)), ((272617/500000),(744047/1000000)), ((494223/1000000),(80009/125000)), ((514627/1000000),(744047/1000000)), ((152699/250000),(213091/250000)), ((28183/125000),(444901/1000000)), ((176889/1000000),(161921/500000)), ((611609/1000000),(787981/1000000)), ((676251/1000000),(869889/1000000)), ((889387/1000000),1), ((289723/1000000),(44857/100000)), ((8279/62500),(314113/1000000)), ((200101/250000),1)]
def cutGroup7 : List Cut := [⟨12,7,true,(176889/1000000)⟩, ⟨13,7,false,(161921/500000)⟩, ⟨14,6,false,(444901/1000000)⟩, ⟨16,6,true,(28183/125000)⟩, ⟨17,8,true,(611609/1000000)⟩, ⟨18,9,true,(676251/1000000)⟩, ⟨37,4,false,(744047/1000000)⟩, ⟨19,0,true,(2376/15625)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((2376/15625),(161921/500000)), ((134107/1000000),(6544/15625)), ((272617/500000),(734551/1000000)), ((494223/1000000),(80009/125000)), ((514627/1000000),(734551/1000000)), ((152699/250000),(422769/500000)), ((28183/125000),(444901/1000000)), ((176889/1000000),(161921/500000)), ((611609/1000000),(787981/1000000)), ((676251/1000000),(869889/1000000)), ((889387/1000000),1), ((289723/1000000),(108893/250000)), ((134107/1000000),(314113/1000000)), ((200101/250000),1)]
def cutGroup8 : List Cut := [⟨20,2,false,(734551/1000000)⟩, ⟨20,11,false,(108893/250000)⟩, ⟨21,4,false,(734551/1000000)⟩, ⟨22,5,false,(422769/500000)⟩, ⟨23,12,true,(134107/1000000)⟩, ⟨24,1,true,(134107/1000000)⟩, ⟨25,0,false,(161921/500000)⟩, ⟨26,1,false,(6544/15625)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((171039/1000000),(161921/500000)), ((41477/250000),(50573/125000)), ((555141/1000000),(734551/1000000)), ((494223/1000000),(80009/125000)), ((514627/1000000),(734551/1000000)), ((31951/50000),(422769/500000)), ((28183/125000),(444901/1000000)), ((176889/1000000),(161921/500000)), ((611609/1000000),(787981/1000000)), ((676251/1000000),(869889/1000000)), ((889387/1000000),1), ((337221/1000000),(108893/250000)), ((3447/25000),(314113/1000000)), ((200101/250000),1)]
def cutGroup9 : List Cut := [⟨27,2,true,(555141/1000000)⟩, ⟨27,5,true,(31951/50000)⟩, ⟨0,0,true,(30977/200000)⟩, ⟨28,0,true,(171039/1000000)⟩, ⟨38,1,true,(41477/250000)⟩, ⟨1,11,true,(337221/1000000)⟩, ⟨30,12,true,(3447/25000)⟩, ⟨2,1,false,(50573/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((171039/1000000),(161921/500000)), ((41477/250000),(50573/125000)), ((555141/1000000),(692919/1000000)), ((136569/250000),(602291/1000000)), ((75379/125000),(734551/1000000)), ((31951/50000),(422769/500000)), ((28183/125000),(444901/1000000)), ((176889/1000000),(161921/500000)), ((611609/1000000),(787981/1000000)), ((676251/1000000),(869889/1000000)), ((93481/100000),1), ((337221/1000000),(431017/1000000)), ((3447/25000),(211543/1000000)), ((200101/250000),1)]
def cutGroup10 : List Cut := [⟨3,4,true,(520043/1000000)⟩, ⟨4,2,false,(692919/1000000)⟩, ⟨4,3,true,(136569/250000)⟩, ⟨4,10,true,(93481/100000)⟩, ⟨4,11,false,(431017/1000000)⟩, ⟨7,3,false,(602291/1000000)⟩, ⟨7,4,true,(75379/125000)⟩, ⟨7,12,false,(211543/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((171039/1000000),(161921/500000)), ((41477/250000),(50573/125000)), ((555141/1000000),(692919/1000000)), ((136569/250000),(602291/1000000)), ((75379/125000),(734551/1000000)), ((31951/50000),(376711/500000)), ((28183/125000),(406799/1000000)), ((176889/1000000),(161921/500000)), ((611609/1000000),(357481/500000)), ((676251/1000000),(164561/200000)), ((93481/100000),1), ((337221/1000000),(407757/1000000)), ((3447/25000),(211543/1000000)), ((416693/500000),(463157/500000))]
def cutGroup11 : List Cut := [⟨7,13,false,(463157/500000)⟩, ⟨8,5,false,(376711/500000)⟩, ⟨8,13,true,(416693/500000)⟩, ⟨32,6,false,(406799/1000000)⟩, ⟨33,8,false,(357481/500000)⟩, ⟨33,11,false,(407757/1000000)⟩, ⟨34,9,false,(53737/62500)⟩, ⟨35,9,false,(164561/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((112713/500000),(161921/500000)), ((168727/1000000),(1451/4000)), ((555141/1000000),(692919/1000000)), ((136569/250000),(602291/1000000)), ((75379/125000),(734551/1000000)), ((31951/50000),(376711/500000)), ((232899/1000000),(79781/200000)), ((205851/1000000),(52927/200000)), ((611609/1000000),(357481/500000)), ((676251/1000000),(164561/200000)), ((93481/100000),1), ((337221/1000000),(407757/1000000)), ((3447/25000),(211543/1000000)), ((416693/500000),(463157/500000))]
def cutGroup12 : List Cut := [⟨36,6,false,(402701/1000000)⟩, ⟨12,7,true,(205851/1000000)⟩, ⟨13,0,true,(112713/500000)⟩, ⟨13,7,false,(52927/200000)⟩, ⟨14,1,true,(168727/1000000)⟩, ⟨14,6,false,(79781/200000)⟩, ⟨15,6,true,(232899/1000000)⟩, ⟨16,1,false,(1451/4000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((112713/500000),(161921/500000)), ((168727/1000000),(1451/4000)), ((75379/125000),(12983/20000)), ((71437/125000),(602291/1000000)), ((75379/125000),(10218/15625)), ((31951/50000),(376711/500000)), ((32539/125000),(79781/200000)), ((205851/1000000),(52927/200000)), ((680527/1000000),(357481/500000)), ((29963/40000),(164561/200000)), ((93481/100000),1), ((337221/1000000),(23001/62500)), ((3447/25000),(211543/1000000)), ((416693/500000),(463157/500000))]
def cutGroup13 : List Cut := [⟨16,6,true,(32539/125000)⟩, ⟨17,4,false,(10218/15625)⟩, ⟨17,8,true,(680527/1000000)⟩, ⟨18,9,true,(29963/40000)⟩, ⟨37,2,true,(75379/125000)⟩, ⟨20,2,false,(12983/20000)⟩, ⟨20,3,true,(71437/125000)⟩, ⟨20,11,false,(23001/62500)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((112713/500000),(227573/1000000)), ((176137/1000000),(1451/4000)), ((75379/125000),(12983/20000)), ((71437/125000),(602291/1000000)), ((75379/125000),(12983/20000)), ((166263/250000),(376711/500000)), ((32539/125000),(79781/200000)), ((112713/500000),(52927/200000)), ((680527/1000000),(357481/500000)), ((29963/40000),(164561/200000)), ((93481/100000),1), ((337221/1000000),(23001/62500)), ((176137/1000000),(211543/1000000)), ((416693/500000),(463157/500000))]
def cutGroup14 : List Cut := [⟨21,4,false,(12983/20000)⟩, ⟨23,0,false,(78449/250000)⟩, ⟨23,5,true,(166263/250000)⟩, ⟨23,12,true,(176137/1000000)⟩, ⟨24,1,true,(176137/1000000)⟩, ⟨25,0,false,(52927/200000)⟩, ⟨25,7,true,(112713/500000)⟩, ⟨27,0,false,(227573/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨27,1,false,(88907/500000)⟩, ⟨27,2,true,(81081/125000)⟩, ⟨27,5,true,(752839/1000000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor39.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor39 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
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
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  exact coordinate_false p hbox hs hstate50


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpppm.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpppmpmp
