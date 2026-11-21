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

/-! The scalar contradiction of the AB/EF route Rmpppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpppmpmm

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,5) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht11 (by rfl)
  let tb20 := (Bracket.fact (6,9,3) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht19 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨489, false, (572985317481/1000000000000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨458, false, (11982267481/31250000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨349, false, (40665780303/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨259, false, (724173/1000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1249524963931/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (1606366247781/5500000000000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨34, true, (7274782403/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (572985317481/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((572985317481/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (7126648369/13750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((7126648369/13750000000))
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
    cap_seed hs (3,4,9) true (40665780303/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((40665780303/50000000000))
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
    cap_seed hs (2,8,9) true (174973/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((174973/200000))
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
    cap_seed hs (0,4,9) true (83346761361/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((83346761361/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (1249524963931/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-1249524963931/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (12170008683/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-12170008683/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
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
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [[(-1,[234, 459]), (1,[245, 349]), (-1,[249, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(-1,[135, 579]), (-1,[357, 159]), (1,[359, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(1,[247, 179]), (-1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 1 3 4 5 7
def clause : Clause := [[(1,[345, 17]), (-1,[457, 13]), (-1,[357, 14]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 3 4 1 7 9
def clause : Clause := [[(-1,[147, 239]), (-1,[179, 234]), (-1,[479, 123]), (1,[149, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 6 4 1 7 9
def clause : Clause := [[(-1,[147, 269]), (1,[179, 246]), (-1,[479, 126]), (-1,[149, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (1,[178, 345]), (-1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 5 6 0 2 4 8
def clause : Clause := [[(1,[24, 568]), (-1,[248, 56]), (-1,[48, 256]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 1 7 0 2 6 8
def clause : Clause := [[(-1,[26, 178]), (-1,[268, 17]), (-1,[68, 127]), (1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := earSupportTerms (9,2,3,8,4) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨2,6,7,8,9⟩
def clause : Clause := [[(-1,[267, 289]), (1,[268, 279]), (-1,[269, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(1,[246, 569]), (-1,[256, 469]), (-1,[269, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 3 4 5 9
def clause : Clause := [[(-1,[345, 269]), (-1,[459, 236]), (1,[359, 246]), (-1,[349, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (1,[568, 134]), (-1,[468, 135]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 7 2 1 8 9
def clause : Clause := [[(-1,[128, 479]), (1,[189, 247]), (-1,[289, 147]), (-1,[129, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [[(1,[34, 689]), (-1,[348, 69]), (-1,[48, 369]), (-1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(1,[236, 279]), (-1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(-1,[124, 478]), (1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(1,[247, 178]), (-1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 7 2 5 1 8
def clause : Clause := [[(-1,[125, 478]), (1,[158, 247]), (-1,[128, 457]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 9 0 3 5 7
def clause : Clause := [[(-1,[35, 479]), (-1,[357, 49]), (1,[57, 349]), (-1,[37, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 4 9 2 5 1 7
def clause : Clause := [[(-1,[125, 479]), (1,[157, 249]), (-1,[127, 459]), (-1,[257, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.supportPent (9,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (-1,[136, 469]), (1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [[(-1,[234, 259]), (1,[235, 249]), (-1,[239, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨4,0,2,7,8⟩
def clause : Clause := [[(-1,[24, 478]), (-1,[47, 248]), (1,[48, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 4 9 2 3 5 7
def clause : Clause := [[(-1,[235, 479]), (-1,[357, 249]), (1,[257, 349]), (-1,[237, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (1,[134, 57]), (-1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(1,[26, 679]), (-1,[67, 269]), (-1,[69, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(1,[247, 157]), (-1,[257, 147]), (-1,[127, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [[(-1,[247, 19]), (-1,[479, 12]), (-1,[279, 14]), (1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 2 9 3 4 1 7
def clause : Clause := [[(-1,[134, 279]), (-1,[147, 239]), (1,[137, 249]), (-1,[347, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 2 9 5 1 6 7
def clause : Clause := [[(1,[156, 279]), (-1,[167, 259]), (-1,[567, 129]), (-1,[157, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 3 1 2 6 7 9
def clause : Clause := [[(-1,[267, 139]), (1,[679, 123]), (-1,[279, 136]), (-1,[269, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨4,1,6,7,9⟩
def clause : Clause := [[(-1,[146, 479]), (-1,[147, 469]), (1,[149, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(1,[246, 679]), (-1,[267, 469]), (-1,[269, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 2 7 3 5 6 9
def clause : Clause := [[(1,[356, 279]), (-1,[569, 237]), (-1,[369, 257]), (-1,[359, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 3 5 1 6 7 9
def clause : Clause := [[(-1,[167, 359]), (1,[679, 135]), (-1,[179, 356]), (-1,[169, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.2
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 2 3 8 4 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 46, 30], ⟨247, false, (100573/200000)⟩⟩, ⟨.polynomial 1, [9, 42, 37], ⟨347, false, (73149/200000)⟩⟩, ⟨.polynomial 2, [5, 38, 35], ⟨157, false, (72727/200000)⟩⟩, ⟨.polynomial 3, [4, 36, 33], ⟨179, false, (166151/500000)⟩⟩, ⟨.polynomial 4, [79, 70, 76, 71, 26], ⟨18, true, (25299/200000)⟩⟩, ⟨.polynomial 5, [81, 68, 79, 71, 25], ⟨56, true, (33043/250000)⟩⟩, ⟨.polynomial 6, [88, 56, 87, 61, 19], ⟨29, true, (13019/125000)⟩⟩, ⟨.polynomial 7, [67, 62, 66, 63, 16], ⟨234, true, (103431/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (103431/1000000)⟩, ⟨29, true, (13019/125000)⟩, ⟨56, true, (33043/250000)⟩, ⟨18, true, (25299/200000)⟩, ⟨179, false, (166151/500000)⟩, ⟨157, false, (72727/200000)⟩, ⟨347, false, (73149/200000)⟩, ⟨247, false, (100573/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 55, 63, 62, 18], ⟨246, true, (62477/500000)⟩⟩, ⟨.polynomial 9, [85, 52, 81, 54, 32], ⟨358, true, (7881/50000)⟩⟩, ⟨.polynomial 10, [87, 50, 84, 54, 31], ⟨346, true, (109229/1000000)⟩⟩, ⟨.polynomial 11, [3, 45, 66, 56, 25], ⟨349, true, (147279/500000)⟩⟩, ⟨.polynomial 12, [68, 46, 67, 47, 26], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 13, [70, 43, 68, 46, 14], ⟨247, true, (211873/1000000)⟩⟩, ⟨.polynomial 14, [58, 45, 57, 47, 12], ⟨148, true, (34541/250000)⟩⟩, ⟨.polynomial 15, [59, 45, 3, 48, 16], ⟨347, true, (133663/1000000)⟩⟩]
def state1 : List Endpoint := [⟨347, true, (133663/1000000)⟩, ⟨148, true, (34541/250000)⟩, ⟨247, true, (211873/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨349, true, (147279/500000)⟩, ⟨346, true, (109229/1000000)⟩, ⟨358, true, (7881/50000)⟩, ⟨246, true, (62477/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [92, 52, 87, 57, 24], ⟨57, true, (406/3125)⟩⟩, ⟨.polynomial 17, [59, 53, 58, 55, 25], ⟨157, true, (24441/200000)⟩⟩, ⟨.polynomial 18, [60, 45, 59, 46, 15], ⟨359, true, (137853/1000000)⟩⟩, ⟨.polynomial 19, [94, 51, 83, 63, 23], ⟨14, true, (86757/500000)⟩⟩, ⟨.polynomial 20, [95, 48, 84, 62, 24], ⟨15, true, (97719/1000000)⟩⟩, ⟨.polynomial 21, [72, 51, 67, 54, 20], ⟨179, true, (25799/250000)⟩⟩, ⟨.polynomial 22, [94, 57, 88, 65, 27], ⟨48, true, (50653/500000)⟩⟩, ⟨.polynomial 23, [16, 55, 87, 78, 40], ⟨129, true, (56151/500000)⟩⟩]
def state2 : List Endpoint := [⟨129, true, (56151/500000)⟩, ⟨48, true, (50653/500000)⟩, ⟨179, true, (25799/250000)⟩, ⟨15, true, (97719/1000000)⟩, ⟨14, true, (86757/500000)⟩, ⟨359, true, (137853/1000000)⟩, ⟨157, true, (24441/200000)⟩, ⟨57, true, (406/3125)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [60, 99, 65, 4, 8, 3, 32], ⟨17, true, (49973/500000)⟩⟩, ⟨.polynomial 25, [57, 105, 1, 95, 80, 90, 38], ⟨69, true, (58087/500000)⟩⟩, ⟨.polynomial 26, [82, 0, 13, 106, 81, 89, 35], ⟨46, true, (48699/500000)⟩⟩, ⟨.polynomial 27, [62, 100, 17, 96, 70, 10, 35], ⟨78, true, (95493/1000000)⟩⟩, ⟨.polynomial 28, [60, 106, 4, 5, 83, 23, 41], ⟨89, true, (203733/1000000)⟩⟩, ⟨.polynomial 29, [83, 0, 76, 95, 82, 92, 53], ⟨569, true, (28779/200000)⟩⟩, ⟨.polynomial 30, [79, 1, 76, 93, 77, 2, 54], ⟨679, true, (26847/250000)⟩⟩, ⟨.polynomial 31, [64, 90, 9, 23, 61, 93, 32], ⟨237, true, (30179/250000)⟩⟩]
def state3 : List Endpoint := [⟨237, true, (30179/250000)⟩, ⟨679, true, (26847/250000)⟩, ⟨569, true, (28779/200000)⟩, ⟨89, true, (203733/1000000)⟩, ⟨78, true, (95493/1000000)⟩, ⟨46, true, (48699/500000)⟩, ⟨69, true, (58087/500000)⟩, ⟨17, true, (49973/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [95, 87, 3, 23, 6, 88, 58], ⟨689, true, (156017/1000000)⟩⟩, ⟨.polynomial 33, [66, 80, 63, 85, 65, 82, 29], ⟨246, true, (130137/1000000)⟩⟩, ⟨.polynomial 34, [103, 15, 64, 110, 102, 75, 42], ⟨79, true, (38289/250000)⟩⟩, ⟨.polynomial 35, [68, 25, 66, 77, 20, 76, 43], ⟨178, true, (62517/500000)⟩⟩, ⟨.polynomial 36, [69, 17, 66, 78, 68, 77, 44], ⟨179, true, (145441/1000000)⟩⟩, ⟨.polynomial 37, [69, 98, 13, 26, 92, 77, 50], ⟨369, true, (118271/1000000)⟩⟩, ⟨.polynomial 38, [72, 6, 91, 22, 93, 79, 52], ⟨379, true, (32771/200000)⟩⟩, ⟨.polynomial 39, [115, 72, 18, 23, 114, 75, 45], ⟨47, true, (4989/50000)⟩⟩]
def state4 : List Endpoint := [⟨47, true, (4989/50000)⟩, ⟨379, true, (32771/200000)⟩, ⟨369, true, (118271/1000000)⟩, ⟨179, true, (145441/1000000)⟩, ⟨178, true, (62517/500000)⟩, ⟨79, true, (38289/250000)⟩, ⟨246, true, (130137/1000000)⟩, ⟨689, true, (156017/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [96, 34, 17, 94, 118, 77, 66], ⟨568, true, (38521/250000)⟩⟩, ⟨.polynomial 41, [33, 68, 96, 82, 100, 77, 48], ⟨257, true, (61543/500000)⟩⟩, ⟨.polynomial 42, [122, 6, 90, 17, 105, 93, 66], ⟨167, true, (93599/1000000)⟩⟩, ⟨.polynomial 43, [85, 106, 22, 82, 118, 2, 65], ⟨168, true, (27539/250000)⟩⟩, ⟨.polynomial 44, [118, 18, 6], ⟨39, true, (65489/200000)⟩⟩, ⟨.polynomial 45, [5, 28, 81], ⟨45, true, (3227/10000)⟩⟩, ⟨.polynomial 46, [6, 11, 76], ⟨49, true, (21621/62500)⟩⟩, ⟨.polynomial 47, [108, 94, 9], ⟨239, true, (304271/1000000)⟩⟩]
def state5 : List Endpoint := [⟨239, true, (304271/1000000)⟩, ⟨49, true, (21621/62500)⟩, ⟨45, true, (3227/10000)⟩, ⟨39, true, (65489/200000)⟩, ⟨168, true, (27539/250000)⟩, ⟨167, true, (93599/1000000)⟩, ⟨257, true, (61543/500000)⟩, ⟨568, true, (38521/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨239, true, (304271/1000000)⟩, ⟨49, true, (21621/62500)⟩, ⟨45, true, (3227/10000)⟩, ⟨39, true, (65489/200000)⟩, ⟨168, true, (27539/250000)⟩, ⟨167, true, (93599/1000000)⟩, ⟨257, true, (61543/500000)⟩, ⟨47, true, (4989/50000)⟩, ⟨379, true, (32771/200000)⟩, ⟨369, true, (118271/1000000)⟩, ⟨179, true, (145441/1000000)⟩, ⟨178, true, (62517/500000)⟩, ⟨246, true, (130137/1000000)⟩, ⟨689, true, (156017/1000000)⟩, ⟨237, true, (30179/250000)⟩, ⟨679, true, (26847/250000)⟩, ⟨569, true, (28779/200000)⟩, ⟨46, true, (48699/500000)⟩, ⟨17, true, (49973/500000)⟩, ⟨129, true, (56151/500000)⟩, ⟨48, true, (50653/500000)⟩, ⟨15, true, (97719/1000000)⟩, ⟨14, true, (86757/500000)⟩, ⟨157, true, (24441/200000)⟩, ⟨347, true, (133663/1000000)⟩, ⟨148, true, (34541/250000)⟩, ⟨247, true, (211873/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨234, true, (103431/1000000)⟩, ⟨56, true, (33043/250000)⟩, ⟨179, false, (166151/500000)⟩, ⟨347, false, (73149/200000)⟩, ⟨489, false, (572985317481/1000000000000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨458, false, (11982267481/31250000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨349, false, (40665780303/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨259, false, (724173/1000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1249524963931/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 23, 24, 25, 27, 28, 30, 32, 33, 34, 35, 40, 42, 44, 46, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 88, 89, 90, 91, 92, 95, 96, 97, 100, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 120, 121, 122, 123, 124, 127, 128, 129] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [26, 6, 66], ⟨245, true, (427959/1000000)⟩⟩, ⟨.polynomial 49, [27, 44, 62], ⟨279, false, (71249/125000)⟩⟩, ⟨.polynomial 50, [78, 74, 18], ⟨259, true, (65979/200000)⟩⟩, ⟨.polynomial 51, [78, 77, 8], ⟨127, true, (279599/1000000)⟩⟩, ⟨.polynomial 52, [79, 77, 8], ⟨128, true, (74039/250000)⟩⟩, ⟨.polynomial 53, [79, 77, 20], ⟨279, true, (73347/250000)⟩⟩, ⟨.polynomial 54, [79, 78, 19], ⟨289, true, (342017/1000000)⟩⟩, ⟨.polynomial 55, [31, 75, 73], ⟨345, true, (319663/1000000)⟩⟩]
def state6 : List Endpoint := [⟨345, true, (319663/1000000)⟩, ⟨289, true, (342017/1000000)⟩, ⟨279, true, (73347/250000)⟩, ⟨128, true, (74039/250000)⟩, ⟨127, true, (279599/1000000)⟩, ⟨259, true, (65979/200000)⟩, ⟨279, false, (71249/125000)⟩, ⟨245, true, (427959/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [32, 16, 69], ⟨349, true, (195259/500000)⟩⟩, ⟨.polynomial 57, [75, 72, 32], ⟨145, true, (61641/200000)⟩⟩, ⟨.polynomial 58, [73, 71, 20], ⟨149, true, (331441/1000000)⟩⟩, ⟨.polynomial 59, [8, 67], ⟨59, true, (7247/62500)⟩⟩, ⟨.polynomial 60, [103, 10], ⟨29, true, (123547/1000000)⟩⟩, ⟨.polynomial 61, [3], ⟨134, false, (138359/200000)⟩⟩, ⟨.polynomial 62, [6], ⟨135, false, (680337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [72, 27, 32, 107, 101, 95, 85], ⟨368, true, (130463/1000000)⟩⟩]
def state7 : List Endpoint := [⟨368, true, (130463/1000000)⟩, ⟨135, false, (680337/1000000)⟩, ⟨134, false, (138359/200000)⟩, ⟨29, true, (123547/1000000)⟩, ⟨59, true, (7247/62500)⟩, ⟨149, true, (331441/1000000)⟩, ⟨145, true, (61641/200000)⟩, ⟨349, true, (195259/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [72, 92, 45, 108, 103, 30, 84], ⟨367, true, (24919/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [72, 90, 100, 109, 35, 13, 28], ⟨167, true, (13797/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [70, 85, 103, 106, 38, 88, 43], ⟨468, true, (50439/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [70, 3, 102, 107, 40, 88, 79], ⟨156, true, (178279/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [67, 87, 95, 101, 19, 12, 10], ⟨456, true, (327537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [68, 88, 96, 102, 98, 12, 10], ⟨469, true, (78713/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 89, 97, 103, 16, 30, 32], ⟨679, true, (5311/31250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [69, 32, 95, 104, 116, 112, 107], ⟨16, true, (58443/500000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (58443/500000)⟩, ⟨679, true, (5311/31250)⟩, ⟨469, true, (78713/200000)⟩, ⟨456, true, (327537/1000000)⟩, ⟨156, true, (178279/1000000)⟩, ⟨468, true, (50439/500000)⟩, ⟨167, true, (13797/100000)⟩, ⟨367, true, (24919/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [67, 2, 96, 36, 67], ⟨246, false, (3883/10000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [68, 3, 97, 37, 22, 89], ⟨569, true, (158291/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [68, 6, 101, 102, 54, 18, 97], ⟨346, true, (33643/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [25, 4, 99, 101, 53, 104], ⟨246, true, (73901/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [67, 94, 96, 52, 118, 30], ⟨57, true, (68643/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [68, 95, 97, 53, 118, 51, 50], ⟨17, true, (2821/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [69, 96, 98, 54, 33, 31, 18], ⟨79, true, (38073/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [70, 97, 99, 55, 112, 3, 107], ⟨267, true, (102237/1000000)⟩⟩]
def state9 : List Endpoint := [⟨267, true, (102237/1000000)⟩, ⟨79, true, (38073/200000)⟩, ⟨17, true, (2821/20000)⟩, ⟨57, true, (68643/500000)⟩, ⟨246, true, (73901/500000)⟩, ⟨346, true, (33643/200000)⟩, ⟨569, true, (158291/1000000)⟩, ⟨246, false, (3883/10000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨267, true, (102237/1000000)⟩, ⟨79, true, (38073/200000)⟩, ⟨17, true, (2821/20000)⟩, ⟨57, true, (68643/500000)⟩, ⟨346, true, (33643/200000)⟩, ⟨569, true, (158291/1000000)⟩, ⟨246, false, (3883/10000)⟩, ⟨16, true, (58443/500000)⟩, ⟨469, true, (78713/200000)⟩, ⟨456, true, (327537/1000000)⟩, ⟨468, true, (50439/500000)⟩, ⟨167, true, (13797/100000)⟩, ⟨367, true, (24919/200000)⟩, ⟨368, true, (130463/1000000)⟩, ⟨135, false, (680337/1000000)⟩, ⟨134, false, (138359/200000)⟩, ⟨29, true, (123547/1000000)⟩, ⟨149, true, (331441/1000000)⟩, ⟨145, true, (61641/200000)⟩, ⟨349, true, (195259/500000)⟩, ⟨289, true, (342017/1000000)⟩, ⟨128, true, (74039/250000)⟩, ⟨259, true, (65979/200000)⟩, ⟨239, true, (304271/1000000)⟩, ⟨39, true, (65489/200000)⟩, ⟨47, true, (4989/50000)⟩, ⟨379, true, (32771/200000)⟩, ⟨179, true, (145441/1000000)⟩, ⟨46, true, (48699/500000)⟩, ⟨129, true, (56151/500000)⟩, ⟨347, true, (133663/1000000)⟩, ⟨148, true, (34541/250000)⟩, ⟨247, true, (211873/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨234, true, (103431/1000000)⟩, ⟨56, true, (33043/250000)⟩, ⟨179, false, (166151/500000)⟩, ⟨347, false, (73149/200000)⟩, ⟨489, false, (572985317481/1000000000000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨458, false, (11982267481/31250000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨349, false, (40665780303/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨259, false, (724173/1000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1249524963931/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 27, 29, 32, 35, 39, 40, 42, 49, 51, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 122, 124, 125] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [45, 71, 73, 30, 23, 80, 22], ⟨279, true, (376169/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [46, 72, 74, 31, 75, 19], ⟨157, true, (15891/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 0, 70, 73, 30, 37, 9], ⟨67, true, (106579/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [42, 30, 69, 71, 37, 88, 26], ⟨237, true, (17097/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [43, 31, 70, 72, 85, 25, 24], ⟨278, true, (87067/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [44, 32, 71, 73, 53, 34], ⟨279, false, (540757/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [45, 33, 72, 74, 82, 25], ⟨347, true, (150881/1000000)⟩⟩, ⟨.polynomial 63, [87, 45], ⟨289, true, (385861/1000000)⟩⟩]
def state10 : List Endpoint := [⟨289, true, (385861/1000000)⟩, ⟨347, true, (150881/1000000)⟩, ⟨279, false, (540757/1000000)⟩, ⟨278, true, (87067/500000)⟩, ⟨237, true, (17097/100000)⟩, ⟨67, true, (106579/1000000)⟩, ⟨157, true, (15891/125000)⟩, ⟨279, true, (376169/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 64, [98, 5, 8], ⟨27, true, (37727/125000)⟩⟩, ⟨.polynomial 65, [97, 37, 13], ⟨34, true, (358613/1000000)⟩⟩, ⟨.polynomial 66, [98, 17, 82], ⟨13, true, (151443/500000)⟩⟩, ⟨.polynomial 67, [99, 8, 23], ⟨37, true, (162087/500000)⟩⟩, ⟨.polynomial 68, [100, 98, 25], ⟨38, true, (316463/1000000)⟩⟩, ⟨.polynomial 69, [38, 16, 84], ⟨45, true, (165033/500000)⟩⟩, ⟨.polynomial 0, [62, 13, 80], ⟨247, false, (6339/15625)⟩⟩, ⟨.polynomial 70, [94, 92, 20], ⟨259, true, (344291/1000000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (344291/1000000)⟩, ⟨247, false, (6339/15625)⟩, ⟨45, true, (165033/500000)⟩, ⟨38, true, (316463/1000000)⟩, ⟨37, true, (162087/500000)⟩, ⟨13, true, (151443/500000)⟩, ⟨34, true, (358613/1000000)⟩, ⟨27, true, (37727/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 71, [94, 16, 27], ⟨127, true, (333207/1000000)⟩⟩, ⟨.polynomial 1, [10, 90, 88], ⟨345, true, (336881/1000000)⟩⟩, ⟨.polynomial 72, [11, 44, 84], ⟨349, true, (50967/125000)⟩⟩, ⟨.polynomial 2, [90, 87, 17], ⟨145, true, (39141/125000)⟩⟩, ⟨.polynomial 7, [103, 100, 43, 101, 66], ⟨234, true, (53059/500000)⟩⟩, ⟨.polynomial 73, [53, 98, 101, 21, 15], ⟨246, true, (167647/1000000)⟩⟩, ⟨.polynomial 74, [22, 14, 99, 17, 16], ⟨268, true, (102899/1000000)⟩⟩, ⟨.polynomial 9, [112, 98, 10, 5, 82], ⟨358, true, (38863/200000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (38863/200000)⟩, ⟨268, true, (102899/1000000)⟩, ⟨246, true, (167647/1000000)⟩, ⟨234, true, (53059/500000)⟩, ⟨145, true, (39141/125000)⟩, ⟨349, true, (50967/125000)⟩, ⟨345, true, (336881/1000000)⟩, ⟨127, true, (333207/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 75, [11, 5, 48, 99, 83], ⟨389, true, (203421/1000000)⟩⟩, ⟨.polynomial 76, [14, 1, 12, 99, 83], ⟨138, true, (235489/1000000)⟩⟩, ⟨.polynomial 77, [16, 93, 51, 101, 63], ⟨48, true, (58279/500000)⟩⟩, ⟨.polynomial 78, [6, 60, 107, 102, 71], ⟨248, true, (23299/250000)⟩⟩, ⟨.polynomial 12, [0, 97, 108, 98, 78], ⟨489, true, (1061/10000)⟩⟩, ⟨.polynomial 15, [105, 95, 10, 97, 68], ⟨347, true, (153971/1000000)⟩⟩, ⟨.polynomial 16, [119, 101, 16, 103, 75], ⟨57, true, (138527/1000000)⟩⟩, ⟨.polynomial 17, [105, 102, 104, 11, 76], ⟨157, true, (63979/500000)⟩⟩]
def state13 : List Endpoint := [⟨157, true, (63979/500000)⟩, ⟨57, true, (138527/1000000)⟩, ⟨347, true, (153971/1000000)⟩, ⟨489, true, (1061/10000)⟩, ⟨248, true, (23299/250000)⟩, ⟨48, true, (58279/500000)⟩, ⟨138, true, (235489/1000000)⟩, ⟨389, true, (203421/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 19, [21, 49, 119, 108, 74], ⟨14, true, (12887/62500)⟩⟩, ⟨.polynomial 20, [22, 97, 120, 107, 75], ⟨15, true, (50469/500000)⟩⟩, ⟨.polynomial 79, [113, 42, 111, 43, 40], ⟨569, true, (172707/1000000)⟩⟩, ⟨.polynomial 23, [51, 52, 122, 115, 88], ⟨129, true, (15821/125000)⟩⟩, ⟨.polynomial 25, [53, 126, 0, 64, 116, 43, 85], ⟨69, true, (28607/200000)⟩⟩, ⟨.polynomial 26, [9, 0, 8, 127, 117, 123, 83], ⟨46, true, (100289/1000000)⟩⟩, ⟨.polynomial 80, [20, 45, 18, 126, 112, 0, 53], ⟨56, true, (20459/125000)⟩⟩, ⟨.polynomial 81, [21, 125, 109, 127, 114, 0, 82], ⟨46, true, (21059/200000)⟩⟩]
def state14 : List Endpoint := [⟨46, true, (21059/200000)⟩, ⟨56, true, (20459/125000)⟩, ⟨46, true, (100289/1000000)⟩, ⟨69, true, (28607/200000)⟩, ⟨129, true, (15821/125000)⟩, ⟨569, true, (172707/1000000)⟩, ⟨15, true, (50469/500000)⟩, ⟨14, true, (12887/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 82, [22, 117, 109, 124, 21, 119, 46], ⟨359, true, (200613/1000000)⟩⟩, ⟨.polynomial 35, [109, 17, 108, 115, 72, 114, 86], ⟨178, true, (6561/50000)⟩⟩, ⟨.polynomial 36, [110, 1, 108, 116, 59, 115, 87], ⟨179, true, (164859/1000000)⟩⟩, ⟨.polynomial 83, [52, 17, 53, 117, 113, 115, 58], ⟨568, true, (37807/200000)⟩⟩, ⟨.polynomial 37, [61, 128, 8, 48, 124, 116, 93], ⟨369, true, (134271/1000000)⟩⟩, ⟨.polynomial 38, [114, 41, 29, 15, 125, 118, 95], ⟨379, true, (19341/100000)⟩⟩, ⟨.polynomial 84, [135, 77, 22, 13, 33, 26, 61], ⟨58, true, (479/1600)⟩⟩, ⟨.polynomial 39, [136, 115, 13, 17, 36, 118, 61], ⟨47, true, (8217/62500)⟩⟩]
def state15 : List Endpoint := [⟨47, true, (8217/62500)⟩, ⟨58, true, (479/1600)⟩, ⟨379, true, (19341/100000)⟩, ⟨369, true, (134271/1000000)⟩, ⟨568, true, (37807/200000)⟩, ⟨179, true, (164859/1000000)⟩, ⟨178, true, (6561/50000)⟩, ⟨359, true, (200613/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨47, true, (8217/62500)⟩, ⟨58, true, (479/1600)⟩, ⟨379, true, (19341/100000)⟩, ⟨369, true, (134271/1000000)⟩, ⟨568, true, (37807/200000)⟩, ⟨179, true, (164859/1000000)⟩, ⟨178, true, (6561/50000)⟩, ⟨46, true, (21059/200000)⟩, ⟨56, true, (20459/125000)⟩, ⟨69, true, (28607/200000)⟩, ⟨129, true, (15821/125000)⟩, ⟨569, true, (172707/1000000)⟩, ⟨15, true, (50469/500000)⟩, ⟨14, true, (12887/62500)⟩, ⟨157, true, (63979/500000)⟩, ⟨57, true, (138527/1000000)⟩, ⟨347, true, (153971/1000000)⟩, ⟨489, true, (1061/10000)⟩, ⟨248, true, (23299/250000)⟩, ⟨48, true, (58279/500000)⟩, ⟨389, true, (203421/1000000)⟩, ⟨358, true, (38863/200000)⟩, ⟨268, true, (102899/1000000)⟩, ⟨246, true, (167647/1000000)⟩, ⟨234, true, (53059/500000)⟩, ⟨127, true, (333207/1000000)⟩, ⟨247, false, (6339/15625)⟩, ⟨38, true, (316463/1000000)⟩, ⟨37, true, (162087/500000)⟩, ⟨13, true, (151443/500000)⟩, ⟨27, true, (37727/125000)⟩, ⟨289, true, (385861/1000000)⟩, ⟨279, false, (540757/1000000)⟩, ⟨278, true, (87067/500000)⟩, ⟨237, true, (17097/100000)⟩, ⟨279, true, (376169/1000000)⟩, ⟨267, true, (102237/1000000)⟩, ⟨79, true, (38073/200000)⟩, ⟨17, true, (2821/20000)⟩, ⟨16, true, (58443/500000)⟩, ⟨469, true, (78713/200000)⟩, ⟨368, true, (130463/1000000)⟩, ⟨128, true, (74039/250000)⟩, ⟨239, true, (304271/1000000)⟩, ⟨247, true, (211873/1000000)⟩, ⟨179, false, (166151/500000)⟩, ⟨347, false, (73149/200000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨458, false, (11982267481/31250000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨349, false, (40665780303/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨259, false, (724173/1000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨158, true, (1249524963931/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 31, 33, 35, 36, 37, 39, 40, 42, 43, 44, 47, 48, 49, 50, 55, 56, 61, 69, 71, 80, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [42, 73, 31, 75, 10, 74, 26], ⟨189, true, (46339/250000)⟩⟩, ⟨.polynomial 41, [25, 72, 88, 81, 44, 79, 53], ⟨257, true, (126283/1000000)⟩⟩, ⟨.polynomial 43, [83, 94, 14, 43, 31, 6, 68], ⟨168, true, (131759/1000000)⟩⟩, ⟨.polynomial 86, [85, 12, 22, 6, 30, 43, 70], ⟨689, true, (48947/250000)⟩⟩, ⟨.polynomial 44, [98, 13, 7], ⟨39, true, (185153/500000)⟩⟩, ⟨.polynomial 46, [5, 42, 78], ⟨49, true, (414837/1000000)⟩⟩, ⟨.polynomial 47, [96, 90, 9], ⟨239, true, (320271/1000000)⟩⟩, ⟨.polynomial 48, [51, 5, 85], ⟨245, true, (107789/250000)⟩⟩]
def state16 : List Endpoint := [⟨245, true, (107789/250000)⟩, ⟨239, true, (320271/1000000)⟩, ⟨49, true, (414837/1000000)⟩, ⟨39, true, (185153/500000)⟩, ⟨689, true, (48947/250000)⟩, ⟨168, true, (131759/1000000)⟩, ⟨257, true, (126283/1000000)⟩, ⟨189, true, (46339/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 50, [94, 92, 19], ⟨259, true, (358707/1000000)⟩⟩, ⟨.polynomial 52, [94, 31, 6], ⟨128, true, (163829/500000)⟩⟩, ⟨.polynomial 54, [32, 94, 6], ⟨289, true, (391687/1000000)⟩⟩, ⟨.polynomial 55, [27, 91, 89], ⟨345, true, (339971/1000000)⟩⟩, ⟨.polynomial 56, [28, 14, 85], ⟨349, true, (440381/1000000)⟩⟩, ⟨.polynomial 57, [91, 88, 27], ⟨145, true, (156979/500000)⟩⟩, ⟨.polynomial 58, [89, 61, 19], ⟨479, false, (260443/1000000)⟩⟩, ⟨.polynomial 58, [90, 88, 20], ⟨149, true, (350859/1000000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (350859/1000000)⟩, ⟨479, false, (260443/1000000)⟩, ⟨145, true, (156979/500000)⟩, ⟨349, true, (440381/1000000)⟩, ⟨345, true, (339971/1000000)⟩, ⟨289, true, (391687/1000000)⟩, ⟨128, true, (163829/500000)⟩, ⟨259, true, (358707/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 59, [7, 85], ⟨59, true, (126079/1000000)⟩⟩, ⟨.polynomial 60, [47, 49], ⟨29, true, (35569/250000)⟩⟩, ⟨.polynomial 87, [10, 66], ⟨258, true, (269553/1000000)⟩⟩, ⟨.polynomial 61, [5], ⟨134, false, (343021/500000)⟩⟩, ⟨.polynomial 62, [8], ⟨135, false, (660029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [91, 44, 28, 117, 48, 110, 103], ⟨368, true, (75491/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [91, 108, 30, 118, 50, 56, 102], ⟨367, true, (144641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [91, 45, 115, 119, 23, 67, 97], ⟨467, true, (61491/500000)⟩⟩]
def state18 : List Endpoint := [⟨467, true, (61491/500000)⟩, ⟨367, true, (144641/1000000)⟩, ⟨368, true, (75491/500000)⟩, ⟨135, false, (660029/1000000)⟩, ⟨134, false, (343021/500000)⟩, ⟨258, true, (269553/1000000)⟩, ⟨29, true, (35569/250000)⟩, ⟨59, true, (126079/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [92, 46, 116, 120, 62, 49, 30], ⟨167, true, (2668/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [90, 104, 64, 119, 26, 46, 97], ⟨568, true, (214637/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [90, 4, 118, 120, 38, 107, 98], ⟨156, true, (45103/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [89, 105, 42, 27, 56, 7, 6], ⟨137, false, (136949/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [88, 107, 113, 118, 20, 16, 14], ⟨456, true, (167529/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [89, 108, 114, 119, 116, 16, 13], ⟨469, true, (25913/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [90, 109, 115, 120, 65, 32, 35], ⟨679, true, (1001/5000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [91, 110, 116, 121, 20, 51, 30], ⟨689, true, (109209/500000)⟩⟩]
def state19 : List Endpoint := [⟨689, true, (109209/500000)⟩, ⟨679, true, (1001/5000)⟩, ⟨469, true, (25913/62500)⟩, ⟨456, true, (167529/500000)⟩, ⟨137, false, (136949/250000)⟩, ⟨156, true, (45103/250000)⟩, ⟨568, true, (214637/1000000)⟩, ⟨167, true, (2668/15625)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [91, 35, 116, 122, 129, 61, 125], ⟨16, true, (59977/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [89, 3, 117, 56, 89], ⟨246, false, (367257/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [90, 4, 118, 57, 25, 110], ⟨569, true, (179881/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [90, 0, 119, 121, 59, 23, 22], ⟨346, true, (44769/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [68, 5, 120, 72, 69, 25], ⟨268, true, (104001/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [69, 6, 121, 73, 93, 22], ⟨469, false, (37737/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [91, 116, 118, 54, 67, 51, 50], ⟨17, true, (76359/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [92, 117, 119, 55, 34, 33, 22], ⟨79, true, (53979/250000)⟩⟩]
def state20 : List Endpoint := [⟨79, true, (53979/250000)⟩, ⟨17, true, (76359/500000)⟩, ⟨469, false, (37737/62500)⟩, ⟨268, true, (104001/1000000)⟩, ⟨346, true, (44769/250000)⟩, ⟨569, true, (179881/1000000)⟩, ⟨246, false, (367257/1000000)⟩, ⟨16, true, (59977/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨79, true, (53979/250000)⟩, ⟨17, true, (76359/500000)⟩, ⟨469, false, (37737/62500)⟩, ⟨268, true, (104001/1000000)⟩, ⟨346, true, (44769/250000)⟩, ⟨569, true, (179881/1000000)⟩, ⟨246, false, (367257/1000000)⟩, ⟨16, true, (59977/500000)⟩, ⟨689, true, (109209/500000)⟩, ⟨679, true, (1001/5000)⟩, ⟨456, true, (167529/500000)⟩, ⟨137, false, (136949/250000)⟩, ⟨156, true, (45103/250000)⟩, ⟨568, true, (214637/1000000)⟩, ⟨167, true, (2668/15625)⟩, ⟨467, true, (61491/500000)⟩, ⟨367, true, (144641/1000000)⟩, ⟨368, true, (75491/500000)⟩, ⟨135, false, (660029/1000000)⟩, ⟨134, false, (343021/500000)⟩, ⟨258, true, (269553/1000000)⟩, ⟨29, true, (35569/250000)⟩, ⟨59, true, (126079/1000000)⟩, ⟨149, true, (350859/1000000)⟩, ⟨145, true, (156979/500000)⟩, ⟨349, true, (440381/1000000)⟩, ⟨289, true, (391687/1000000)⟩, ⟨128, true, (163829/500000)⟩, ⟨259, true, (358707/1000000)⟩, ⟨239, true, (320271/1000000)⟩, ⟨39, true, (185153/500000)⟩, ⟨168, true, (131759/1000000)⟩, ⟨257, true, (126283/1000000)⟩, ⟨47, true, (8217/62500)⟩, ⟨379, true, (19341/100000)⟩, ⟨179, true, (164859/1000000)⟩, ⟨46, true, (21059/200000)⟩, ⟨56, true, (20459/125000)⟩, ⟨129, true, (15821/125000)⟩, ⟨347, true, (153971/1000000)⟩, ⟨489, true, (1061/10000)⟩, ⟨248, true, (23299/250000)⟩, ⟨246, true, (167647/1000000)⟩, ⟨234, true, (53059/500000)⟩, ⟨247, true, (211873/1000000)⟩, ⟨179, false, (166151/500000)⟩, ⟨347, false, (73149/200000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨349, false, (40665780303/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 33, 35, 37, 38, 40, 42, 45, 47, 48, 50, 56, 57, 58, 63, 64, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [52, 75, 77, 39, 87, 42, 83], ⟨267, true, (52791/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [53, 76, 78, 40, 30, 85, 29], ⟨279, true, (393991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [54, 77, 79, 41, 80, 26], ⟨157, true, (64049/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 0, 75, 78, 39, 40, 10], ⟨67, true, (29413/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [51, 39, 74, 76, 47, 92, 33], ⟨237, true, (43891/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [52, 40, 75, 77, 46, 32, 31], ⟨278, true, (23603/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [53, 41, 76, 78, 60, 44], ⟨279, false, (538197/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [54, 42, 77, 79, 87, 32], ⟨347, true, (39957/250000)⟩⟩]
def state21 : List Endpoint := [⟨347, true, (39957/250000)⟩, ⟨279, false, (538197/1000000)⟩, ⟨278, true, (23603/125000)⟩, ⟨237, true, (43891/250000)⟩, ⟨67, true, (29413/250000)⟩, ⟨157, true, (64049/500000)⟩, ⟨279, true, (393991/1000000)⟩, ⟨267, true, (52791/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [101, 4, 7], ⟨27, true, (158117/500000)⟩⟩, ⟨.polynomial 65, [100, 45, 13], ⟨34, true, (377371/1000000)⟩⟩, ⟨.polynomial 66, [101, 17, 86], ⟨13, true, (152977/500000)⟩⟩, ⟨.polynomial 67, [102, 7, 27], ⟨37, true, (355293/1000000)⟩⟩, ⟨.polynomial 68, [103, 101, 29], ⟨38, true, (168491/500000)⟩⟩, ⟨.polynomial 88, [46, 13, 83], ⟨49, true, (110097/250000)⟩⟩, ⟨.polynomial 0, [58, 12, 84], ⟨249, true, (43679/62500)⟩⟩, ⟨.polynomial 0, [69, 13, 85], ⟨247, false, (193937/500000)⟩⟩]
def state22 : List Endpoint := [⟨247, false, (193937/500000)⟩, ⟨249, true, (43679/62500)⟩, ⟨49, true, (110097/250000)⟩, ⟨38, true, (168491/500000)⟩, ⟨37, true, (355293/1000000)⟩, ⟨13, true, (152977/500000)⟩, ⟨34, true, (377371/1000000)⟩, ⟨27, true, (158117/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 89, [99, 98, 28], ⟨125, true, (91603/250000)⟩⟩, ⟨.polynomial 70, [100, 98, 22], ⟨259, true, (365881/1000000)⟩⟩, ⟨.polynomial 71, [100, 17, 32], ⟨127, true, (184667/500000)⟩⟩, ⟨.polynomial 90, [101, 22, 50], ⟨128, true, (8219/25000)⟩⟩, ⟨.polynomial 91, [19, 101, 29], ⟨279, true, (199391/500000)⟩⟩, ⟨.polynomial 92, [24, 102, 29], ⟨289, true, (415419/1000000)⟩⟩, ⟨.polynomial 1, [14, 99, 97], ⟨345, true, (86457/250000)⟩⟩, ⟨.polynomial 72, [15, 57, 93], ⟨349, true, (223119/500000)⟩⟩]
def state23 : List Endpoint := [⟨349, true, (223119/500000)⟩, ⟨345, true, (86457/250000)⟩, ⟨289, true, (415419/1000000)⟩, ⟨279, true, (199391/500000)⟩, ⟨128, true, (8219/25000)⟩, ⟨127, true, (184667/500000)⟩, ⟨259, true, (365881/1000000)⟩, ⟨125, true, (91603/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 2, [99, 96, 21], ⟨145, true, (157049/500000)⟩⟩, ⟨.polynomial 93, [40, 95, 34], ⟨469, true, (208091/500000)⟩⟩, ⟨.polynomial 94, [118, 116, 15, 48, 87], ⟨15, true, (51777/500000)⟩⟩, ⟨.polynomial 7, [113, 12, 56, 68, 80], ⟨234, true, (108407/1000000)⟩⟩, ⟨.polynomial 95, [23, 109, 57, 27, 21], ⟨236, true, (93167/1000000)⟩⟩, ⟨.polynomial 73, [73, 110, 14, 28, 22], ⟨246, true, (10857/62500)⟩⟩, ⟨.polynomial 74, [29, 8, 111, 24, 23], ⟨268, true, (28531/250000)⟩⟩, ⟨.polynomial 9, [123, 110, 18, 8, 96], ⟨358, true, (206977/1000000)⟩⟩]
def state24 : List Endpoint := [⟨358, true, (206977/1000000)⟩, ⟨268, true, (28531/250000)⟩, ⟨246, true, (10857/62500)⟩, ⟨236, true, (93167/1000000)⟩, ⟨234, true, (108407/1000000)⟩, ⟨15, true, (51777/500000)⟩, ⟨469, true, (208091/500000)⟩, ⟨145, true, (157049/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨358, true, (206977/1000000)⟩, ⟨268, true, (28531/250000)⟩, ⟨246, true, (10857/62500)⟩, ⟨236, true, (93167/1000000)⟩, ⟨234, true, (108407/1000000)⟩, ⟨15, true, (51777/500000)⟩, ⟨469, true, (208091/500000)⟩, ⟨145, true, (157049/500000)⟩, ⟨349, true, (223119/500000)⟩, ⟨345, true, (86457/250000)⟩, ⟨289, true, (415419/1000000)⟩, ⟨279, true, (199391/500000)⟩, ⟨128, true, (8219/25000)⟩, ⟨127, true, (184667/500000)⟩, ⟨259, true, (365881/1000000)⟩, ⟨125, true, (91603/250000)⟩, ⟨247, false, (193937/500000)⟩, ⟨249, true, (43679/62500)⟩, ⟨49, true, (110097/250000)⟩, ⟨38, true, (168491/500000)⟩, ⟨37, true, (355293/1000000)⟩, ⟨13, true, (152977/500000)⟩, ⟨34, true, (377371/1000000)⟩, ⟨27, true, (158117/500000)⟩, ⟨279, false, (538197/1000000)⟩, ⟨278, true, (23603/125000)⟩, ⟨237, true, (43891/250000)⟩, ⟨267, true, (52791/500000)⟩, ⟨17, true, (76359/500000)⟩, ⟨469, false, (37737/62500)⟩, ⟨346, true, (44769/250000)⟩, ⟨246, false, (367257/1000000)⟩, ⟨16, true, (59977/500000)⟩, ⟨456, true, (167529/500000)⟩, ⟨137, false, (136949/250000)⟩, ⟨568, true, (214637/1000000)⟩, ⟨368, true, (75491/500000)⟩, ⟨135, false, (660029/1000000)⟩, ⟨134, false, (343021/500000)⟩, ⟨258, true, (269553/1000000)⟩, ⟨29, true, (35569/250000)⟩, ⟨149, true, (350859/1000000)⟩, ⟨239, true, (320271/1000000)⟩, ⟨39, true, (185153/500000)⟩, ⟨257, true, (126283/1000000)⟩, ⟨47, true, (8217/62500)⟩, ⟨46, true, (21059/200000)⟩, ⟨489, true, (1061/10000)⟩, ⟨179, false, (166151/500000)⟩, ⟨347, false, (73149/200000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨349, false, (40665780303/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 31, 33, 34, 36, 38, 39, 42, 43, 45, 49, 50, 51, 52, 53, 55, 61, 62, 64, 65, 68, 72, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 121, 122, 123, 124, 125, 126] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 75, [19, 8, 43, 81, 67], ⟨389, true, (9429/40000)⟩⟩, ⟨.polynomial 77, [23, 74, 46, 82, 50], ⟨48, true, (64693/500000)⟩⟩, ⟨.polynomial 78, [6, 49, 19, 83, 55], ⟨248, true, (47027/500000)⟩⟩, ⟨.polynomial 12, [0, 78, 20, 79, 61], ⟨489, true, (106871/1000000)⟩⟩, ⟨.polynomial 96, [90, 77, 1, 78, 20], ⟨148, true, (13927/100000)⟩⟩, ⟨.polynomial 15, [87, 77, 13, 79, 55], ⟨347, true, (160879/1000000)⟩⟩, ⟨.polynomial 19, [27, 47, 95, 88, 57], ⟨14, true, (54069/250000)⟩⟩, ⟨.polynomial 79, [92, 13, 90, 40, 38], ⟨569, true, (38047/200000)⟩⟩]
def state25 : List Endpoint := [⟨569, true, (38047/200000)⟩, ⟨14, true, (54069/250000)⟩, ⟨347, true, (160879/1000000)⟩, ⟨148, true, (13927/100000)⟩, ⟨489, true, (106871/1000000)⟩, ⟨248, true, (47027/500000)⟩, ⟨48, true, (64693/500000)⟩, ⟨389, true, (9429/40000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 97, [21, 81, 33, 82, 24], ⟨178, true, (33457/250000)⟩⟩, ⟨.polynomial 21, [22, 81, 20, 83, 57], ⟨247, true, (214969/1000000)⟩⟩, ⟨.polynomial 21, [23, 82, 21, 84, 26], ⟨179, true, (18417/100000)⟩⟩, ⟨.polynomial 23, [51, 52, 100, 28, 72], ⟨129, true, (137873/1000000)⟩⟩, ⟨.polynomial 98, [55, 53, 101, 20, 73], ⟨139, true, (205677/1000000)⟩⟩, ⟨.polynomial 80, [22, 45, 20, 103, 93, 59, 51], ⟨56, true, (85751/500000)⟩⟩, ⟨.polynomial 81, [23, 102, 90, 104, 95, 0, 66], ⟨46, true, (108271/1000000)⟩⟩, ⟨.polynomial 99, [56, 105, 2, 0, 23, 47, 53], ⟨69, true, (79023/500000)⟩⟩]
def state26 : List Endpoint := [⟨69, true, (79023/500000)⟩, ⟨46, true, (108271/1000000)⟩, ⟨56, true, (85751/500000)⟩, ⟨139, true, (205677/1000000)⟩, ⟨129, true, (137873/1000000)⟩, ⟨179, true, (18417/100000)⟩, ⟨247, true, (214969/1000000)⟩, ⟨178, true, (33457/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [57, 19, 4, 46, 33, 94, 73], ⟨369, true, (2817/20000)⟩⟩, ⟨.polynomial 38, [92, 43, 31, 11, 34, 96, 75], ⟨379, true, (40633/200000)⟩⟩, ⟨.polynomial 84, [109, 13, 18, 11, 37, 25, 56], ⟨58, true, (39921/125000)⟩⟩, ⟨.polynomial 39, [110, 93, 24, 13, 40, 96, 56], ⟨47, true, (34411/250000)⟩⟩, ⟨.polynomial 100, [35, 93, 32, 97, 59, 94, 36], ⟨158, true, (23131/100000)⟩⟩, ⟨.polynomial 85, [33, 93, 31, 95, 9, 94, 37], ⟨189, true, (6609/31250)⟩⟩, ⟨.polynomial 101, [113, 94, 101, 40, 42, 97, 75], ⟨57, true, (147217/1000000)⟩⟩, ⟨.polynomial 102, [38, 95, 36, 98, 67, 64, 79], ⟨157, true, (16107/125000)⟩⟩]
def state27 : List Endpoint := [⟨157, true, (16107/125000)⟩, ⟨57, true, (147217/1000000)⟩, ⟨189, true, (6609/31250)⟩, ⟨158, true, (23131/100000)⟩, ⟨47, true, (34411/250000)⟩, ⟨58, true, (39921/125000)⟩, ⟨379, true, (40633/200000)⟩, ⟨369, true, (2817/20000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 41, [28, 95, 41, 103, 66, 101, 77], ⟨257, true, (12893/100000)⟩⟩, ⟨.polynomial 43, [105, 113, 30, 61, 46, 60, 91], ⟨168, true, (18071/125000)⟩⟩, ⟨.polynomial 86, [107, 10, 24, 9, 45, 32, 93], ⟨689, true, (220873/1000000)⟩⟩, ⟨.polynomial 103, [119, 12, 29], ⟨24, true, (374983/1000000)⟩⟩, ⟨.polynomial 44, [118, 12, 11], ⟨39, true, (48987/125000)⟩⟩, ⟨.polynomial 104, [32, 113, 107], ⟨123, true, (279167/1000000)⟩⟩, ⟨.polynomial 47, [33, 113, 13], ⟨239, true, (327017/1000000)⟩⟩, ⟨.polynomial 48, [21, 6, 108], ⟨245, true, (436899/1000000)⟩⟩]
def state28 : List Endpoint := [⟨245, true, (436899/1000000)⟩, ⟨239, true, (327017/1000000)⟩, ⟨123, true, (279167/1000000)⟩, ⟨39, true, (48987/125000)⟩, ⟨24, true, (374983/1000000)⟩, ⟨689, true, (220873/1000000)⟩, ⟨168, true, (18071/125000)⟩, ⟨257, true, (12893/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨245, true, (436899/1000000)⟩, ⟨239, true, (327017/1000000)⟩, ⟨123, true, (279167/1000000)⟩, ⟨39, true, (48987/125000)⟩, ⟨24, true, (374983/1000000)⟩, ⟨689, true, (220873/1000000)⟩, ⟨168, true, (18071/125000)⟩, ⟨257, true, (12893/100000)⟩, ⟨157, true, (16107/125000)⟩, ⟨57, true, (147217/1000000)⟩, ⟨189, true, (6609/31250)⟩, ⟨158, true, (23131/100000)⟩, ⟨47, true, (34411/250000)⟩, ⟨58, true, (39921/125000)⟩, ⟨379, true, (40633/200000)⟩, ⟨369, true, (2817/20000)⟩, ⟨46, true, (108271/1000000)⟩, ⟨129, true, (137873/1000000)⟩, ⟨179, true, (18417/100000)⟩, ⟨247, true, (214969/1000000)⟩, ⟨178, true, (33457/250000)⟩, ⟨569, true, (38047/200000)⟩, ⟨14, true, (54069/250000)⟩, ⟨347, true, (160879/1000000)⟩, ⟨148, true, (13927/100000)⟩, ⟨489, true, (106871/1000000)⟩, ⟨248, true, (47027/500000)⟩, ⟨389, true, (9429/40000)⟩, ⟨358, true, (206977/1000000)⟩, ⟨268, true, (28531/250000)⟩, ⟨246, true, (10857/62500)⟩, ⟨236, true, (93167/1000000)⟩, ⟨15, true, (51777/500000)⟩, ⟨279, true, (199391/500000)⟩, ⟨127, true, (184667/500000)⟩, ⟨38, true, (168491/500000)⟩, ⟨13, true, (152977/500000)⟩, ⟨27, true, (158117/500000)⟩, ⟨279, false, (538197/1000000)⟩, ⟨278, true, (23603/125000)⟩, ⟨237, true, (43891/250000)⟩, ⟨267, true, (52791/500000)⟩, ⟨17, true, (76359/500000)⟩, ⟨469, false, (37737/62500)⟩, ⟨16, true, (59977/500000)⟩, ⟨137, false, (136949/250000)⟩, ⟨179, false, (166151/500000)⟩, ⟨347, false, (73149/200000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨349, false, (40665780303/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 43, 45, 51, 53, 55, 56, 57, 58, 59, 60, 61, 64, 66, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 49, [53, 33, 69], ⟨247, false, (383083/1000000)⟩⟩, ⟨.polynomial 49, [20, 34, 70], ⟨249, true, (706751/1000000)⟩⟩, ⟨.polynomial 50, [84, 82, 23], ⟨259, true, (75247/200000)⟩⟩, ⟨.polynomial 52, [84, 32, 9], ⟨128, true, (87923/250000)⟩⟩, ⟨.polynomial 54, [33, 84, 9], ⟨289, true, (427997/1000000)⟩⟩, ⟨.polynomial 55, [28, 81, 79], ⟨345, true, (346879/1000000)⟩⟩, ⟨.polynomial 56, [29, 20, 75], ⟨349, true, (114261/250000)⟩⟩, ⟨.polynomial 105, [52, 21, 53], ⟨139, false, (676933/1000000)⟩⟩]
def state29 : List Endpoint := [⟨139, false, (676933/1000000)⟩, ⟨349, true, (114261/250000)⟩, ⟨345, true, (346879/1000000)⟩, ⟨289, true, (427997/1000000)⟩, ⟨128, true, (87923/250000)⟩, ⟨259, true, (75247/200000)⟩, ⟨249, true, (706751/1000000)⟩, ⟨247, false, (383083/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 57, [82, 79, 16], ⟨145, true, (39357/125000)⟩⟩, ⟨.polynomial 58, [80, 57, 27], ⟨479, false, (60283/250000)⟩⟩, ⟨.polynomial 58, [81, 79, 28], ⟨149, true, (37017/100000)⟩⟩, ⟨.polynomial 59, [8, 77], ⟨59, true, (1653/12500)⟩⟩, ⟨.polynomial 60, [49, 50], ⟨29, true, (18733/125000)⟩⟩, ⟨.polynomial 106, [2, 56], ⟨169, true, (151689/1000000)⟩⟩, ⟨.polynomial 107, [54, 13], ⟨234, true, (5491/50000)⟩⟩, ⟨.polynomial 61, [6], ⟨134, false, (85643/125000)⟩⟩]
def state30 : List Endpoint := [⟨134, false, (85643/125000)⟩, ⟨234, true, (5491/50000)⟩, ⟨169, true, (151689/1000000)⟩, ⟨29, true, (18733/125000)⟩, ⟨59, true, (1653/12500)⟩, ⟨149, true, (37017/100000)⟩, ⟨479, false, (60283/250000)⟩, ⟨145, true, (39357/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 62, [10], ⟨135, false, (653121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [84, 47, 33, 106, 52, 101, 95], ⟨368, true, (158597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 47, 103, 107, 40, 101, 42], ⟨146, true, (221363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 48, 104, 108, 31, 38, 89], ⟨467, true, (62913/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 49, 105, 109, 62, 54, 40], ⟨167, true, (181871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [83, 96, 65, 108, 34, 49, 32], ⟨568, true, (227121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [83, 4, 107, 109, 54, 99, 33], ⟨156, true, (182841/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [82, 97, 32, 35, 59, 7, 6], ⟨137, false, (272587/500000)⟩⟩]
def state31 : List Endpoint := [⟨137, false, (272587/500000)⟩, ⟨156, true, (182841/1000000)⟩, ⟨568, true, (227121/1000000)⟩, ⟨167, true, (181871/1000000)⟩, ⟨467, true, (62913/500000)⟩, ⟨146, true, (221363/1000000)⟩, ⟨368, true, (158597/1000000)⟩, ⟨135, false, (653121/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [81, 99, 105, 55, 24, 18, 15], ⟨456, true, (84389/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [82, 100, 106, 56, 23, 18, 14], ⟨469, true, (216281/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [83, 101, 107, 57, 59, 40, 44], ⟨679, true, (218589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [84, 102, 108, 58, 22, 54, 37], ⟨689, true, (246959/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [84, 43, 108, 59, 118, 64, 114], ⟨16, true, (30087/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [82, 3, 109, 59, 82], ⟨246, false, (349303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [83, 4, 110, 60, 27, 102], ⟨569, true, (195909/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [84, 100, 64, 50, 35, 89], ⟨47, false, (65019/200000)⟩⟩]
def state32 : List Endpoint := [⟨47, false, (65019/200000)⟩, ⟨569, true, (195909/1000000)⟩, ⟨246, false, (349303/1000000)⟩, ⟨16, true, (30087/250000)⟩, ⟨689, true, (246959/1000000)⟩, ⟨679, true, (218589/1000000)⟩, ⟨469, true, (216281/500000)⟩, ⟨456, true, (84389/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [70, 5, 112, 73, 72, 33], ⟨236, true, (9449/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [71, 6, 113, 74, 52, 31], ⟨246, true, (87897/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [72, 7, 114, 75, 73, 29], ⟨268, true, (116591/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [73, 8, 115, 76, 20, 58, 28], ⟨346, true, (4669/25000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [74, 9, 116, 77, 90, 107, 25], ⟨146, false, (9191/20000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [75, 10, 117, 78, 90, 27], ⟨469, false, (9277/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [89, 112, 114, 61, 74, 60, 70], ⟨17, true, (156669/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [90, 113, 115, 62, 6, 5, 121], ⟨267, true, (53603/500000)⟩⟩]
def state33 : List Endpoint := [⟨267, true, (53603/500000)⟩, ⟨17, true, (156669/1000000)⟩, ⟨469, false, (9277/15625)⟩, ⟨146, false, (9191/20000)⟩, ⟨346, true, (4669/25000)⟩, ⟨268, true, (116591/1000000)⟩, ⟨246, true, (87897/500000)⟩, ⟨236, true, (9449/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨267, true, (53603/500000)⟩, ⟨17, true, (156669/1000000)⟩, ⟨469, false, (9277/15625)⟩, ⟨146, false, (9191/20000)⟩, ⟨346, true, (4669/25000)⟩, ⟨268, true, (116591/1000000)⟩, ⟨246, true, (87897/500000)⟩, ⟨236, true, (9449/100000)⟩, ⟨47, false, (65019/200000)⟩, ⟨569, true, (195909/1000000)⟩, ⟨246, false, (349303/1000000)⟩, ⟨16, true, (30087/250000)⟩, ⟨689, true, (246959/1000000)⟩, ⟨679, true, (218589/1000000)⟩, ⟨456, true, (84389/250000)⟩, ⟨137, false, (272587/500000)⟩, ⟨156, true, (182841/1000000)⟩, ⟨568, true, (227121/1000000)⟩, ⟨167, true, (181871/1000000)⟩, ⟨467, true, (62913/500000)⟩, ⟨146, true, (221363/1000000)⟩, ⟨368, true, (158597/1000000)⟩, ⟨135, false, (653121/1000000)⟩, ⟨134, false, (85643/125000)⟩, ⟨234, true, (5491/50000)⟩, ⟨169, true, (151689/1000000)⟩, ⟨29, true, (18733/125000)⟩, ⟨59, true, (1653/12500)⟩, ⟨149, true, (37017/100000)⟩, ⟨145, true, (39357/125000)⟩, ⟨139, false, (676933/1000000)⟩, ⟨349, true, (114261/250000)⟩, ⟨289, true, (427997/1000000)⟩, ⟨128, true, (87923/250000)⟩, ⟨259, true, (75247/200000)⟩, ⟨249, true, (706751/1000000)⟩, ⟨239, true, (327017/1000000)⟩, ⟨123, true, (279167/1000000)⟩, ⟨39, true, (48987/125000)⟩, ⟨168, true, (18071/125000)⟩, ⟨257, true, (12893/100000)⟩, ⟨47, true, (34411/250000)⟩, ⟨379, true, (40633/200000)⟩, ⟨369, true, (2817/20000)⟩, ⟨46, true, (108271/1000000)⟩, ⟨129, true, (137873/1000000)⟩, ⟨179, true, (18417/100000)⟩, ⟨247, true, (214969/1000000)⟩, ⟨347, true, (160879/1000000)⟩, ⟨489, true, (106871/1000000)⟩, ⟨248, true, (47027/500000)⟩, ⟨179, false, (166151/500000)⟩, ⟨347, false, (73149/200000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨349, false, (40665780303/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 35, 36, 37, 38, 41, 42, 43, 46, 47, 52, 54, 55, 56, 57, 58, 59, 63, 65, 66, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [56, 78, 80, 48, 36, 35, 34], ⟨279, true, (202687/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [54, 47, 74, 76, 25, 38, 37], ⟨237, true, (89589/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [55, 48, 75, 77, 52, 35, 34], ⟨278, true, (100101/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [56, 49, 76, 78, 61, 48], ⟨279, false, (536169/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [57, 50, 77, 79, 87, 35], ⟨347, true, (81409/500000)⟩⟩, ⟨.polynomial 65, [95, 49, 9], ⟨34, true, (388031/1000000)⟩⟩, ⟨.polynomial 66, [96, 17, 85], ⟨13, true, (76587/250000)⟩⟩, ⟨.polynomial 68, [97, 95, 28], ⟨38, true, (344597/1000000)⟩⟩]
def state34 : List Endpoint := [⟨38, true, (344597/1000000)⟩, ⟨13, true, (76587/250000)⟩, ⟨34, true, (388031/1000000)⟩, ⟨347, true, (81409/500000)⟩, ⟨279, false, (536169/1000000)⟩, ⟨278, true, (100101/500000)⟩, ⟨237, true, (89589/500000)⟩, ⟨279, true, (202687/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 108, [15, 92, 51], ⟨239, true, (16417/50000)⟩⟩, ⟨.polynomial 109, [15, 94, 29], ⟨124, true, (490157/1000000)⟩⟩, ⟨.polynomial 0, [57, 9, 83], ⟨249, true, (713343/1000000)⟩⟩, ⟨.polynomial 0, [69, 10, 84], ⟨247, false, (376491/1000000)⟩⟩, ⟨.polynomial 89, [98, 97, 28], ⟨125, true, (368841/1000000)⟩⟩, ⟨.polynomial 70, [99, 97, 22], ⟨259, true, (381909/1000000)⟩⟩, ⟨.polynomial 71, [99, 14, 32], ⟨127, true, (382077/1000000)⟩⟩, ⟨.polynomial 90, [100, 20, 54], ⟨128, true, (354159/1000000)⟩⟩]
def state35 : List Endpoint := [⟨128, true, (354159/1000000)⟩, ⟨127, true, (382077/1000000)⟩, ⟨259, true, (381909/1000000)⟩, ⟨125, true, (368841/1000000)⟩, ⟨247, false, (376491/1000000)⟩, ⟨249, true, (713343/1000000)⟩, ⟨124, true, (490157/1000000)⟩, ⟨239, true, (16417/50000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 91, [16, 100, 29], ⟨279, true, (83759/200000)⟩⟩, ⟨.polynomial 91, [13, 17, 101], ⟨679, false, (335963/1000000)⟩⟩, ⟨.polynomial 92, [23, 102, 30], ⟨289, true, (9131/20000)⟩⟩, ⟨.polynomial 1, [14, 99, 97], ⟨345, true, (174409/500000)⟩⟩, ⟨.polynomial 72, [15, 62, 93], ⟨349, true, (458983/1000000)⟩⟩, ⟨.polynomial 93, [40, 94, 34], ⟨469, true, (87483/200000)⟩⟩, ⟨.polynomial 94, [113, 111, 15, 49, 86], ⟨15, true, (52967/500000)⟩⟩, ⟨.polynomial 7, [110, 12, 14, 73, 80], ⟨234, true, (13891/125000)⟩⟩]
def state36 : List Endpoint := [⟨234, true, (13891/125000)⟩, ⟨15, true, (52967/500000)⟩, ⟨469, true, (87483/200000)⟩, ⟨349, true, (458983/1000000)⟩, ⟨345, true, (174409/500000)⟩, ⟨289, true, (9131/20000)⟩, ⟨679, false, (335963/1000000)⟩, ⟨279, true, (83759/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 95, [22, 108, 15, 24, 20], ⟨236, true, (96729/1000000)⟩⟩, ⟨.polynomial 73, [72, 109, 14, 25, 21], ⟨246, true, (89959/500000)⟩⟩, ⟨.polynomial 74, [26, 7, 110, 23, 22], ⟨268, true, (126011/1000000)⟩⟩, ⟨.polynomial 9, [118, 109, 19, 7, 95], ⟨358, true, (4233/20000)⟩⟩, ⟨.polynomial 75, [20, 7, 66, 110, 96], ⟨389, true, (124111/500000)⟩⟩, ⟨.polynomial 77, [23, 103, 70, 111, 81], ⟨48, true, (66833/500000)⟩⟩, ⟨.polynomial 78, [6, 79, 19, 112, 85], ⟨248, true, (9617/100000)⟩⟩, ⟨.polynomial 12, [0, 107, 20, 108, 91], ⟨489, true, (27277/250000)⟩⟩]
def state37 : List Endpoint := [⟨489, true, (27277/250000)⟩, ⟨248, true, (9617/100000)⟩, ⟨48, true, (66833/500000)⟩, ⟨389, true, (124111/500000)⟩, ⟨358, true, (4233/20000)⟩, ⟨268, true, (126011/1000000)⟩, ⟨246, true, (89959/500000)⟩, ⟨236, true, (96729/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 96, [22, 106, 1, 107, 20], ⟨148, true, (144833/1000000)⟩⟩, ⟨.polynomial 15, [116, 106, 12, 108, 86], ⟨347, true, (81583/500000)⟩⟩, ⟨.polynomial 19, [27, 62, 123, 117, 64], ⟨14, true, (114697/500000)⟩⟩, ⟨.polynomial 79, [121, 13, 119, 49, 45], ⟨569, true, (206331/1000000)⟩⟩, ⟨.polynomial 110, [36, 61, 120, 54, 18], ⟨126, true, (24687/250000)⟩⟩, ⟨.polynomial 111, [41, 62, 116, 15, 40], ⟨369, true, (75083/500000)⟩⟩, ⟨.polynomial 97, [23, 112, 35, 113, 26], ⟨178, true, (143833/1000000)⟩⟩, ⟨.polynomial 21, [24, 112, 22, 114, 90], ⟨247, true, (28017/125000)⟩⟩]
def state38 : List Endpoint := [⟨247, true, (28017/125000)⟩, ⟨178, true, (143833/1000000)⟩, ⟨369, true, (75083/500000)⟩, ⟨126, true, (24687/250000)⟩, ⟨569, true, (206331/1000000)⟩, ⟨14, true, (114697/500000)⟩, ⟨347, true, (81583/500000)⟩, ⟨148, true, (144833/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨247, true, (28017/125000)⟩, ⟨178, true, (143833/1000000)⟩, ⟨369, true, (75083/500000)⟩, ⟨126, true, (24687/250000)⟩, ⟨569, true, (206331/1000000)⟩, ⟨14, true, (114697/500000)⟩, ⟨347, true, (81583/500000)⟩, ⟨148, true, (144833/1000000)⟩, ⟨489, true, (27277/250000)⟩, ⟨248, true, (9617/100000)⟩, ⟨48, true, (66833/500000)⟩, ⟨389, true, (124111/500000)⟩, ⟨358, true, (4233/20000)⟩, ⟨268, true, (126011/1000000)⟩, ⟨246, true, (89959/500000)⟩, ⟨236, true, (96729/1000000)⟩, ⟨234, true, (13891/125000)⟩, ⟨15, true, (52967/500000)⟩, ⟨469, true, (87483/200000)⟩, ⟨349, true, (458983/1000000)⟩, ⟨345, true, (174409/500000)⟩, ⟨289, true, (9131/20000)⟩, ⟨279, true, (83759/200000)⟩, ⟨128, true, (354159/1000000)⟩, ⟨127, true, (382077/1000000)⟩, ⟨259, true, (381909/1000000)⟩, ⟨125, true, (368841/1000000)⟩, ⟨247, false, (376491/1000000)⟩, ⟨249, true, (713343/1000000)⟩, ⟨239, true, (16417/50000)⟩, ⟨38, true, (344597/1000000)⟩, ⟨13, true, (76587/250000)⟩, ⟨279, false, (536169/1000000)⟩, ⟨278, true, (100101/500000)⟩, ⟨237, true, (89589/500000)⟩, ⟨267, true, (53603/500000)⟩, ⟨17, true, (156669/1000000)⟩, ⟨469, false, (9277/15625)⟩, ⟨146, false, (9191/20000)⟩, ⟨47, false, (65019/200000)⟩, ⟨16, true, (30087/250000)⟩, ⟨689, true, (246959/1000000)⟩, ⟨137, false, (272587/500000)⟩, ⟨568, true, (227121/1000000)⟩, ⟨167, true, (181871/1000000)⟩, ⟨146, true, (221363/1000000)⟩, ⟨368, true, (158597/1000000)⟩, ⟨135, false, (653121/1000000)⟩, ⟨134, false, (85643/125000)⟩, ⟨29, true, (18733/125000)⟩, ⟨149, true, (37017/100000)⟩, ⟨145, true, (39357/125000)⟩, ⟨39, true, (48987/125000)⟩, ⟨257, true, (12893/100000)⟩, ⟨46, true, (108271/1000000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨349, false, (40665780303/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 36, 37, 38, 40, 41, 42, 43, 48, 51, 52, 55, 57, 58, 60, 61, 62, 63, 66, 68, 69, 78, 80, 84, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 21, [24, 76, 22, 78, 27], ⟨179, true, (197829/1000000)⟩⟩, ⟨.polynomial 21, [28, 56, 23, 79, 25], ⟨479, false, (225507/1000000)⟩⟩, ⟨.polynomial 23, [51, 52, 93, 30, 68], ⟨129, true, (29231/200000)⟩⟩, ⟨.polynomial 98, [55, 53, 94, 22, 69], ⟨139, true, (225267/1000000)⟩⟩, ⟨.polynomial 80, [24, 44, 55, 96, 88, 58, 52], ⟨56, true, (174491/1000000)⟩⟩, ⟨.polynomial 81, [25, 95, 85, 97, 90, 0, 62], ⟨46, true, (109331/1000000)⟩⟩, ⟨.polynomial 99, [56, 98, 2, 0, 25, 46, 54], ⟨69, true, (83407/500000)⟩⟩, ⟨.polynomial 112, [27, 30, 58, 96, 91, 16, 55], ⟨258, true, (5713/20000)⟩⟩]
def state39 : List Endpoint := [⟨258, true, (5713/20000)⟩, ⟨69, true, (83407/500000)⟩, ⟨46, true, (109331/1000000)⟩, ⟨56, true, (174491/1000000)⟩, ⟨139, true, (225267/1000000)⟩, ⟨129, true, (29231/200000)⟩, ⟨479, false, (225507/1000000)⟩, ⟨179, true, (197829/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 38, [87, 42, 33, 14, 36, 91, 71], ⟨379, true, (210607/1000000)⟩⟩, ⟨.polynomial 84, [102, 16, 21, 14, 39, 60, 57], ⟨58, true, (333179/1000000)⟩⟩, ⟨.polynomial 113, [105, 28, 7, 4, 101, 24, 48], ⟨29, true, (79851/500000)⟩⟩, ⟨.polynomial 39, [104, 89, 28, 17, 42, 92, 58], ⟨47, true, (140113/1000000)⟩⟩, ⟨.polynomial 114, [43, 88, 103, 18, 64, 90, 51], ⟨139, true, (246423/1000000)⟩⟩, ⟨.polynomial 100, [39, 90, 36, 94, 5, 91, 40], ⟨158, true, (124577/500000)⟩⟩, ⟨.polynomial 85, [37, 90, 35, 92, 11, 91, 41], ⟨189, true, (118181/500000)⟩⟩, ⟨.polynomial 102, [41, 91, 39, 94, 68, 65, 76], ⟨157, true, (16797/125000)⟩⟩]
def state40 : List Endpoint := [⟨157, true, (16797/125000)⟩, ⟨189, true, (118181/500000)⟩, ⟨158, true, (124577/500000)⟩, ⟨139, true, (246423/1000000)⟩, ⟨47, true, (140113/1000000)⟩, ⟨29, true, (79851/500000)⟩, ⟨58, true, (333179/1000000)⟩, ⟨379, true, (210607/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 41, [32, 91, 44, 99, 45, 97, 74], ⟨257, true, (6591/50000)⟩⟩, ⟨.polynomial 43, [101, 107, 34, 63, 48, 60, 87], ⟨168, true, (9409/62500)⟩⟩, ⟨.polynomial 103, [112, 12, 32], ⟨24, true, (382249/1000000)⟩⟩, ⟨.polynomial 44, [111, 12, 21], ⟨39, true, (20499/50000)⟩⟩, ⟨.polynomial 104, [35, 23, 102], ⟨123, true, (288477/1000000)⟩⟩, ⟨.polynomial 47, [36, 108, 23], ⟨239, true, (67979/200000)⟩⟩, ⟨.polynomial 48, [22, 5, 103], ⟨245, true, (112239/250000)⟩⟩, ⟨.polynomial 115, [37, 26, 68], ⟨124, true, (500029/1000000)⟩⟩]
def state41 : List Endpoint := [⟨124, true, (500029/1000000)⟩, ⟨245, true, (112239/250000)⟩, ⟨239, true, (67979/200000)⟩, ⟨123, true, (288477/1000000)⟩, ⟨39, true, (20499/50000)⟩, ⟨24, true, (382249/1000000)⟩, ⟨168, true, (9409/62500)⟩, ⟨257, true, (6591/50000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 49, [85, 46, 100], ⟨247, false, (36307/100000)⟩⟩, ⟨.polynomial 49, [25, 47, 101], ⟨249, true, (735931/1000000)⟩⟩, ⟨.polynomial 50, [114, 113, 30], ⟨259, true, (392331/1000000)⟩⟩, ⟨.polynomial 51, [30, 62, 71], ⟨127, true, (15513/40000)⟩⟩, ⟨.polynomial 52, [31, 41, 10], ⟨128, true, (375303/1000000)⟩⟩, ⟨.polynomial 54, [42, 116, 70], ⟨289, true, (46597/100000)⟩⟩, ⟨.polynomial 55, [36, 113, 111], ⟨345, true, (174583/500000)⟩⟩, ⟨.polynomial 56, [37, 22, 107], ⟨349, true, (466773/1000000)⟩⟩]
def state42 : List Endpoint := [⟨349, true, (466773/1000000)⟩, ⟨345, true, (174583/500000)⟩, ⟨289, true, (46597/100000)⟩, ⟨128, true, (375303/1000000)⟩, ⟨127, true, (15513/40000)⟩, ⟨259, true, (392331/1000000)⟩, ⟨249, true, (735931/1000000)⟩, ⟨247, false, (36307/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 105, [74, 23, 87], ⟨139, false, (666869/1000000)⟩⟩, ⟨.polynomial 57, [114, 111, 17], ⟨145, true, (40047/125000)⟩⟩, ⟨.polynomial 58, [112, 110, 33], ⟨149, true, (383829/1000000)⟩⟩, ⟨.polynomial 59, [8, 108], ⟨59, true, (68949/500000)⟩⟩, ⟨.polynomial 106, [1, 73], ⟨169, true, (80531/500000)⟩⟩, ⟨.polynomial 107, [71, 12], ⟨234, true, (57793/500000)⟩⟩, ⟨.polynomial 61, [4], ⟨134, false, (84953/125000)⟩⟩, ⟨.polynomial 62, [8], ⟨135, false, (325417/500000)⟩⟩]
def state43 : List Endpoint := [⟨135, false, (325417/500000)⟩, ⟨134, false, (84953/125000)⟩, ⟨234, true, (57793/500000)⟩, ⟨169, true, (80531/500000)⟩, ⟨59, true, (68949/500000)⟩, ⟨149, true, (383829/1000000)⟩, ⟨145, true, (40047/125000)⟩, ⟨139, false, (666869/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨135, false, (325417/500000)⟩, ⟨134, false, (84953/125000)⟩, ⟨234, true, (57793/500000)⟩, ⟨169, true, (80531/500000)⟩, ⟨59, true, (68949/500000)⟩, ⟨149, true, (383829/1000000)⟩, ⟨145, true, (40047/125000)⟩, ⟨139, false, (666869/1000000)⟩, ⟨349, true, (466773/1000000)⟩, ⟨345, true, (174583/500000)⟩, ⟨289, true, (46597/100000)⟩, ⟨128, true, (375303/1000000)⟩, ⟨127, true, (15513/40000)⟩, ⟨259, true, (392331/1000000)⟩, ⟨249, true, (735931/1000000)⟩, ⟨124, true, (500029/1000000)⟩, ⟨245, true, (112239/250000)⟩, ⟨239, true, (67979/200000)⟩, ⟨123, true, (288477/1000000)⟩, ⟨39, true, (20499/50000)⟩, ⟨24, true, (382249/1000000)⟩, ⟨168, true, (9409/62500)⟩, ⟨257, true, (6591/50000)⟩, ⟨189, true, (118181/500000)⟩, ⟨158, true, (124577/500000)⟩, ⟨139, true, (246423/1000000)⟩, ⟨47, true, (140113/1000000)⟩, ⟨29, true, (79851/500000)⟩, ⟨58, true, (333179/1000000)⟩, ⟨379, true, (210607/1000000)⟩, ⟨69, true, (83407/500000)⟩, ⟨46, true, (109331/1000000)⟩, ⟨129, true, (29231/200000)⟩, ⟨479, false, (225507/1000000)⟩, ⟨179, true, (197829/1000000)⟩, ⟨247, true, (28017/125000)⟩, ⟨178, true, (143833/1000000)⟩, ⟨369, true, (75083/500000)⟩, ⟨126, true, (24687/250000)⟩, ⟨14, true, (114697/500000)⟩, ⟨347, true, (81583/500000)⟩, ⟨148, true, (144833/1000000)⟩, ⟨489, true, (27277/250000)⟩, ⟨248, true, (9617/100000)⟩, ⟨48, true, (66833/500000)⟩, ⟨389, true, (124111/500000)⟩, ⟨358, true, (4233/20000)⟩, ⟨268, true, (126011/1000000)⟩, ⟨246, true, (89959/500000)⟩, ⟨236, true, (96729/1000000)⟩, ⟨15, true, (52967/500000)⟩, ⟨279, true, (83759/200000)⟩, ⟨38, true, (344597/1000000)⟩, ⟨13, true, (76587/250000)⟩, ⟨279, false, (536169/1000000)⟩, ⟨278, true, (100101/500000)⟩, ⟨237, true, (89589/500000)⟩, ⟨267, true, (53603/500000)⟩, ⟨17, true, (156669/1000000)⟩, ⟨16, true, (30087/250000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨349, false, (40665780303/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 62, 70, 71, 72, 73, 74, 75, 76, 80, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [78, 48, 31, 98, 52, 93, 89], ⟨368, true, (163061/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 48, 95, 99, 40, 16, 42], ⟨146, true, (232079/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [79, 49, 96, 100, 28, 37, 83], ⟨467, true, (12921/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [80, 50, 97, 101, 61, 15, 39], ⟨167, true, (192377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [78, 90, 63, 100, 48, 93, 45], ⟨468, true, (26657/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [79, 91, 64, 101, 33, 51, 29], ⟨568, true, (235081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [79, 5, 100, 102, 56, 94, 30], ⟨156, true, (187427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [77, 93, 45, 56, 23, 16, 13], ⟨456, true, (13753/40000)⟩⟩]
def state44 : List Endpoint := [⟨456, true, (13753/40000)⟩, ⟨156, true, (187427/1000000)⟩, ⟨568, true, (235081/1000000)⟩, ⟨468, true, (26657/250000)⟩, ⟨167, true, (192377/1000000)⟩, ⟨467, true, (12921/100000)⟩, ⟨146, true, (232079/1000000)⟩, ⟨368, true, (163061/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [78, 94, 46, 57, 22, 16, 13], ⟨469, true, (112171/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 95, 47, 58, 60, 38, 43], ⟨679, true, (46477/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [80, 96, 48, 59, 20, 55, 33], ⟨689, true, (17003/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [80, 48, 102, 60, 110, 64, 106], ⟨16, true, (60199/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [80, 97, 34, 47, 30, 13, 12], ⟨137, false, (539789/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [79, 4, 104, 61, 79], ⟨246, false, (333181/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [80, 5, 105, 62, 27, 97], ⟨569, true, (211097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [81, 95, 66, 50, 35, 86], ⟨47, false, (305257/1000000)⟩⟩]
def state45 : List Endpoint := [⟨47, false, (305257/1000000)⟩, ⟨569, true, (211097/1000000)⟩, ⟨246, false, (333181/1000000)⟩, ⟨137, false, (539789/1000000)⟩, ⟨16, true, (60199/500000)⟩, ⟨689, true, (17003/62500)⟩, ⟨679, true, (46477/200000)⟩, ⟨469, true, (112171/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [82, 96, 67, 51, 48, 21], ⟨179, true, (99637/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [71, 7, 108, 74, 73, 34], ⟨236, true, (619/6250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [72, 8, 109, 75, 53, 32], ⟨246, true, (7441/40000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [73, 9, 110, 76, 74, 29], ⟨268, true, (25579/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [74, 10, 111, 77, 22, 60, 28], ⟨346, true, (97029/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [75, 11, 112, 78, 88, 103, 26], ⟨146, false, (225759/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [76, 12, 113, 79, 88, 55], ⟨469, false, (117461/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [87, 108, 110, 63, 76, 62, 73], ⟨17, true, (40131/250000)⟩⟩]
def state46 : List Endpoint := [⟨17, true, (40131/250000)⟩, ⟨469, false, (117461/200000)⟩, ⟨146, false, (225759/500000)⟩, ⟨346, true, (97029/500000)⟩, ⟨268, true, (25579/200000)⟩, ⟨246, true, (7441/40000)⟩, ⟨236, true, (619/6250)⟩, ⟨179, true, (99637/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨17, true, (40131/250000)⟩, ⟨469, false, (117461/200000)⟩, ⟨146, false, (225759/500000)⟩, ⟨346, true, (97029/500000)⟩, ⟨268, true, (25579/200000)⟩, ⟨246, true, (7441/40000)⟩, ⟨236, true, (619/6250)⟩, ⟨179, true, (99637/500000)⟩, ⟨47, false, (305257/1000000)⟩, ⟨569, true, (211097/1000000)⟩, ⟨246, false, (333181/1000000)⟩, ⟨137, false, (539789/1000000)⟩, ⟨16, true, (60199/500000)⟩, ⟨689, true, (17003/62500)⟩, ⟨679, true, (46477/200000)⟩, ⟨456, true, (13753/40000)⟩, ⟨156, true, (187427/1000000)⟩, ⟨568, true, (235081/1000000)⟩, ⟨468, true, (26657/250000)⟩, ⟨167, true, (192377/1000000)⟩, ⟨467, true, (12921/100000)⟩, ⟨146, true, (232079/1000000)⟩, ⟨368, true, (163061/1000000)⟩, ⟨135, false, (325417/500000)⟩, ⟨134, false, (84953/125000)⟩, ⟨234, true, (57793/500000)⟩, ⟨169, true, (80531/500000)⟩, ⟨59, true, (68949/500000)⟩, ⟨145, true, (40047/125000)⟩, ⟨139, false, (666869/1000000)⟩, ⟨349, true, (466773/1000000)⟩, ⟨289, true, (46597/100000)⟩, ⟨128, true, (375303/1000000)⟩, ⟨259, true, (392331/1000000)⟩, ⟨249, true, (735931/1000000)⟩, ⟨245, true, (112239/250000)⟩, ⟨239, true, (67979/200000)⟩, ⟨123, true, (288477/1000000)⟩, ⟨39, true, (20499/50000)⟩, ⟨168, true, (9409/62500)⟩, ⟨139, true, (246423/1000000)⟩, ⟨47, true, (140113/1000000)⟩, ⟨29, true, (79851/500000)⟩, ⟨379, true, (210607/1000000)⟩, ⟨69, true, (83407/500000)⟩, ⟨46, true, (109331/1000000)⟩, ⟨129, true, (29231/200000)⟩, ⟨247, true, (28017/125000)⟩, ⟨369, true, (75083/500000)⟩, ⟨126, true, (24687/250000)⟩, ⟨347, true, (81583/500000)⟩, ⟨489, true, (27277/250000)⟩, ⟨248, true, (9617/100000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨349, false, (40665780303/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 35, 37, 38, 40, 41, 42, 43, 45, 49, 50, 51, 53, 54, 55, 56, 59, 61, 62, 64, 66, 67, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [57, 77, 79, 50, 6, 5, 84], ⟨267, true, (54849/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [58, 78, 80, 51, 37, 35, 34], ⟨279, true, (105539/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [56, 9, 74, 76, 27, 39, 38], ⟨237, true, (23357/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [57, 10, 75, 77, 55, 35, 34], ⟨278, true, (212609/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [58, 11, 76, 78, 63, 50], ⟨279, false, (534683/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [59, 12, 77, 79, 87, 35], ⟨347, true, (41141/250000)⟩⟩, ⟨.polynomial 116, [96, 51, 11], ⟨24, true, (97089/250000)⟩⟩, ⟨.polynomial 65, [95, 52, 10], ⟨34, true, (396389/1000000)⟩⟩]
def state47 : List Endpoint := [⟨34, true, (396389/1000000)⟩, ⟨24, true, (97089/250000)⟩, ⟨347, true, (41141/250000)⟩, ⟨279, false, (534683/1000000)⟩, ⟨278, true, (212609/1000000)⟩, ⟨237, true, (23357/125000)⟩, ⟨279, true, (105539/250000)⟩, ⟨267, true, (54849/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 66, [96, 20, 86], ⟨13, true, (153199/500000)⟩⟩, ⟨.polynomial 68, [97, 95, 31], ⟨38, true, (349061/1000000)⟩⟩, ⟨.polynomial 108, [16, 93, 58], ⟨239, true, (171103/500000)⟩⟩, ⟨.polynomial 109, [16, 60, 32], ⟨124, true, (129213/250000)⟩⟩, ⟨.polynomial 0, [59, 10, 84], ⟨249, true, (184823/250000)⟩⟩, ⟨.polynomial 0, [72, 11, 85], ⟨247, false, (359709/1000000)⟩⟩, ⟨.polynomial 89, [98, 63, 30], ⟨125, true, (15167/40000)⟩⟩, ⟨.polynomial 70, [99, 98, 24], ⟨259, true, (397097/1000000)⟩⟩]
def state48 : List Endpoint := [⟨259, true, (397097/1000000)⟩, ⟨125, true, (15167/40000)⟩, ⟨247, false, (359709/1000000)⟩, ⟨249, true, (184823/250000)⟩, ⟨124, true, (129213/250000)⟩, ⟨239, true, (171103/500000)⟩, ⟨38, true, (349061/1000000)⟩, ⟨13, true, (153199/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 71, [65, 15, 35], ⟨127, true, (400823/1000000)⟩⟩, ⟨.polynomial 90, [66, 21, 56], ⟨128, true, (377187/1000000)⟩⟩, ⟨.polynomial 91, [17, 101, 32], ⟨279, true, (435083/1000000)⟩⟩, ⟨.polynomial 91, [14, 18, 102], ⟨679, false, (66397/200000)⟩⟩, ⟨.polynomial 92, [24, 103, 33], ⟨289, true, (492943/1000000)⟩⟩, ⟨.polynomial 1, [15, 100, 98], ⟨345, true, (87641/250000)⟩⟩, ⟨.polynomial 72, [16, 65, 94], ⟨349, true, (468171/1000000)⟩⟩, ⟨.polynomial 3, [97, 95, 30], ⟨149, true, (192637/500000)⟩⟩]
def state49 : List Endpoint := [⟨149, true, (192637/500000)⟩, ⟨349, true, (468171/1000000)⟩, ⟨345, true, (87641/250000)⟩, ⟨289, true, (492943/1000000)⟩, ⟨679, false, (66397/200000)⟩, ⟨279, true, (435083/1000000)⟩, ⟨128, true, (377187/1000000)⟩, ⟨127, true, (400823/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 93, [44, 96, 38], ⟨469, true, (90919/200000)⟩⟩, ⟨.polynomial 94, [114, 112, 16, 52, 90], ⟨15, true, (108071/1000000)⟩⟩, ⟨.polynomial 117, [51, 10, 15, 61, 85], ⟨235, true, (114037/500000)⟩⟩, ⟨.polynomial 7, [112, 14, 16, 79, 85], ⟨234, true, (23241/200000)⟩⟩, ⟨.polynomial 95, [25, 111, 17, 27, 23], ⟨236, true, (102709/1000000)⟩⟩, ⟨.polynomial 73, [76, 112, 16, 28, 24], ⟨246, true, (190661/1000000)⟩⟩, ⟨.polynomial 74, [29, 9, 113, 26, 25], ⟨268, true, (69057/500000)⟩⟩, ⟨.polynomial 75, [21, 8, 69, 112, 99], ⟨389, true, (257071/1000000)⟩⟩]
def state50 : List Endpoint := [⟨389, true, (257071/1000000)⟩, ⟨268, true, (69057/500000)⟩, ⟨246, true, (190661/1000000)⟩, ⟨236, true, (102709/1000000)⟩, ⟨234, true, (23241/200000)⟩, ⟨235, true, (114037/500000)⟩, ⟨15, true, (108071/1000000)⟩, ⟨469, true, (90919/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 118, [25, 105, 73, 84, 18], ⟨48, true, (68933/500000)⟩⟩, ⟨.polynomial 78, [5, 84, 20, 114, 89], ⟨248, true, (25031/250000)⟩⟩, ⟨.polynomial 12, [0, 109, 21, 110, 95], ⟨489, true, (56569/500000)⟩⟩, ⟨.polynomial 96, [23, 108, 1, 109, 21], ⟨148, true, (79757/500000)⟩⟩, ⟨.polynomial 15, [118, 108, 13, 110, 90], ⟨347, true, (82407/500000)⟩⟩, ⟨.polynomial 19, [28, 13, 124, 119, 66], ⟨14, true, (239823/1000000)⟩⟩, ⟨.polynomial 79, [122, 13, 121, 53, 48], ⟨569, true, (222861/1000000)⟩⟩, ⟨.polynomial 110, [38, 65, 122, 58, 19], ⟨126, true, (10711/100000)⟩⟩]
def state51 : List Endpoint := [⟨126, true, (10711/100000)⟩, ⟨569, true, (222861/1000000)⟩, ⟨14, true, (239823/1000000)⟩, ⟨347, true, (82407/500000)⟩, ⟨148, true, (79757/500000)⟩, ⟨489, true, (56569/500000)⟩, ⟨248, true, (25031/250000)⟩, ⟨48, true, (68933/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨126, true, (10711/100000)⟩, ⟨569, true, (222861/1000000)⟩, ⟨14, true, (239823/1000000)⟩, ⟨347, true, (82407/500000)⟩, ⟨148, true, (79757/500000)⟩, ⟨489, true, (56569/500000)⟩, ⟨248, true, (25031/250000)⟩, ⟨48, true, (68933/500000)⟩, ⟨389, true, (257071/1000000)⟩, ⟨268, true, (69057/500000)⟩, ⟨246, true, (190661/1000000)⟩, ⟨236, true, (102709/1000000)⟩, ⟨234, true, (23241/200000)⟩, ⟨235, true, (114037/500000)⟩, ⟨15, true, (108071/1000000)⟩, ⟨469, true, (90919/200000)⟩, ⟨149, true, (192637/500000)⟩, ⟨349, true, (468171/1000000)⟩, ⟨345, true, (87641/250000)⟩, ⟨289, true, (492943/1000000)⟩, ⟨279, true, (435083/1000000)⟩, ⟨128, true, (377187/1000000)⟩, ⟨127, true, (400823/1000000)⟩, ⟨259, true, (397097/1000000)⟩, ⟨125, true, (15167/40000)⟩, ⟨247, false, (359709/1000000)⟩, ⟨249, true, (184823/250000)⟩, ⟨239, true, (171103/500000)⟩, ⟨38, true, (349061/1000000)⟩, ⟨13, true, (153199/500000)⟩, ⟨34, true, (396389/1000000)⟩, ⟨279, false, (534683/1000000)⟩, ⟨278, true, (212609/1000000)⟩, ⟨237, true, (23357/125000)⟩, ⟨267, true, (54849/500000)⟩, ⟨17, true, (40131/250000)⟩, ⟨469, false, (117461/200000)⟩, ⟨146, false, (225759/500000)⟩, ⟨346, true, (97029/500000)⟩, ⟨47, false, (305257/1000000)⟩, ⟨137, false, (539789/1000000)⟩, ⟨16, true, (60199/500000)⟩, ⟨689, true, (17003/62500)⟩, ⟨568, true, (235081/1000000)⟩, ⟨468, true, (26657/250000)⟩, ⟨167, true, (192377/1000000)⟩, ⟨146, true, (232079/1000000)⟩, ⟨368, true, (163061/1000000)⟩, ⟨135, false, (325417/500000)⟩, ⟨134, false, (84953/125000)⟩, ⟨169, true, (80531/500000)⟩, ⟨145, true, (40047/125000)⟩, ⟨39, true, (20499/50000)⟩, ⟨139, true, (246423/1000000)⟩, ⟨29, true, (79851/500000)⟩, ⟨69, true, (83407/500000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨349, false, (40665780303/50000000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 35, 36, 37, 39, 40, 41, 42, 43, 48, 51, 52, 53, 57, 58, 59, 61, 62, 63, 64, 66, 68, 78, 80, 82, 84, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 111, [38, 50, 80, 15, 37], ⟨369, true, (20357/125000)⟩⟩, ⟨.polynomial 97, [23, 76, 33, 77, 26], ⟨178, true, (79299/500000)⟩⟩, ⟨.polynomial 21, [24, 76, 22, 78, 58], ⟨247, true, (233941/1000000)⟩⟩, ⟨.polynomial 21, [25, 77, 23, 79, 28], ⟨179, true, (216117/1000000)⟩⟩, ⟨.polynomial 21, [29, 60, 24, 80, 26], ⟨479, false, (49317/250000)⟩⟩, ⟨.polynomial 23, [59, 21, 94, 31, 72], ⟨129, true, (78157/500000)⟩⟩, ⟨.polynomial 26, [12, 61, 11, 98, 32, 94, 67], ⟨46, true, (54853/500000)⟩⟩, ⟨.polynomial 80, [25, 48, 58, 97, 89, 0, 56], ⟨56, true, (8897/50000)⟩⟩]
def state52 : List Endpoint := [⟨56, true, (8897/50000)⟩, ⟨46, true, (54853/500000)⟩, ⟨129, true, (78157/500000)⟩, ⟨479, false, (49317/250000)⟩, ⟨179, true, (216117/1000000)⟩, ⟨247, true, (233941/1000000)⟩, ⟨178, true, (79299/500000)⟩, ⟨369, true, (20357/125000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 81, [26, 96, 86, 98, 91, 0, 66], ⟨46, true, (110253/1000000)⟩⟩, ⟨.polynomial 99, [25, 99, 62, 0, 26, 50, 58], ⟨69, true, (35127/200000)⟩⟩, ⟨.polynomial 119, [54, 64, 98, 36, 17, 95, 71], ⟨46, true, (28177/250000)⟩⟩, ⟨.polynomial 38, [88, 44, 34, 14, 37, 92, 75], ⟨379, true, (219679/1000000)⟩⟩, ⟨.polynomial 113, [105, 27, 6, 1, 101, 22, 49], ⟨29, true, (171923/1000000)⟩⟩, ⟨.polynomial 39, [104, 89, 27, 16, 42, 92, 61], ⟨47, true, (70711/500000)⟩⟩, ⟨.polynomial 114, [43, 88, 103, 17, 66, 90, 53], ⟨139, true, (53693/200000)⟩⟩, ⟨.polynomial 85, [36, 89, 34, 91, 9, 90, 40], ⟨189, true, (265379/1000000)⟩⟩]
def state53 : List Endpoint := [⟨189, true, (265379/1000000)⟩, ⟨139, true, (53693/200000)⟩, ⟨47, true, (70711/500000)⟩, ⟨29, true, (171923/1000000)⟩, ⟨379, true, (219679/1000000)⟩, ⟨46, true, (28177/250000)⟩, ⟨69, true, (35127/200000)⟩, ⟨46, true, (110253/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 120, [29, 90, 97, 42, 49, 93, 75], ⟨257, true, (131981/1000000)⟩⟩, ⟨.polynomial 102, [41, 91, 39, 94, 0, 33, 79], ⟨157, true, (141037/1000000)⟩⟩, ⟨.polynomial 121, [48, 0, 20, 99, 47, 97, 67], ⟨57, true, (39251/250000)⟩⟩, ⟨.polynomial 41, [31, 92, 45, 100, 46, 98, 78], ⟨257, true, (136953/1000000)⟩⟩, ⟨.polynomial 43, [102, 108, 34, 67, 49, 63, 89], ⟨168, true, (38599/250000)⟩⟩, ⟨.polynomial 103, [113, 10, 31], ⟨24, true, (396369/1000000)⟩⟩, ⟨.polynomial 44, [112, 12, 21], ⟨39, true, (431491/1000000)⟩⟩, ⟨.polynomial 104, [34, 23, 103], ⟨123, true, (302819/1000000)⟩⟩]
def state54 : List Endpoint := [⟨123, true, (302819/1000000)⟩, ⟨39, true, (431491/1000000)⟩, ⟨24, true, (396369/1000000)⟩, ⟨168, true, (38599/250000)⟩, ⟨257, true, (136953/1000000)⟩, ⟨57, true, (39251/250000)⟩, ⟨157, true, (141037/1000000)⟩, ⟨257, true, (131981/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨123, true, (302819/1000000)⟩, ⟨39, true, (431491/1000000)⟩, ⟨24, true, (396369/1000000)⟩, ⟨168, true, (38599/250000)⟩, ⟨257, true, (136953/1000000)⟩, ⟨57, true, (39251/250000)⟩, ⟨157, true, (141037/1000000)⟩, ⟨189, true, (265379/1000000)⟩, ⟨139, true, (53693/200000)⟩, ⟨47, true, (70711/500000)⟩, ⟨29, true, (171923/1000000)⟩, ⟨379, true, (219679/1000000)⟩, ⟨46, true, (28177/250000)⟩, ⟨69, true, (35127/200000)⟩, ⟨129, true, (78157/500000)⟩, ⟨479, false, (49317/250000)⟩, ⟨179, true, (216117/1000000)⟩, ⟨247, true, (233941/1000000)⟩, ⟨178, true, (79299/500000)⟩, ⟨369, true, (20357/125000)⟩, ⟨126, true, (10711/100000)⟩, ⟨569, true, (222861/1000000)⟩, ⟨14, true, (239823/1000000)⟩, ⟨347, true, (82407/500000)⟩, ⟨148, true, (79757/500000)⟩, ⟨248, true, (25031/250000)⟩, ⟨48, true, (68933/500000)⟩, ⟨389, true, (257071/1000000)⟩, ⟨268, true, (69057/500000)⟩, ⟨246, true, (190661/1000000)⟩, ⟨236, true, (102709/1000000)⟩, ⟨279, true, (435083/1000000)⟩, ⟨38, true, (349061/1000000)⟩, ⟨13, true, (153199/500000)⟩, ⟨279, false, (534683/1000000)⟩, ⟨278, true, (212609/1000000)⟩, ⟨237, true, (23357/125000)⟩, ⟨267, true, (54849/500000)⟩, ⟨17, true, (40131/250000)⟩, ⟨469, false, (117461/200000)⟩, ⟨137, false, (539789/1000000)⟩, ⟨16, true, (60199/500000)⟩, ⟨689, true, (17003/62500)⟩, ⟨167, true, (192377/1000000)⟩, ⟨146, true, (232079/1000000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨24, false, (32305247539/50000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 44, 52, 53, 55, 56, 57, 58, 59, 60, 64, 65, 66, 69, 70, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 47, [30, 70, 19], ⟨239, true, (71713/200000)⟩⟩, ⟨.polynomial 48, [18, 5, 66], ⟨245, true, (231947/500000)⟩⟩, ⟨.polynomial 115, [31, 22, 46], ⟨124, true, (10597/20000)⟩⟩, ⟨.polynomial 49, [52, 34, 63], ⟨247, false, (173391/500000)⟩⟩, ⟨.polynomial 49, [21, 35, 64], ⟨249, true, (95253/125000)⟩⟩, ⟨.polynomial 50, [76, 75, 26], ⟨259, true, (408861/1000000)⟩⟩, ⟨.polynomial 51, [26, 43, 49], ⟨127, true, (81837/200000)⟩⟩, ⟨.polynomial 52, [27, 35, 10], ⟨128, true, (19981/50000)⟩⟩]
def state55 : List Endpoint := [⟨128, true, (19981/50000)⟩, ⟨127, true, (81837/200000)⟩, ⟨259, true, (408861/1000000)⟩, ⟨249, true, (95253/125000)⟩, ⟨247, false, (173391/500000)⟩, ⟨124, true, (10597/20000)⟩, ⟨245, true, (231947/500000)⟩, ⟨239, true, (71713/200000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 54, [36, 78, 50], ⟨289, true, (251581/500000)⟩⟩, ⟨.polynomial 55, [32, 76, 74], ⟨345, true, (175407/500000)⟩⟩, ⟨.polynomial 56, [33, 21, 70], ⟨349, true, (477493/1000000)⟩⟩, ⟨.polynomial 105, [51, 22, 56], ⟨139, false, (163103/250000)⟩⟩, ⟨.polynomial 57, [77, 74, 18], ⟨145, true, (327037/1000000)⟩⟩, ⟨.polynomial 58, [75, 73, 29], ⟨149, true, (402117/1000000)⟩⟩, ⟨.polynomial 106, [0, 53], ⟨169, true, (171261/1000000)⟩⟩, ⟨.polynomial 107, [51, 11], ⟨234, true, (61757/500000)⟩⟩]
def state56 : List Endpoint := [⟨234, true, (61757/500000)⟩, ⟨169, true, (171261/1000000)⟩, ⟨149, true, (402117/1000000)⟩, ⟨145, true, (327037/1000000)⟩, ⟨139, false, (163103/250000)⟩, ⟨349, true, (477493/1000000)⟩, ⟨345, true, (175407/500000)⟩, ⟨289, true, (251581/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 61, [3], ⟨134, false, (672963/1000000)⟩⟩, ⟨.polynomial 62, [7], ⟨135, false, (324593/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [77, 47, 30, 95, 50, 90, 86], ⟨368, true, (168561/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 47, 92, 96, 41, 16, 43], ⟨146, true, (250443/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [78, 48, 93, 97, 29, 37, 81], ⟨467, true, (13253/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [79, 49, 94, 98, 59, 14, 39], ⟨167, true, (51417/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [77, 88, 63, 97, 48, 90, 46], ⟨468, true, (10941/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [78, 89, 64, 98, 28, 90, 29], ⟨567, true, (109507/1000000)⟩⟩]
def state57 : List Endpoint := [⟨567, true, (109507/1000000)⟩, ⟨468, true, (10941/100000)⟩, ⟨167, true, (51417/250000)⟩, ⟨467, true, (13253/100000)⟩, ⟨146, true, (250443/1000000)⟩, ⟨368, true, (168561/1000000)⟩, ⟨135, false, (324593/500000)⟩, ⟨134, false, (672963/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [77, 90, 44, 54, 22, 14, 11], ⟨456, true, (87809/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [78, 91, 45, 55, 20, 14, 11], ⟨469, true, (467937/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 92, 46, 56, 57, 37, 42], ⟨679, true, (31123/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [80, 93, 47, 57, 18, 54, 34], ⟨689, true, (147341/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [80, 47, 98, 58, 106, 61, 102], ⟨16, true, (24081/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [80, 94, 33, 46, 29, 12, 11], ⟨137, false, (66673/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [79, 4, 100, 59, 79], ⟨246, false, (39241/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [80, 5, 101, 60, 25, 94], ⟨569, true, (57143/250000)⟩⟩]
def state58 : List Endpoint := [⟨569, true, (57143/250000)⟩, ⟨246, false, (39241/125000)⟩, ⟨137, false, (66673/125000)⟩, ⟨16, true, (24081/200000)⟩, ⟨689, true, (147341/500000)⟩, ⟨679, true, (31123/125000)⟩, ⟨469, true, (467937/1000000)⟩, ⟨456, true, (87809/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨569, true, (57143/250000)⟩, ⟨246, false, (39241/125000)⟩, ⟨137, false, (66673/125000)⟩, ⟨16, true, (24081/200000)⟩, ⟨689, true, (147341/500000)⟩, ⟨679, true, (31123/125000)⟩, ⟨456, true, (87809/250000)⟩, ⟨567, true, (109507/1000000)⟩, ⟨468, true, (10941/100000)⟩, ⟨167, true, (51417/250000)⟩, ⟨467, true, (13253/100000)⟩, ⟨146, true, (250443/1000000)⟩, ⟨368, true, (168561/1000000)⟩, ⟨134, false, (672963/1000000)⟩, ⟨234, true, (61757/500000)⟩, ⟨169, true, (171261/1000000)⟩, ⟨149, true, (402117/1000000)⟩, ⟨145, true, (327037/1000000)⟩, ⟨139, false, (163103/250000)⟩, ⟨349, true, (477493/1000000)⟩, ⟨289, true, (251581/500000)⟩, ⟨128, true, (19981/50000)⟩, ⟨259, true, (408861/1000000)⟩, ⟨249, true, (95253/125000)⟩, ⟨239, true, (71713/200000)⟩, ⟨123, true, (302819/1000000)⟩, ⟨39, true, (431491/1000000)⟩, ⟨24, true, (396369/1000000)⟩, ⟨168, true, (38599/250000)⟩, ⟨257, true, (136953/1000000)⟩, ⟨139, true, (53693/200000)⟩, ⟨47, true, (70711/500000)⟩, ⟨29, true, (171923/1000000)⟩, ⟨379, true, (219679/1000000)⟩, ⟨46, true, (28177/250000)⟩, ⟨69, true, (35127/200000)⟩, ⟨129, true, (78157/500000)⟩, ⟨479, false, (49317/250000)⟩, ⟨247, true, (233941/1000000)⟩, ⟨369, true, (20357/125000)⟩, ⟨126, true, (10711/100000)⟩, ⟨347, true, (82407/500000)⟩, ⟨148, true, (79757/500000)⟩, ⟨248, true, (25031/250000)⟩, ⟨279, true, (435083/1000000)⟩, ⟨279, false, (534683/1000000)⟩, ⟨278, true, (212609/1000000)⟩, ⟨237, true, (23357/125000)⟩, ⟨267, true, (54849/500000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 31, 32, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 52, 55, 56, 57, 63, 66, 67, 68, 69, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [53, 61, 44, 38, 27, 57], ⟨47, false, (144119/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [54, 62, 45, 39, 37, 17], ⟨179, true, (43319/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [47, 7, 73, 50, 49, 26], ⟨236, true, (21213/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [48, 8, 74, 51, 41, 26], ⟨246, true, (19703/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [49, 9, 75, 52, 50, 24], ⟨268, true, (140211/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [50, 10, 76, 53, 19, 46, 24], ⟨346, true, (203321/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [51, 11, 77, 54, 60, 69, 22], ⟨146, false, (6887/15625)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [52, 12, 78, 55, 60, 44], ⟨469, false, (144379/250000)⟩⟩]
def state59 : List Endpoint := [⟨469, false, (144379/250000)⟩, ⟨146, false, (6887/15625)⟩, ⟨346, true, (203321/1000000)⟩, ⟨268, true, (140211/1000000)⟩, ⟨246, true, (19703/100000)⟩, ⟨236, true, (21213/200000)⟩, ⟨179, true, (43319/200000)⟩, ⟨47, false, (144119/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [59, 74, 76, 49, 5, 4, 80], ⟨267, true, (112737/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [60, 75, 77, 50, 33, 32, 31], ⟨279, true, (220797/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [60, 8, 71, 73, 44, 13, 45], ⟨67, true, (6269/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [61, 9, 72, 74, 25, 36, 35], ⟨237, true, (98931/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [62, 10, 73, 75, 55, 33, 32], ⟨278, true, (226181/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [63, 11, 74, 76, 66, 49], ⟨279, false, (26643/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [64, 12, 75, 77, 84, 33], ⟨347, true, (166487/1000000)⟩⟩, ⟨.polynomial 116, [92, 49, 11], ⟨24, true, (201369/500000)⟩⟩]
def state60 : List Endpoint := [⟨24, true, (201369/500000)⟩, ⟨347, true, (166487/1000000)⟩, ⟨279, false, (26643/50000)⟩, ⟨278, true, (226181/1000000)⟩, ⟨237, true, (98931/500000)⟩, ⟨67, true, (6269/50000)⟩, ⟨279, true, (220797/500000)⟩, ⟨267, true, (112737/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 66, [91, 19, 83], ⟨13, true, (61281/200000)⟩⟩, ⟨.polynomial 68, [92, 90, 29], ⟨38, true, (354561/1000000)⟩⟩, ⟨.polynomial 108, [15, 89, 57], ⟨239, true, (361921/1000000)⟩⟩, ⟨.polynomial 109, [15, 59, 30], ⟨124, true, (554583/1000000)⟩⟩, ⟨.polynomial 0, [58, 10, 81], ⟨249, true, (153707/200000)⟩⟩, ⟨.polynomial 0, [74, 11, 82], ⟨247, false, (340271/1000000)⟩⟩, ⟨.polynomial 70, [94, 93, 22], ⟨259, true, (103643/250000)⟩⟩, ⟨.polynomial 71, [63, 14, 32], ⟨127, true, (85103/200000)⟩⟩]
def state61 : List Endpoint := [⟨127, true, (85103/200000)⟩, ⟨259, true, (103643/250000)⟩, ⟨247, false, (340271/1000000)⟩, ⟨249, true, (153707/200000)⟩, ⟨124, true, (554583/1000000)⟩, ⟨239, true, (361921/1000000)⟩, ⟨38, true, (354561/1000000)⟩, ⟨13, true, (61281/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 90, [64, 19, 52], ⟨128, true, (401717/1000000)⟩⟩, ⟨.polynomial 91, [16, 96, 30], ⟨279, true, (454721/1000000)⟩⟩, ⟨.polynomial 91, [12, 17, 97], ⟨679, false, (327123/1000000)⟩⟩, ⟨.polynomial 92, [22, 98, 31], ⟨289, true, (527893/1000000)⟩⟩, ⟨.polynomial 1, [13, 96, 94], ⟨345, true, (352487/1000000)⟩⟩, ⟨.polynomial 72, [14, 62, 90], ⟨349, true, (239583/500000)⟩⟩, ⟨.polynomial 3, [93, 91, 28], ⟨149, true, (80519/200000)⟩⟩, ⟨.polynomial 93, [41, 92, 36], ⟨469, true, (237257/500000)⟩⟩]
def state62 : List Endpoint := [⟨469, true, (237257/500000)⟩, ⟨149, true, (80519/200000)⟩, ⟨349, true, (239583/500000)⟩, ⟨345, true, (352487/1000000)⟩, ⟨289, true, (527893/1000000)⟩, ⟨679, false, (327123/1000000)⟩, ⟨279, true, (454721/1000000)⟩, ⟨128, true, (401717/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨469, true, (237257/500000)⟩, ⟨149, true, (80519/200000)⟩, ⟨349, true, (239583/500000)⟩, ⟨345, true, (352487/1000000)⟩, ⟨289, true, (527893/1000000)⟩, ⟨679, false, (327123/1000000)⟩, ⟨279, true, (454721/1000000)⟩, ⟨128, true, (401717/1000000)⟩, ⟨127, true, (85103/200000)⟩, ⟨259, true, (103643/250000)⟩, ⟨247, false, (340271/1000000)⟩, ⟨249, true, (153707/200000)⟩, ⟨124, true, (554583/1000000)⟩, ⟨239, true, (361921/1000000)⟩, ⟨38, true, (354561/1000000)⟩, ⟨13, true, (61281/200000)⟩, ⟨24, true, (201369/500000)⟩, ⟨279, false, (26643/50000)⟩, ⟨278, true, (226181/1000000)⟩, ⟨237, true, (98931/500000)⟩, ⟨67, true, (6269/50000)⟩, ⟨267, true, (112737/1000000)⟩, ⟨469, false, (144379/250000)⟩, ⟨146, false, (6887/15625)⟩, ⟨346, true, (203321/1000000)⟩, ⟨47, false, (144119/500000)⟩, ⟨246, false, (39241/125000)⟩, ⟨137, false, (66673/125000)⟩, ⟨16, true, (24081/200000)⟩, ⟨689, true, (147341/500000)⟩, ⟨456, true, (87809/250000)⟩, ⟨567, true, (109507/1000000)⟩, ⟨468, true, (10941/100000)⟩, ⟨167, true, (51417/250000)⟩, ⟨146, true, (250443/1000000)⟩, ⟨134, false, (672963/1000000)⟩, ⟨234, true, (61757/500000)⟩, ⟨169, true, (171261/1000000)⟩, ⟨145, true, (327037/1000000)⟩, ⟨139, false, (163103/250000)⟩, ⟨39, true, (431491/1000000)⟩, ⟨257, true, (136953/1000000)⟩, ⟨139, true, (53693/200000)⟩, ⟨47, true, (70711/500000)⟩, ⟨29, true, (171923/1000000)⟩, ⟨69, true, (35127/200000)⟩, ⟨247, true, (233941/1000000)⟩, ⟨148, true, (79757/500000)⟩, ⟨248, true, (25031/250000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨289, false, (174973/200000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨49, false, (83346761361/100000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3073649763/6250000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 31, 33, 34, 35, 36, 38, 39, 40, 41, 43, 45, 46, 47, 49, 50, 58, 61, 62, 63, 64, 67, 70, 74, 75, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 95, [19, 71, 13, 21, 17], ⟨236, true, (1736/15625)⟩⟩, ⟨.polynomial 73, [47, 72, 12, 22, 18], ⟨246, true, (50857/250000)⟩⟩, ⟨.polynomial 74, [23, 6, 73, 20, 19], ⟨268, true, (151161/1000000)⟩⟩, ⟨.polynomial 9, [79, 72, 17, 6, 62], ⟨358, true, (108871/500000)⟩⟩, ⟨.polynomial 75, [18, 6, 44, 73, 63], ⟨389, true, (267879/1000000)⟩⟩, ⟨.polynomial 118, [21, 67, 48, 53, 15], ⟨48, true, (75843/500000)⟩⟩, ⟨.polynomial 122, [42, 53, 18, 75, 41], ⟨248, true, (105917/1000000)⟩⟩, ⟨.polynomial 12, [0, 71, 18, 72, 62], ⟨489, true, (5893/50000)⟩⟩]
def state63 : List Endpoint := [⟨489, true, (5893/50000)⟩, ⟨248, true, (105917/1000000)⟩, ⟨48, true, (75843/500000)⟩, ⟨389, true, (267879/1000000)⟩, ⟨358, true, (108871/500000)⟩, ⟨268, true, (151161/1000000)⟩, ⟨246, true, (50857/250000)⟩, ⟨236, true, (1736/15625)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 96, [20, 70, 1, 71, 18], ⟨148, true, (90261/500000)⟩⟩, ⟨.polynomial 15, [79, 70, 11, 72, 59], ⟨347, true, (166787/1000000)⟩⟩, ⟨.polynomial 19, [25, 11, 84, 80, 49], ⟨14, true, (253277/1000000)⟩⟩, ⟨.polynomial 123, [31, 82, 56, 32, 16], ⟨26, true, (48087/500000)⟩⟩, ⟨.polynomial 79, [84, 12, 83, 42, 38], ⟨569, true, (1957/8000)⟩⟩, ⟨.polynomial 110, [34, 50, 84, 46, 18], ⟨126, true, (29373/250000)⟩⟩, ⟨.polynomial 111, [38, 51, 81, 14, 37], ⟨369, true, (2239/12500)⟩⟩, ⟨.polynomial 124, [56, 78, 23, 81, 25], ⟨157, true, (153729/1000000)⟩⟩]
def state64 : List Endpoint := [⟨157, true, (153729/1000000)⟩, ⟨369, true, (2239/12500)⟩, ⟨126, true, (29373/250000)⟩, ⟨569, true, (1957/8000)⟩, ⟨26, true, (48087/500000)⟩, ⟨14, true, (253277/1000000)⟩, ⟨347, true, (166787/1000000)⟩, ⟨148, true, (90261/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 97, [24, 78, 34, 79, 26], ⟨178, true, (44529/250000)⟩⟩, ⟨.polynomial 21, [25, 78, 23, 80, 66], ⟨247, true, (61587/250000)⟩⟩, ⟨.polynomial 21, [26, 79, 24, 81, 28], ⟨179, true, (120289/500000)⟩⟩, ⟨.polynomial 23, [63, 20, 93, 30, 76], ⟨129, true, (168799/1000000)⟩⟩, ⟨.polynomial 125, [2, 94, 81, 97, 26, 9, 73], ⟨17, true, (167717/1000000)⟩⟩, ⟨.polynomial 26, [14, 66, 13, 9, 32, 94, 73], ⟨46, true, (28979/250000)⟩⟩, ⟨.polynomial 99, [23, 97, 64, 0, 24, 50, 57], ⟨69, true, (18761/100000)⟩⟩, ⟨.polynomial 119, [55, 67, 96, 34, 17, 94, 75], ⟨46, true, (59661/500000)⟩⟩]
def state65 : List Endpoint := [⟨46, true, (59661/500000)⟩, ⟨69, true, (18761/100000)⟩, ⟨46, true, (28979/250000)⟩, ⟨17, true, (167717/1000000)⟩, ⟨129, true, (168799/1000000)⟩, ⟨179, true, (120289/500000)⟩, ⟨247, true, (61587/250000)⟩, ⟨178, true, (44529/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 126, [94, 30, 87, 37, 14, 4, 77], ⟨137, true, (60947/200000)⟩⟩, ⟨.polynomial 127, [58, 34, 56, 5, 9, 96, 42], ⟨156, true, (55383/250000)⟩⟩, ⟨.polynomial 128, [47, 68, 32, 93, 97, 1, 31], ⟨123, true, (19277/62500)⟩⟩, ⟨.polynomial 38, [91, 46, 36, 17, 38, 95, 82], ⟨379, true, (230463/1000000)⟩⟩, ⟨.polynomial 84, [104, 19, 24, 17, 42, 66, 63], ⟨58, true, (193087/500000)⟩⟩, ⟨.polynomial 113, [106, 29, 9, 5, 103, 27, 52], ⟨29, true, (94369/500000)⟩⟩, ⟨.polynomial 129, [107, 91, 104, 12, 0, 93, 55], ⟨129, true, (85193/500000)⟩⟩, ⟨.polynomial 85, [38, 92, 35, 94, 0, 93, 41], ⟨189, true, (300641/1000000)⟩⟩]
def state66 : List Endpoint := [⟨189, true, (300641/1000000)⟩, ⟨129, true, (85193/500000)⟩, ⟨29, true, (94369/500000)⟩, ⟨58, true, (193087/500000)⟩, ⟨379, true, (230463/1000000)⟩, ⟨123, true, (19277/62500)⟩, ⟨156, true, (55383/250000)⟩, ⟨137, true, (60947/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨189, true, (300641/1000000)⟩, ⟨129, true, (85193/500000)⟩, ⟨58, true, (193087/500000)⟩, ⟨379, true, (230463/1000000)⟩, ⟨123, true, (19277/62500)⟩, ⟨156, true, (55383/250000)⟩, ⟨46, true, (59661/500000)⟩, ⟨69, true, (18761/100000)⟩, ⟨17, true, (167717/1000000)⟩, ⟨179, true, (120289/500000)⟩, ⟨247, true, (61587/250000)⟩, ⟨178, true, (44529/250000)⟩, ⟨157, true, (153729/1000000)⟩, ⟨369, true, (2239/12500)⟩, ⟨126, true, (29373/250000)⟩, ⟨569, true, (1957/8000)⟩, ⟨26, true, (48087/500000)⟩, ⟨14, true, (253277/1000000)⟩, ⟨347, true, (166787/1000000)⟩, ⟨148, true, (90261/500000)⟩, ⟨248, true, (105917/1000000)⟩, ⟨389, true, (267879/1000000)⟩, ⟨358, true, (108871/500000)⟩, ⟨268, true, (151161/1000000)⟩, ⟨246, true, (50857/250000)⟩, ⟨236, true, (1736/15625)⟩, ⟨279, true, (454721/1000000)⟩, ⟨124, true, (554583/1000000)⟩, ⟨38, true, (354561/1000000)⟩, ⟨13, true, (61281/200000)⟩, ⟨279, false, (26643/50000)⟩, ⟨278, true, (226181/1000000)⟩, ⟨237, true, (98931/500000)⟩, ⟨267, true, (112737/1000000)⟩, ⟨469, false, (144379/250000)⟩, ⟨137, false, (66673/125000)⟩, ⟨16, true, (24081/200000)⟩, ⟨689, true, (147341/500000)⟩, ⟨167, true, (51417/250000)⟩, ⟨146, true, (250443/1000000)⟩, ⟨134, false, (672963/1000000)⟩, ⟨234, true, (61757/500000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31, 38, 44, 46, 47, 49, 50, 51, 53, 54, 59, 60, 61, 65, 66, 67, 68, 81, 82, 83, 85, 86, 87, 88, 90, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 130, [41, 12, 27, 57, 4, 55, 40], ⟨257, true, (147479/1000000)⟩⟩, ⟨.polynomial 131, [23, 37, 3, 57, 29, 6, 50], ⟨168, true, (82819/500000)⟩⟩, ⟨.polynomial 104, [27, 16, 58], ⟨123, true, (80399/250000)⟩⟩, ⟨.polynomial 47, [28, 63, 16], ⟨239, true, (47903/125000)⟩⟩, ⟨.polynomial 48, [14, 3, 59], ⟨245, true, (486827/1000000)⟩⟩, ⟨.polynomial 115, [29, 19, 44], ⟨124, true, (571363/1000000)⟩⟩, ⟨.polynomial 49, [51, 32, 57], ⟨247, false, (40893/125000)⟩⟩, ⟨.polynomial 49, [17, 33, 58], ⟨249, true, (794069/1000000)⟩⟩]
def state67 : List Endpoint := [⟨249, true, (794069/1000000)⟩, ⟨247, false, (40893/125000)⟩, ⟨124, true, (571363/1000000)⟩, ⟨245, true, (486827/1000000)⟩, ⟨239, true, (47903/125000)⟩, ⟨123, true, (80399/250000)⟩, ⟨168, true, (82819/500000)⟩, ⟨257, true, (147479/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 50, [69, 68, 23], ⟨259, true, (689/1600)⟩⟩, ⟨.polynomial 51, [23, 42, 47], ⟨127, true, (435897/1000000)⟩⟩, ⟨.polynomial 52, [24, 33, 8], ⟨128, true, (434291/1000000)⟩⟩, ⟨.polynomial 54, [34, 71, 48], ⟨289, true, (538843/1000000)⟩⟩, ⟨.polynomial 55, [30, 69, 67], ⟨345, true, (352787/1000000)⟩⟩, ⟨.polynomial 56, [31, 16, 64], ⟨349, true, (1961/4000)⟩⟩, ⟨.polynomial 105, [49, 17, 56], ⟨139, false, (635223/1000000)⟩⟩, ⟨.polynomial 57, [70, 68, 27], ⟨145, true, (339729/1000000)⟩⟩]
def state68 : List Endpoint := [⟨145, true, (339729/1000000)⟩, ⟨139, false, (635223/1000000)⟩, ⟨349, true, (1961/4000)⟩, ⟨345, true, (352787/1000000)⟩, ⟨289, true, (538843/1000000)⟩, ⟨128, true, (434291/1000000)⟩, ⟨127, true, (435897/1000000)⟩, ⟨259, true, (689/1600)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 58, [69, 67, 25], ⟨149, true, (213289/500000)⟩⟩, ⟨.polynomial 106, [0, 51], ⟨169, true, (185761/1000000)⟩⟩, ⟨.polynomial 107, [50, 11], ⟨234, true, (134587/1000000)⟩⟩, ⟨.polynomial 61, [3], ⟨134, false, (660271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 43, 82, 36, 37, 14, 39], ⟨146, true, (275071/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [71, 44, 83, 37, 29, 11, 32], ⟨167, true, (686/3125)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [70, 78, 36, 47, 17, 9, 6], ⟨456, true, (363833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [71, 79, 37, 48, 15, 9, 6], ⟨469, true, (15393/31250)⟩⟩]
def state69 : List Endpoint := [⟨469, true, (15393/31250)⟩, ⟨456, true, (363833/1000000)⟩, ⟨167, true, (686/3125)⟩, ⟨146, true, (275071/1000000)⟩, ⟨134, false, (660271/1000000)⟩, ⟨234, true, (134587/1000000)⟩, ⟨169, true, (185761/1000000)⟩, ⟨149, true, (213289/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 80, 38, 49, 50, 27, 33], ⟨679, true, (53057/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [73, 81, 39, 50, 13, 46, 25], ⟨689, true, (31357/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [71, 2, 86, 50, 71], ⟨246, false, (289289/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [72, 3, 87, 51, 18, 81], ⟨569, true, (252341/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [58, 3, 88, 61, 60, 24], ⟨236, true, (115611/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [59, 4, 89, 62, 39, 21], ⟨246, true, (42199/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [60, 5, 90, 63, 61, 18], ⟨268, true, (76739/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [61, 6, 91, 64, 12, 49, 17], ⟨346, true, (107727/500000)⟩⟩]
def state70 : List Endpoint := [⟨346, true, (107727/500000)⟩, ⟨268, true, (76739/500000)⟩, ⟨246, true, (42199/200000)⟩, ⟨236, true, (115611/1000000)⟩, ⟨569, true, (252341/1000000)⟩, ⟨246, false, (289289/1000000)⟩, ⟨689, true, (31357/100000)⟩, ⟨679, true, (53057/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨346, true, (107727/500000)⟩, ⟨268, true, (76739/500000)⟩, ⟨246, true, (42199/200000)⟩, ⟨236, true, (115611/1000000)⟩, ⟨569, true, (252341/1000000)⟩, ⟨246, false, (289289/1000000)⟩, ⟨689, true, (31357/100000)⟩, ⟨679, true, (53057/200000)⟩, ⟨469, true, (15393/31250)⟩, ⟨456, true, (363833/1000000)⟩, ⟨167, true, (686/3125)⟩, ⟨146, true, (275071/1000000)⟩, ⟨134, false, (660271/1000000)⟩, ⟨234, true, (134587/1000000)⟩, ⟨169, true, (185761/1000000)⟩, ⟨149, true, (213289/500000)⟩, ⟨139, false, (635223/1000000)⟩, ⟨349, true, (1961/4000)⟩, ⟨289, true, (538843/1000000)⟩, ⟨128, true, (434291/1000000)⟩, ⟨259, true, (689/1600)⟩, ⟨249, true, (794069/1000000)⟩, ⟨239, true, (47903/125000)⟩, ⟨123, true, (80399/250000)⟩, ⟨257, true, (147479/1000000)⟩, ⟨129, true, (85193/500000)⟩, ⟨379, true, (230463/1000000)⟩, ⟨46, true, (59661/500000)⟩, ⟨69, true, (18761/100000)⟩, ⟨179, true, (120289/500000)⟩, ⟨247, true, (61587/250000)⟩, ⟨369, true, (2239/12500)⟩, ⟨126, true, (29373/250000)⟩, ⟨347, true, (166787/1000000)⟩, ⟨148, true, (90261/500000)⟩, ⟨248, true, (105917/1000000)⟩, ⟨13, true, (61281/200000)⟩, ⟨279, false, (26643/50000)⟩, ⟨267, true, (112737/1000000)⟩, ⟨16, true, (24081/200000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨124, false, (17376174817/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 24, 28, 29, 31, 33, 35, 38, 39, 41, 42, 45, 46, 50, 51, 52, 61, 62, 65, 68, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [37, 7, 57, 38, 44, 50, 15], ⟨146, false, (1334/3125)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [43, 53, 55, 34, 4, 3, 59], ⟨267, true, (1167/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [44, 54, 56, 35, 24, 23, 22], ⟨279, true, (466803/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [44, 32, 51, 53, 30, 42, 31], ⟨67, true, (131769/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [45, 33, 52, 54, 17, 27, 26], ⟨237, true, (42551/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [46, 34, 53, 55, 40, 24, 23], ⟨278, true, (121259/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [47, 35, 54, 56, 49, 31], ⟨279, false, (106067/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [48, 36, 55, 57, 63, 24], ⟨347, true, (21097/125000)⟩⟩]
def state71 : List Endpoint := [⟨347, true, (21097/125000)⟩, ⟨279, false, (106067/200000)⟩, ⟨278, true, (121259/500000)⟩, ⟨237, true, (42551/200000)⟩, ⟨67, true, (131769/1000000)⟩, ⟨279, true, (466803/1000000)⟩, ⟨267, true, (1167/10000)⟩, ⟨146, false, (1334/3125)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [49, 37, 56, 58, 19, 16], ⟨467, true, (6887/50000)⟩⟩, ⟨.polynomial 108, [12, 66, 40], ⟨239, true, (387731/1000000)⟩⟩, ⟨.polynomial 109, [12, 42, 21], ⟨124, true, (301779/500000)⟩⟩, ⟨.polynomial 0, [41, 8, 59], ⟨249, true, (806151/1000000)⟩⟩, ⟨.polynomial 0, [55, 9, 60], ⟨247, false, (157531/500000)⟩⟩, ⟨.polynomial 70, [71, 70, 17], ⟨259, true, (438341/1000000)⟩⟩, ⟨.polynomial 71, [46, 12, 24], ⟨127, true, (28357/62500)⟩⟩, ⟨.polynomial 91, [13, 72, 22], ⟨279, true, (94997/200000)⟩⟩]
def state72 : List Endpoint := [⟨279, true, (94997/200000)⟩, ⟨127, true, (28357/62500)⟩, ⟨259, true, (438341/1000000)⟩, ⟨247, false, (157531/500000)⟩, ⟨249, true, (806151/1000000)⟩, ⟨124, true, (301779/500000)⟩, ⟨239, true, (387731/1000000)⟩, ⟨467, true, (6887/50000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 91, [9, 14, 73], ⟨679, false, (64127/200000)⟩⟩, ⟨.polynomial 92, [18, 74, 23], ⟨289, true, (35003/62500)⟩⟩, ⟨.polynomial 1, [10, 72, 70], ⟨345, true, (44347/125000)⟩⟩, ⟨.polynomial 72, [11, 45, 67], ⟨349, true, (492239/1000000)⟩⟩, ⟨.polynomial 93, [11, 68, 27], ⟨469, true, (19841/40000)⟩⟩, ⟨.polynomial 95, [16, 78, 11, 19, 14], ⟨236, true, (30657/250000)⟩⟩, ⟨.polynomial 74, [20, 4, 79, 16, 15], ⟨268, true, (82883/500000)⟩⟩, ⟨.polynomial 122, [36, 57, 12, 78, 35], ⟨248, true, (7613/62500)⟩⟩]
def state73 : List Endpoint := [⟨248, true, (7613/62500)⟩, ⟨268, true, (82883/500000)⟩, ⟨236, true, (30657/250000)⟩, ⟨469, true, (19841/40000)⟩, ⟨349, true, (492239/1000000)⟩, ⟨345, true, (44347/125000)⟩, ⟨289, true, (35003/62500)⟩, ⟨679, false, (64127/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨248, true, (7613/62500)⟩, ⟨268, true, (82883/500000)⟩, ⟨236, true, (30657/250000)⟩, ⟨469, true, (19841/40000)⟩, ⟨349, true, (492239/1000000)⟩, ⟨345, true, (44347/125000)⟩, ⟨679, false, (64127/200000)⟩, ⟨279, true, (94997/200000)⟩, ⟨127, true, (28357/62500)⟩, ⟨259, true, (438341/1000000)⟩, ⟨247, false, (157531/500000)⟩, ⟨249, true, (806151/1000000)⟩, ⟨124, true, (301779/500000)⟩, ⟨279, false, (106067/200000)⟩, ⟨237, true, (42551/200000)⟩, ⟨67, true, (131769/1000000)⟩, ⟨267, true, (1167/10000)⟩, ⟨146, false, (1334/3125)⟩, ⟨346, true, (107727/500000)⟩, ⟨246, false, (289289/1000000)⟩, ⟨456, true, (363833/1000000)⟩, ⟨167, true, (686/3125)⟩, ⟨146, true, (275071/1000000)⟩, ⟨169, true, (185761/1000000)⟩, ⟨149, true, (213289/500000)⟩, ⟨139, false, (635223/1000000)⟩, ⟨257, true, (147479/1000000)⟩, ⟨69, true, (18761/100000)⟩, ⟨13, true, (61281/200000)⟩, ⟨179, false, (166151/500000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 17, 19, 20, 22, 23, 24, 29, 33, 34, 35, 38, 39, 40, 48, 52, 60, 64, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 96, [12, 36, 0, 37, 10], ⟨148, true, (214113/1000000)⟩⟩, ⟨.polynomial 15, [43, 36, 5, 38, 31], ⟨347, true, (169133/1000000)⟩⟩, ⟨.polynomial 132, [24, 37, 39, 5, 32], ⟨467, true, (138359/1000000)⟩⟩, ⟨.polynomial 19, [31, 27, 49, 45, 28], ⟨14, true, (271699/1000000)⟩⟩, ⟨.polynomial 123, [19, 47, 31, 20, 10], ⟨26, true, (106503/1000000)⟩⟩, ⟨.polynomial 79, [49, 8, 48, 25, 24], ⟨569, true, (11057/40000)⟩⟩, ⟨.polynomial 133, [22, 9, 49, 3, 12], ⟨246, true, (110333/500000)⟩⟩, ⟨.polynomial 110, [23, 30, 50, 28, 13], ⟨126, true, (65641/500000)⟩⟩]
def state74 : List Endpoint := [⟨126, true, (65641/500000)⟩, ⟨246, true, (110333/500000)⟩, ⟨569, true, (11057/40000)⟩, ⟨26, true, (106503/1000000)⟩, ⟨14, true, (271699/1000000)⟩, ⟨467, true, (138359/1000000)⟩, ⟨347, true, (169133/1000000)⟩, ⟨148, true, (214113/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 111, [26, 31, 48, 11, 25], ⟨369, true, (10091/50000)⟩⟩, ⟨.polynomial 21, [17, 44, 16, 46, 38], ⟨247, true, (25991/100000)⟩⟩, ⟨.polynomial 21, [18, 45, 17, 47, 20], ⟨179, true, (68533/250000)⟩⟩, ⟨.polynomial 21, [21, 40, 18, 48, 19], ⟨479, false, (66697/500000)⟩⟩, ⟨.polynomial 82, [17, 55, 50, 14, 16, 56, 31], ⟨359, true, (155859/500000)⟩⟩, ⟨.polynomial 134, [7, 27, 4, 39, 0, 29, 26], ⟨356, true, (23561/100000)⟩⟩, ⟨.polynomial 135, [35, 1, 3, 0, 37, 55, 20], ⟨135, true, (468733/1000000)⟩⟩, ⟨.polynomial 38, [53, 29, 24, 13, 26, 56, 47], ⟨379, true, (244777/1000000)⟩⟩]
def state75 : List Endpoint := [⟨379, true, (244777/1000000)⟩, ⟨135, true, (468733/1000000)⟩, ⟨356, true, (23561/100000)⟩, ⟨359, true, (155859/500000)⟩, ⟨479, false, (66697/500000)⟩, ⟨179, true, (68533/250000)⟩, ⟨247, true, (25991/100000)⟩, ⟨369, true, (10091/50000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 47, [18, 59, 7], ⟨239, true, (52181/125000)⟩⟩, ⟨.polynomial 115, [10, 9, 39], ⟨124, true, (627019/1000000)⟩⟩, ⟨.polynomial 49, [8, 49, 53], ⟨279, false, (104391/200000)⟩⟩, ⟨.polynomial 49, [9, 26, 54], ⟨249, true, (165579/200000)⟩⟩, ⟨.polynomial 50, [64, 63, 14], ⟨259, true, (18497/40000)⟩⟩, ⟨.polynomial 56, [19, 5, 56], ⟨349, true, (50691/100000)⟩⟩, ⟨.polynomial 58, [59, 57, 11], ⟨149, true, (115033/250000)⟩⟩, ⟨.polynomial 62, [8], ⟨345, false, (531267/1000000)⟩⟩]
def state76 : List Endpoint := [⟨345, false, (531267/1000000)⟩, ⟨149, true, (115033/250000)⟩, ⟨349, true, (50691/100000)⟩, ⟨259, true, (18497/40000)⟩, ⟨249, true, (165579/200000)⟩, ⟨279, false, (104391/200000)⟩, ⟨124, true, (627019/1000000)⟩, ⟨239, true, (52181/125000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨345, false, (531267/1000000)⟩, ⟨149, true, (115033/250000)⟩, ⟨349, true, (50691/100000)⟩, ⟨259, true, (18497/40000)⟩, ⟨249, true, (165579/200000)⟩, ⟨279, false, (104391/200000)⟩, ⟨124, true, (627019/1000000)⟩, ⟨239, true, (52181/125000)⟩, ⟨379, true, (244777/1000000)⟩, ⟨479, false, (66697/500000)⟩, ⟨179, true, (68533/250000)⟩, ⟨247, true, (25991/100000)⟩, ⟨369, true, (10091/50000)⟩, ⟨126, true, (65641/500000)⟩, ⟨246, true, (110333/500000)⟩, ⟨26, true, (106503/1000000)⟩, ⟨14, true, (271699/1000000)⟩, ⟨347, true, (169133/1000000)⟩, ⟨148, true, (214113/1000000)⟩, ⟨268, true, (82883/500000)⟩, ⟨236, true, (30657/250000)⟩, ⟨279, true, (94997/200000)⟩, ⟨237, true, (42551/200000)⟩, ⟨267, true, (1167/10000)⟩, ⟨149, false, (7126648369/13750000000)⟩, ⟨249, false, (174973/200000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 25, 26, 31, 38, 40, 54, 55, 57, 58, 59, 61, 62, 63, 64, 65, 67, 68, 69] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [27, 19, 36, 15, 16, 6, 18], ⟨146, true, (15493/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [27, 33, 14, 21, 5, 3, 2], ⟨469, true, (32753/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [28, 34, 15, 22, 23, 10, 12], ⟨679, true, (284399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [28, 1, 37, 17, 28], ⟨246, false, (257817/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [29, 2, 38, 18, 7, 34], ⟨569, true, (1793/6250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [10, 2, 39, 28, 27, 12], ⟨236, true, (131241/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [11, 3, 40, 29, 17, 10], ⟨246, true, (57853/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [12, 4, 41, 30, 32, 16], ⟨469, false, (136787/250000)⟩⟩]
def state77 : List Endpoint := [⟨469, false, (136787/250000)⟩, ⟨246, true, (57853/250000)⟩, ⟨236, true, (131241/1000000)⟩, ⟨569, true, (1793/6250)⟩, ⟨246, false, (257817/1000000)⟩, ⟨679, true, (284399/1000000)⟩, ⟨469, true, (32753/62500)⟩, ⟨146, true, (15493/50000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [8, 39, 41, 25, 2, 1, 43], ⟨267, true, (123923/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [9, 40, 42, 26, 21, 7, 4], ⟨679, true, (142653/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [34, 20, 38, 39, 9, 8], ⟨467, true, (149629/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,6, false⟩, [3, 1, 39, 0, 7, 45], ⟨267, false, (59029/500000)⟩⟩]
def state78 : List Endpoint := [⟨267, false, (59029/500000)⟩, ⟨467, true, (149629/1000000)⟩, ⟨679, true, (142653/500000)⟩, ⟨267, true, (123923/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS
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
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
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
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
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
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 3) (u := 0) (low := (123923/1000000)) (high := (59029/500000))
    hstate78 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpppm.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpppmpmm
