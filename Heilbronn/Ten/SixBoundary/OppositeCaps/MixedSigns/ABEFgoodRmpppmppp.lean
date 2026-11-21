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

/-! The scalar contradiction of the AB/EF route Rmpppmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpppmppp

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb20 := (Bracket.fact (2,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨235, false, (724173/1000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨156, true, (16851021447/125000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (8729683500151/60500000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (1606366247781/5500000000000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (34352161759/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((34352161759/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (2,3,5) true (724173/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((724173/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (206482887077/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((206482887077/250000000000))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (16851021447/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-16851021447/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (37673/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-37673/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (8729683500151/60500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-8729683500151/60500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (1606366247781/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-1606366247781/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 0 2 6 8
def clause : Clause := [[(-1,[26, 148]), (-1,[268, 14]), (-1,[68, 124]), (1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 1 0 3 6 8
def clause : Clause := [[(-1,[36, 158]), (-1,[368, 15]), (-1,[68, 135]), (1,[38, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (3,6,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (3,0,1,9,5) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨0,3,5,8,9⟩
def clause : Clause := [[(1,[35, 89]), (-1,[38, 59]), (-1,[39, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (-1,[169, 235]), (1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,6,1,9,5) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 3 0 1 9 5 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    signed_clause hs C69.terms (by
      have h := p.upper_area.2
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    signed_clause hs C71.terms (by
      have h := p.upper_area.1
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [50, 46, 26], ⟨125, true, (40101/125000)⟩⟩, ⟨.polynomial 1, [68, 60, 67, 62, 15], ⟨15, true, (111143/1000000)⟩⟩, ⟨.polynomial 2, [69, 59, 67, 64, 17], ⟨56, true, (166269/1000000)⟩⟩, ⟨.polynomial 3, [70, 42, 67, 44, 21], ⟨358, true, (135947/1000000)⟩⟩, ⟨.polynomial 4, [45, 32, 44, 34, 4], ⟨347, true, (1017/10000)⟩⟩, ⟨.polynomial 5, [45, 34, 44, 36, 10], ⟨148, true, (122939/1000000)⟩⟩, ⟨.polynomial 6, [76, 42, 73, 55, 16], ⟨57, true, (62477/500000)⟩⟩, ⟨.polynomial 7, [74, 31, 5, 42, 11], ⟨59, true, (14063/125000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (14063/125000)⟩, ⟨57, true, (62477/500000)⟩, ⟨148, true, (122939/1000000)⟩, ⟨347, true, (1017/10000)⟩, ⟨358, true, (135947/1000000)⟩, ⟨56, true, (166269/1000000)⟩, ⟨15, true, (111143/1000000)⟩, ⟨125, true, (40101/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [7, 44, 57, 46, 18], ⟨157, true, (98477/1000000)⟩⟩, ⟨.polynomial 9, [75, 40, 7, 49, 13], ⟨14, true, (37647/250000)⟩⟩, ⟨.polynomial 10, [76, 34, 69, 48, 22], ⟨139, true, (53411/500000)⟩⟩, ⟨.polynomial 11, [75, 40, 73, 50, 14], ⟨48, true, (50653/500000)⟩⟩, ⟨.polynomial 12, [52, 5, 40, 79, 7, 10, 25], ⟨137, true, (95739/500000)⟩⟩, ⟨.polynomial 13, [63, 68, 56, 75, 60, 70, 32], ⟨569, true, (16607/125000)⟩⟩, ⟨.polynomial 14, [59, 69, 56, 71, 57, 70, 33], ⟨679, true, (19177/200000)⟩⟩, ⟨.polynomial 15, [80, 63, 72, 69, 79, 65, 35], ⟨368, true, (11733/100000)⟩⟩]
def state1 : List Endpoint := [⟨368, true, (11733/100000)⟩, ⟨679, true, (19177/200000)⟩, ⟨569, true, (16607/125000)⟩, ⟨137, true, (95739/500000)⟩, ⟨48, true, (50653/500000)⟩, ⟨139, true, (53411/500000)⟩, ⟨14, true, (37647/250000)⟩, ⟨157, true, (98477/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [44, 64, 43, 15, 10, 65, 23], ⟨178, true, (97413/1000000)⟩⟩, ⟨.polynomial 17, [85, 11, 61, 7, 74, 69, 36], ⟨146, true, (17651/125000)⟩⟩, ⟨.polynomial 18, [72, 46, 54, 70, 67, 58, 18], ⟨237, true, (205779/1000000)⟩⟩, ⟨.polynomial 19, [68, 13, 40, 71, 67, 47, 19], ⟨278, true, (150377/1000000)⟩⟩, ⟨.polynomial 20, [57, 48, 43, 60, 56, 2, 20], ⟨367, true, (147303/1000000)⟩⟩, ⟨.polynomial 21, [88, 49, 19, 16, 87, 51, 25], ⟨47, true, (119853/1000000)⟩⟩, ⟨.polynomial 22, [89, 49, 18, 0, 86, 52, 33], ⟨347, true, (129287/1000000)⟩⟩, ⟨.polynomial 23, [88, 48, 7, 21, 80, 61, 38], ⟨156, true, (29179/200000)⟩⟩]
def state2 : List Endpoint := [⟨156, true, (29179/200000)⟩, ⟨347, true, (129287/1000000)⟩, ⟨47, true, (119853/1000000)⟩, ⟨367, true, (147303/1000000)⟩, ⟨278, true, (150377/1000000)⟩, ⟨237, true, (205779/1000000)⟩, ⟨146, true, (17651/125000)⟩, ⟨178, true, (97413/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62, 82, 22, 3, 90, 47, 41], ⟨167, true, (49333/500000)⟩⟩, ⟨.polynomial 25, [63, 82, 23, 9, 91, 47, 42], ⟨168, true, (31169/200000)⟩⟩, ⟨.polynomial 26, [93, 9, 24, 59, 92, 47, 30], ⟨78, true, (1529/12500)⟩⟩, ⟨.polynomial 27, [44, 20, 63], ⟨37, false, (315677/500000)⟩⟩, ⟨.polynomial 28, [93, 86, 7], ⟨37, true, (333303/1000000)⟩⟩, ⟨.polynomial 29, [94, 86, 13], ⟨38, true, (30333/100000)⟩⟩, ⟨.polynomial 30, [23, 3, 51], ⟨58, true, (170137/500000)⟩⟩, ⟨.polynomial 31, [12, 80, 67], ⟨235, true, (391779/1000000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (391779/1000000)⟩, ⟨58, true, (170137/500000)⟩, ⟨38, true, (30333/100000)⟩, ⟨37, true, (333303/1000000)⟩, ⟨37, false, (315677/500000)⟩, ⟨78, true, (1529/12500)⟩, ⟨168, true, (31169/200000)⟩, ⟨167, true, (49333/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [82, 78, 8], ⟨125, true, (66379/200000)⟩⟩, ⟨.polynomial 33, [83, 76, 19], ⟨259, true, (39857/125000)⟩⟩, ⟨.polynomial 34, [83, 14, 55], ⟨258, true, (336377/1000000)⟩⟩, ⟨.polynomial 35, [81, 80, 10], ⟨127, true, (142333/500000)⟩⟩, ⟨.polynomial 36, [82, 80, 10], ⟨128, true, (68369/200000)⟩⟩, ⟨.polynomial 37, [82, 80, 22], ⟨279, true, (56377/200000)⟩⟩, ⟨.polynomial 38, [74, 17, 61], ⟨356, true, (333303/1000000)⟩⟩, ⟨.polynomial 39, [30, 60, 22], ⟨158, true, (28889/100000)⟩⟩]
def state4 : List Endpoint := [⟨158, true, (28889/100000)⟩, ⟨356, true, (333303/1000000)⟩, ⟨279, true, (56377/200000)⟩, ⟨128, true, (68369/200000)⟩, ⟨127, true, (142333/500000)⟩, ⟨258, true, (336377/1000000)⟩, ⟨259, true, (39857/125000)⟩, ⟨125, true, (66379/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [11, 55], ⟨78, true, (76803/500000)⟩⟩, ⟨.polynomial 41, [107, 13], ⟨17, true, (26703/250000)⟩⟩, ⟨.polynomial 42, [10, 49], ⟨234, true, (127529/1000000)⟩⟩, ⟨.polynomial 43, [4, 45], ⟨369, true, (1217/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 88, 101, 112, 34, 96, 38], ⟨146, true, (3913/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [64, 89, 102, 113, 3, 9, 28], ⟨167, true, (26787/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [63, 7, 43, 111, 16, 42], ⟨368, true, (5357/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 83, 40, 18, 106, 36, 71], ⟨179, true, (95033/1000000)⟩⟩]
def state5 : List Endpoint := [⟨179, true, (95033/1000000)⟩, ⟨368, true, (5357/40000)⟩, ⟨167, true, (26787/200000)⟩, ⟨146, true, (3913/20000)⟩, ⟨369, true, (1217/12500)⟩, ⟨234, true, (127529/1000000)⟩, ⟨17, true, (26703/250000)⟩, ⟨78, true, (76803/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨179, true, (95033/1000000)⟩, ⟨368, true, (5357/40000)⟩, ⟨167, true, (26787/200000)⟩, ⟨146, true, (3913/20000)⟩, ⟨369, true, (1217/12500)⟩, ⟨234, true, (127529/1000000)⟩, ⟨78, true, (76803/500000)⟩, ⟨158, true, (28889/100000)⟩, ⟨356, true, (333303/1000000)⟩, ⟨279, true, (56377/200000)⟩, ⟨128, true, (68369/200000)⟩, ⟨258, true, (336377/1000000)⟩, ⟨259, true, (39857/125000)⟩, ⟨125, true, (66379/200000)⟩, ⟨235, true, (391779/1000000)⟩, ⟨58, true, (170137/500000)⟩, ⟨168, true, (31169/200000)⟩, ⟨347, true, (129287/1000000)⟩, ⟨47, true, (119853/1000000)⟩, ⟨367, true, (147303/1000000)⟩, ⟨237, true, (205779/1000000)⟩, ⟨137, true, (95739/500000)⟩, ⟨48, true, (50653/500000)⟩, ⟨59, true, (14063/125000)⟩, ⟨148, true, (122939/1000000)⟩, ⟨358, true, (135947/1000000)⟩, ⟨15, true, (111143/1000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨235, false, (724173/1000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 22, 25, 26, 27, 29, 35, 36, 40, 42, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 76, 77, 78, 80, 82, 83, 84, 86, 87, 88, 89, 91, 93, 94, 97, 98, 99, 100, 101, 105, 107, 108, 111, 113, 114, 115, 116, 117, 119] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [42, 55, 72, 74, 22, 59, 24], ⟨468, true, (49317/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [42, 2, 71, 75, 77, 16], ⟨56, true, (87199/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [43, 3, 72, 76, 45, 27], ⟨356, false, (269983/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [44, 4, 73, 77, 29, 61, 10], ⟨156, true, (9879/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [41, 61, 69, 24, 40, 37], ⟨127, false, (340927/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [42, 62, 70, 25, 18, 63], ⟨157, true, (99901/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [42, 61, 70, 75, 18, 62, 56], ⟨569, true, (153683/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [43, 62, 71, 76, 16, 61, 7], ⟨679, true, (12113/100000)⟩⟩]
def state6 : List Endpoint := [⟨679, true, (12113/100000)⟩, ⟨569, true, (153683/1000000)⟩, ⟨157, true, (99901/1000000)⟩, ⟨127, false, (340927/500000)⟩, ⟨156, true, (9879/50000)⟩, ⟨356, false, (269983/500000)⟩, ⟨56, true, (87199/500000)⟩, ⟨468, true, (49317/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [43, 12, 70, 77, 86, 83, 79], ⟨16, true, (58443/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [4, 11, 72, 73, 14, 69, 26], ⟨346, true, (171801/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [41, 4, 31, 67, 69, 62, 34], ⟨478, true, (48139/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 60, 30, 68, 87, 9], ⟨57, true, (74783/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [9, 61, 31, 69, 87, 38, 3], ⟨17, true, (70521/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [10, 62, 32, 70, 71, 9], ⟨157, true, (1732/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [41, 0, 65, 67, 87, 12, 5], ⟨67, true, (55407/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [42, 1, 66, 68, 82, 26, 25], ⟨278, true, (35257/200000)⟩⟩]
def state7 : List Endpoint := [⟨278, true, (35257/200000)⟩, ⟨67, true, (55407/500000)⟩, ⟨157, true, (1732/15625)⟩, ⟨17, true, (70521/500000)⟩, ⟨57, true, (74783/500000)⟩, ⟨478, true, (48139/500000)⟩, ⟨346, true, (171801/1000000)⟩, ⟨16, true, (58443/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [43, 2, 67, 69, 6, 24, 71], ⟨367, true, (9347/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [44, 3, 68, 70, 16, 65, 33], ⟨678, true, (8677/62500)⟩⟩, ⟨.polynomial 44, [94, 59], ⟨58, true, (198697/500000)⟩⟩, ⟨.polynomial 45, [95, 48], ⟨39, true, (60911/200000)⟩⟩, ⟨.polynomial 46, [94, 93, 10], ⟨34, true, (357801/1000000)⟩⟩, ⟨.polynomial 47, [95, 12, 76], ⟨13, true, (151443/500000)⟩⟩, ⟨.polynomial 48, [96, 92, 23], ⟨38, true, (12797/40000)⟩⟩, ⟨.polynomial 49, [41, 11, 76], ⟨45, true, (362419/1000000)⟩⟩]
def state8 : List Endpoint := [⟨45, true, (362419/1000000)⟩, ⟨38, true, (12797/40000)⟩, ⟨13, true, (151443/500000)⟩, ⟨34, true, (357801/1000000)⟩, ⟨39, true, (60911/200000)⟩, ⟨58, true, (198697/500000)⟩, ⟨678, true, (8677/62500)⟩, ⟨367, true, (9347/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨45, true, (362419/1000000)⟩, ⟨38, true, (12797/40000)⟩, ⟨13, true, (151443/500000)⟩, ⟨34, true, (357801/1000000)⟩, ⟨39, true, (60911/200000)⟩, ⟨58, true, (198697/500000)⟩, ⟨678, true, (8677/62500)⟩, ⟨367, true, (9347/62500)⟩, ⟨278, true, (35257/200000)⟩, ⟨67, true, (55407/500000)⟩, ⟨157, true, (1732/15625)⟩, ⟨17, true, (70521/500000)⟩, ⟨478, true, (48139/500000)⟩, ⟨346, true, (171801/1000000)⟩, ⟨16, true, (58443/500000)⟩, ⟨679, true, (12113/100000)⟩, ⟨569, true, (153683/1000000)⟩, ⟨156, true, (9879/50000)⟩, ⟨356, false, (269983/500000)⟩, ⟨167, true, (26787/200000)⟩, ⟨146, true, (3913/20000)⟩, ⟨78, true, (76803/500000)⟩, ⟨235, true, (391779/1000000)⟩, ⟨347, true, (129287/1000000)⟩, ⟨59, true, (14063/125000)⟩, ⟨15, true, (111143/1000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 21, 26, 27, 30, 38, 41, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 100, 101, 102, 103] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [61, 59, 17], ⟨125, true, (19179/50000)⟩⟩, ⟨.polynomial 50, [61, 9, 45], ⟨258, true, (72457/200000)⟩⟩, ⟨.polynomial 51, [63, 59, 18], ⟨259, true, (339683/1000000)⟩⟩, ⟨.polynomial 52, [62, 61, 22], ⟨127, true, (63987/200000)⟩⟩, ⟨.polynomial 53, [62, 61, 19], ⟨279, true, (30713/100000)⟩⟩, ⟨.polynomial 54, [57, 12, 50], ⟨356, true, (5243/15625)⟩⟩, ⟨.polynomial 55, [55, 53, 16], ⟨145, true, (18553/62500)⟩⟩, ⟨.polynomial 56, [52, 51, 13], ⟨568, true, (10151/31250)⟩⟩]
def state9 : List Endpoint := [⟨568, true, (10151/31250)⟩, ⟨145, true, (18553/62500)⟩, ⟨356, true, (5243/15625)⟩, ⟨279, true, (30713/100000)⟩, ⟨127, true, (63987/200000)⟩, ⟨259, true, (339683/1000000)⟩, ⟨258, true, (72457/200000)⟩, ⟨125, true, (19179/50000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 57, [11, 33, 10, 8, 48], ⟨14, true, (176071/1000000)⟩⟩, ⟨.polynomial 58, [11, 14, 10, 34, 49], ⟨18, true, (183587/1000000)⟩⟩, ⟨.polynomial 1, [78, 76, 12, 34, 48], ⟨15, true, (15141/125000)⟩⟩, ⟨.polynomial 2, [79, 76, 78, 16, 50], ⟨56, true, (184029/1000000)⟩⟩, ⟨.polynomial 59, [13, 36, 16, 17, 52], ⟨89, true, (184881/1000000)⟩⟩, ⟨.polynomial 3, [81, 67, 14, 69, 54], ⟨358, true, (143813/1000000)⟩⟩, ⟨.polynomial 5, [69, 62, 68, 7, 45], ⟨148, true, (125947/1000000)⟩⟩, ⟨.polynomial 60, [83, 60, 3, 67, 33], ⟨57, true, (6049/40000)⟩⟩]
def state10 : List Endpoint := [⟨57, true, (6049/40000)⟩, ⟨148, true, (125947/1000000)⟩, ⟨358, true, (143813/1000000)⟩, ⟨89, true, (184881/1000000)⟩, ⟨56, true, (184029/1000000)⟩, ⟨15, true, (15141/125000)⟩, ⟨18, true, (183587/1000000)⟩, ⟨14, true, (176071/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 10, [18, 62, 82, 69, 53], ⟨139, true, (110341/1000000)⟩⟩, ⟨.polynomial 11, [18, 65, 22, 71, 46], ⟨48, true, (509/4000)⟩⟩, ⟨.polynomial 61, [79, 19, 10, 89, 16, 85, 58], ⟨268, true, (1723/15625)⟩⟩, ⟨.polynomial 62, [74, 84, 4, 86, 73, 33, 46], ⟨46, true, (93431/1000000)⟩⟩, ⟨.polynomial 13, [81, 7, 77, 25, 17, 85, 62], ⟨569, true, (85613/500000)⟩⟩, ⟨.polynomial 15, [88, 19, 86, 43, 22, 82, 64], ⟨368, true, (18819/125000)⟩⟩, ⟨.polynomial 16, [69, 20, 34, 21, 7, 82, 55], ⟨178, true, (119327/1000000)⟩⟩, ⟨.polynomial 18, [45, 70, 75, 86, 83, 78, 49], ⟨237, true, (224861/1000000)⟩⟩]
def state11 : List Endpoint := [⟨237, true, (224861/1000000)⟩, ⟨178, true, (119327/1000000)⟩, ⟨368, true, (18819/125000)⟩, ⟨569, true, (85613/500000)⟩, ⟨46, true, (93431/1000000)⟩, ⟨268, true, (1723/15625)⟩, ⟨48, true, (509/4000)⟩, ⟨139, true, (110341/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 20, [18, 71, 69, 79, 76, 44, 50], ⟨367, true, (41521/250000)⟩⟩, ⟨.polynomial 21, [93, 72, 14, 48, 27, 74, 55], ⟨47, true, (63799/500000)⟩⟩, ⟨.polynomial 22, [94, 38, 12, 0, 27, 75, 62], ⟨347, true, (6957/50000)⟩⟩, ⟨.polynomial 25, [80, 92, 16, 5, 29, 19, 67], ⟨168, true, (93077/500000)⟩⟩, ⟨.polynomial 63, [95, 8, 41], ⟨34, true, (44779/125000)⟩⟩, ⟨.polynomial 28, [96, 38, 4], ⟨37, true, (184949/500000)⟩⟩, ⟨.polynomial 29, [97, 95, 8], ⟨38, true, (42069/125000)⟩⟩, ⟨.polynomial 30, [15, 52, 75], ⟨58, true, (397831/1000000)⟩⟩]
def state12 : List Endpoint := [⟨58, true, (397831/1000000)⟩, ⟨38, true, (42069/125000)⟩, ⟨37, true, (184949/500000)⟩, ⟨34, true, (44779/125000)⟩, ⟨168, true, (93077/500000)⟩, ⟨347, true, (6957/50000)⟩, ⟨47, true, (63799/500000)⟩, ⟨367, true, (41521/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 31, [8, 92, 84], ⟨235, true, (410861/1000000)⟩⟩, ⟨.polynomial 33, [94, 90, 12], ⟨259, true, (178613/500000)⟩⟩, ⟨.polynomial 36, [93, 15, 6], ⟨128, true, (194713/500000)⟩⟩, ⟨.polynomial 38, [87, 10, 80], ⟨356, true, (88021/250000)⟩⟩, ⟨.polynomial 39, [46, 80, 13], ⟨158, true, (12927/40000)⟩⟩, ⟨.polynomial 64, [3, 80], ⟨59, true, (125559/1000000)⟩⟩, ⟨.polynomial 42, [5, 71], ⟨234, true, (6687/50000)⟩⟩, ⟨.polynomial 43, [3, 67], ⟨369, true, (51423/500000)⟩⟩]
def state13 : List Endpoint := [⟨369, true, (51423/500000)⟩, ⟨234, true, (6687/50000)⟩, ⟨59, true, (125559/1000000)⟩, ⟨158, true, (12927/40000)⟩, ⟨356, true, (88021/250000)⟩, ⟨128, true, (194713/500000)⟩, ⟨259, true, (178613/500000)⟩, ⟨235, true, (410861/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 21, 105, 109, 31, 103, 25], ⟨146, true, (102001/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [83, 22, 106, 110, 52, 37, 18], ⟨167, true, (32273/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [82, 6, 30, 109, 82], ⟨56, false, (6316/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [83, 7, 31, 110, 12, 29], ⟨368, true, (77633/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 8, 32, 111, 26, 98, 92], ⟨468, true, (53599/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,1, false⟩, [85, 97, 29, 15, 115, 80, 77], ⟨127, false, (67817/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [86, 98, 30, 16, 28, 100, 94], ⟨478, true, (387/4000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 99, 31, 17, 113, 30, 93], ⟨179, true, (96087/1000000)⟩⟩]
def state14 : List Endpoint := [⟨179, true, (96087/1000000)⟩, ⟨478, true, (387/4000)⟩, ⟨127, false, (67817/100000)⟩, ⟨468, true, (53599/500000)⟩, ⟨368, true, (77633/500000)⟩, ⟨56, false, (6316/15625)⟩, ⟨167, true, (32273/200000)⟩, ⟨146, true, (102001/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨179, true, (96087/1000000)⟩, ⟨478, true, (387/4000)⟩, ⟨127, false, (67817/100000)⟩, ⟨468, true, (53599/500000)⟩, ⟨368, true, (77633/500000)⟩, ⟨56, false, (6316/15625)⟩, ⟨167, true, (32273/200000)⟩, ⟨146, true, (102001/500000)⟩, ⟨369, true, (51423/500000)⟩, ⟨234, true, (6687/50000)⟩, ⟨59, true, (125559/1000000)⟩, ⟨158, true, (12927/40000)⟩, ⟨356, true, (88021/250000)⟩, ⟨128, true, (194713/500000)⟩, ⟨259, true, (178613/500000)⟩, ⟨235, true, (410861/1000000)⟩, ⟨58, true, (397831/1000000)⟩, ⟨34, true, (44779/125000)⟩, ⟨168, true, (93077/500000)⟩, ⟨347, true, (6957/50000)⟩, ⟨47, true, (63799/500000)⟩, ⟨367, true, (41521/250000)⟩, ⟨46, true, (93431/1000000)⟩, ⟨48, true, (509/4000)⟩, ⟨358, true, (143813/1000000)⟩, ⟨15, true, (15141/125000)⟩, ⟨18, true, (183587/1000000)⟩, ⟨568, true, (10151/31250)⟩, ⟨279, true, (30713/100000)⟩, ⟨258, true, (72457/200000)⟩, ⟨13, true, (151443/500000)⟩, ⟨39, true, (60911/200000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 28, 30, 34, 37, 38, 40, 43, 46, 50, 52, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [45, 4, 71, 73, 74, 16], ⟨56, true, (184103/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [46, 5, 72, 74, 47, 25], ⟨356, false, (6733/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [47, 6, 73, 75, 27, 61, 13], ⟨156, true, (209979/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [44, 60, 68, 73, 31, 59, 3], ⟨679, true, (25001/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 12, 67, 74, 80, 34, 76], ⟨16, true, (59977/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [7, 11, 69, 70, 14, 66, 24], ⟨346, true, (1779/10000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [4, 57, 27, 64, 80, 5], ⟨57, true, (15161/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [5, 58, 28, 65, 37, 32, 2], ⟨17, true, (1519/10000)⟩⟩]
def state15 : List Endpoint := [⟨17, true, (1519/10000)⟩, ⟨57, true, (15161/100000)⟩, ⟨346, true, (1779/10000)⟩, ⟨16, true, (59977/500000)⟩, ⟨679, true, (25001/200000)⟩, ⟨156, true, (209979/1000000)⟩, ⟨356, false, (6733/12500)⟩, ⟨56, true, (184103/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 59, 29, 66, 67, 5], ⟨157, true, (56631/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 0, 62, 64, 26, 83, 39], ⟨37, true, (95117/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [42, 1, 63, 65, 33, 26, 36], ⟨78, true, (36513/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [43, 2, 64, 66, 79, 40, 24], ⟨278, true, (2359/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [44, 3, 65, 67, 15, 39, 30], ⟨678, true, (78691/500000)⟩⟩, ⟨.polynomial 46, [86, 35, 7], ⟨34, true, (364331/1000000)⟩⟩, ⟨.polynomial 47, [87, 9, 71], ⟨13, true, (152977/500000)⟩⟩, ⟨.polynomial 48, [88, 86, 19], ⟨38, true, (170633/500000)⟩⟩]
def state16 : List Endpoint := [⟨38, true, (170633/500000)⟩, ⟨13, true, (152977/500000)⟩, ⟨34, true, (364331/1000000)⟩, ⟨678, true, (78691/500000)⟩, ⟨278, true, (2359/12500)⟩, ⟨78, true, (36513/200000)⟩, ⟨37, true, (95117/250000)⟩, ⟨157, true, (56631/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 49, [36, 9, 71], ⟨45, true, (23263/62500)⟩⟩, ⟨.polynomial 65, [10, 6, 67], ⟨58, true, (17087/40000)⟩⟩, ⟨.polynomial 0, [85, 83, 15], ⟨125, true, (395979/1000000)⟩⟩, ⟨.polynomial 50, [85, 7, 69], ⟨258, true, (1171/3125)⟩⟩, ⟨.polynomial 52, [85, 84, 26], ⟨127, true, (69473/200000)⟩⟩, ⟨.polynomial 53, [85, 84, 17], ⟨279, true, (62201/200000)⟩⟩, ⟨.polynomial 55, [77, 75, 13], ⟨145, true, (149631/500000)⟩⟩, ⟨.polynomial 56, [74, 73, 10], ⟨568, true, (171691/500000)⟩⟩]
def state17 : List Endpoint := [⟨568, true, (171691/500000)⟩, ⟨145, true, (149631/500000)⟩, ⟨279, true, (62201/200000)⟩, ⟨127, true, (69473/200000)⟩, ⟨258, true, (1171/3125)⟩, ⟨125, true, (395979/1000000)⟩, ⟨58, true, (17087/40000)⟩, ⟨45, true, (23263/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 57, [10, 49, 9, 7, 70], ⟨14, true, (46511/250000)⟩⟩, ⟨.polynomial 58, [10, 7, 9, 50, 71], ⟨18, true, (50639/250000)⟩⟩, ⟨.polynomial 1, [100, 98, 11, 36, 70], ⟨15, true, (63229/500000)⟩⟩, ⟨.polynomial 2, [101, 98, 100, 9, 72], ⟨56, true, (189051/1000000)⟩⟩, ⟨.polynomial 59, [12, 38, 59, 10, 74], ⟨89, true, (203633/1000000)⟩⟩, ⟨.polynomial 3, [103, 89, 13, 91, 76], ⟨358, true, (29583/200000)⟩⟩, ⟨.polynomial 5, [91, 84, 90, 7, 67], ⟨148, true, (63177/500000)⟩⟩, ⟨.polynomial 60, [105, 82, 3, 89, 29], ⟨57, true, (9529/62500)⟩⟩]
def state18 : List Endpoint := [⟨57, true, (9529/62500)⟩, ⟨148, true, (63177/500000)⟩, ⟨358, true, (29583/200000)⟩, ⟨89, true, (203633/1000000)⟩, ⟨56, true, (189051/1000000)⟩, ⟨15, true, (63229/500000)⟩, ⟨18, true, (50639/250000)⟩, ⟨14, true, (46511/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨57, true, (9529/62500)⟩, ⟨148, true, (63177/500000)⟩, ⟨358, true, (29583/200000)⟩, ⟨89, true, (203633/1000000)⟩, ⟨56, true, (189051/1000000)⟩, ⟨15, true, (63229/500000)⟩, ⟨18, true, (50639/250000)⟩, ⟨14, true, (46511/250000)⟩, ⟨568, true, (171691/500000)⟩, ⟨279, true, (62201/200000)⟩, ⟨127, true, (69473/200000)⟩, ⟨258, true, (1171/3125)⟩, ⟨125, true, (395979/1000000)⟩, ⟨58, true, (17087/40000)⟩, ⟨38, true, (170633/500000)⟩, ⟨13, true, (152977/500000)⟩, ⟨78, true, (36513/200000)⟩, ⟨37, true, (95117/250000)⟩, ⟨157, true, (56631/500000)⟩, ⟨17, true, (1519/10000)⟩, ⟨346, true, (1779/10000)⟩, ⟨16, true, (59977/500000)⟩, ⟨478, true, (387/4000)⟩, ⟨56, false, (6316/15625)⟩, ⟨146, true, (102001/500000)⟩, ⟨356, true, (88021/250000)⟩, ⟨259, true, (178613/500000)⟩, ⟨235, true, (410861/1000000)⟩, ⟨347, true, (6957/50000)⟩, ⟨39, true, (60911/200000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 21, 22, 23, 24, 26, 27, 33, 37, 39, 44, 46, 47, 51, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 10, [15, 50, 69, 56, 41], ⟨139, true, (110793/1000000)⟩⟩, ⟨.polynomial 66, [71, 9, 69, 26, 24], ⟨368, true, (80003/500000)⟩⟩, ⟨.polynomial 11, [16, 54, 15, 59, 35], ⟨48, true, (136319/1000000)⟩⟩, ⟨.polynomial 61, [67, 17, 11, 77, 14, 73, 47], ⟨268, true, (116001/1000000)⟩⟩, ⟨.polynomial 62, [62, 72, 5, 74, 61, 25, 35], ⟨46, true, (93899/1000000)⟩⟩, ⟨.polynomial 13, [69, 8, 65, 18, 31, 73, 51], ⟨569, true, (183497/1000000)⟩⟩, ⟨.polynomial 14, [67, 9, 15, 74, 66, 22, 52], ⟨679, true, (32371/250000)⟩⟩, ⟨.polynomial 16, [58, 18, 29, 19, 8, 70, 44], ⟨178, true, (123059/1000000)⟩⟩]
def state19 : List Endpoint := [⟨178, true, (123059/1000000)⟩, ⟨679, true, (32371/250000)⟩, ⟨569, true, (183497/1000000)⟩, ⟨46, true, (93899/1000000)⟩, ⟨268, true, (116001/1000000)⟩, ⟨48, true, (136319/1000000)⟩, ⟨368, true, (80003/500000)⟩, ⟨139, true, (110793/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 18, [35, 59, 63, 74, 71, 66, 38], ⟨237, true, (22809/100000)⟩⟩, ⟨.polynomial 20, [34, 60, 58, 67, 64, 33, 39], ⟨367, true, (85147/500000)⟩⟩, ⟨.polynomial 21, [81, 61, 15, 38, 25, 63, 44], ⟨47, true, (130213/1000000)⟩⟩, ⟨.polynomial 22, [82, 33, 13, 0, 25, 64, 51], ⟨347, true, (143041/1000000)⟩⟩, ⟨.polynomial 25, [68, 80, 17, 10, 27, 20, 56], ⟨168, true, (98181/500000)⟩⟩, ⟨.polynomial 63, [83, 8, 33], ⟨34, true, (364799/1000000)⟩⟩, ⟨.polynomial 29, [84, 82, 12], ⟨38, true, (173003/500000)⟩⟩, ⟨.polynomial 30, [15, 31, 63], ⟨58, true, (428029/1000000)⟩⟩]
def state20 : List Endpoint := [⟨58, true, (428029/1000000)⟩, ⟨38, true, (173003/500000)⟩, ⟨34, true, (364799/1000000)⟩, ⟨168, true, (98181/500000)⟩, ⟨347, true, (143041/1000000)⟩, ⟨47, true, (130213/1000000)⟩, ⟨367, true, (85147/500000)⟩, ⟨237, true, (22809/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [7, 79, 71], ⟨235, true, (41409/100000)⟩⟩, ⟨.polynomial 33, [81, 77, 11], ⟨259, true, (369497/1000000)⟩⟩, ⟨.polynomial 36, [80, 14, 5], ⟨128, true, (405363/1000000)⟩⟩, ⟨.polynomial 37, [80, 79, 12], ⟨279, true, (78871/250000)⟩⟩, ⟨.polynomial 38, [75, 10, 69], ⟨356, true, (178147/500000)⟩⟩, ⟨.polynomial 39, [39, 69, 13], ⟨158, true, (329321/1000000)⟩⟩, ⟨.polynomial 64, [4, 69], ⟨59, true, (8117/62500)⟩⟩, ⟨.polynomial 42, [6, 60], ⟨234, true, (134791/1000000)⟩⟩]
def state21 : List Endpoint := [⟨234, true, (134791/1000000)⟩, ⟨59, true, (8117/62500)⟩, ⟨158, true, (329321/1000000)⟩, ⟨356, true, (178147/500000)⟩, ⟨279, true, (78871/250000)⟩, ⟨128, true, (405363/1000000)⟩, ⟨259, true, (369497/1000000)⟩, ⟨235, true, (41409/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 43, [3, 56], ⟨369, true, (26019/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 21, 93, 97, 32, 91, 26], ⟨146, true, (207123/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [72, 22, 94, 98, 45, 36, 18], ⟨167, true, (85699/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [71, 6, 31, 97, 71], ⟨56, false, (200007/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [72, 7, 32, 98, 13, 30], ⟨368, true, (3227/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 8, 33, 99, 26, 86, 81], ⟨468, true, (27793/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 9, 34, 100, 99, 29, 80], ⟨169, true, (303/3125)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,1, false⟩, [75, 86, 31, 48, 104, 70, 67], ⟨127, false, (677911/1000000)⟩⟩]
def state22 : List Endpoint := [⟨127, false, (677911/1000000)⟩, ⟨169, true, (303/3125)⟩, ⟨468, true, (27793/250000)⟩, ⟨368, true, (3227/20000)⟩, ⟨56, false, (200007/500000)⟩, ⟨167, true, (85699/500000)⟩, ⟨146, true, (207123/1000000)⟩, ⟨369, true, (26019/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [76, 87, 32, 49, 29, 89, 84], ⟨478, true, (97743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [76, 4, 101, 103, 104, 17], ⟨56, true, (37839/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [77, 5, 102, 104, 78, 36], ⟨356, false, (134487/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [78, 6, 103, 105, 40, 91, 13], ⟨156, true, (53637/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [74, 11, 96, 103, 109, 51, 105], ⟨16, true, (30087/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [5, 10, 98, 99, 13, 95, 25], ⟨346, true, (35843/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 87, 28, 93, 109, 4], ⟨57, true, (76343/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [4, 88, 29, 94, 54, 44, 2], ⟨17, true, (154369/1000000)⟩⟩]
def state23 : List Endpoint := [⟨17, true, (154369/1000000)⟩, ⟨57, true, (76343/500000)⟩, ⟨346, true, (35843/200000)⟩, ⟨16, true, (30087/250000)⟩, ⟨156, true, (53637/250000)⟩, ⟨356, false, (134487/250000)⟩, ⟨56, true, (37839/200000)⟩, ⟨478, true, (97743/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨17, true, (154369/1000000)⟩, ⟨57, true, (76343/500000)⟩, ⟨346, true, (35843/200000)⟩, ⟨16, true, (30087/250000)⟩, ⟨156, true, (53637/250000)⟩, ⟨356, false, (134487/250000)⟩, ⟨478, true, (97743/1000000)⟩, ⟨169, true, (303/3125)⟩, ⟨468, true, (27793/250000)⟩, ⟨368, true, (3227/20000)⟩, ⟨56, false, (200007/500000)⟩, ⟨167, true, (85699/500000)⟩, ⟨146, true, (207123/1000000)⟩, ⟨59, true, (8117/62500)⟩, ⟨356, true, (178147/500000)⟩, ⟨279, true, (78871/250000)⟩, ⟨128, true, (405363/1000000)⟩, ⟨259, true, (369497/1000000)⟩, ⟨235, true, (41409/100000)⟩, ⟨58, true, (428029/1000000)⟩, ⟨34, true, (364799/1000000)⟩, ⟨168, true, (98181/500000)⟩, ⟨347, true, (143041/1000000)⟩, ⟨47, true, (130213/1000000)⟩, ⟨367, true, (85147/500000)⟩, ⟨46, true, (93899/1000000)⟩, ⟨48, true, (136319/1000000)⟩, ⟨15, true, (63229/500000)⟩, ⟨18, true, (50639/250000)⟩, ⟨568, true, (171691/500000)⟩, ⟨258, true, (1171/3125)⟩, ⟨13, true, (152977/500000)⟩, ⟨39, true, (60911/200000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 35, 37, 45, 46, 48, 51, 55, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [5, 51, 24, 57, 58, 4], ⟨157, true, (114197/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [34, 0, 54, 56, 21, 74, 32], ⟨37, true, (191919/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [35, 1, 55, 57, 28, 21, 30], ⟨78, true, (49221/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [36, 2, 56, 58, 70, 33, 19], ⟨278, true, (2419/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [37, 3, 57, 59, 12, 33, 25], ⟨678, true, (164877/1000000)⟩⟩, ⟨.polynomial 46, [77, 30, 7], ⟨34, true, (183057/500000)⟩⟩, ⟨.polynomial 47, [78, 9, 62], ⟨13, true, (76587/250000)⟩⟩, ⟨.polynomial 48, [79, 77, 16], ⟨38, true, (6947/20000)⟩⟩]
def state24 : List Endpoint := [⟨38, true, (6947/20000)⟩, ⟨13, true, (76587/250000)⟩, ⟨34, true, (183057/500000)⟩, ⟨678, true, (164877/1000000)⟩, ⟨278, true, (2419/12500)⟩, ⟨78, true, (49221/250000)⟩, ⟨37, true, (191919/500000)⟩, ⟨157, true, (114197/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 49, [31, 9, 63], ⟨45, true, (375899/1000000)⟩⟩, ⟨.polynomial 65, [10, 6, 59], ⟨58, true, (44257/100000)⟩⟩, ⟨.polynomial 0, [76, 74, 14], ⟨125, true, (100137/250000)⟩⟩, ⟨.polynomial 50, [76, 7, 61], ⟨258, true, (1186/3125)⟩⟩, ⟨.polynomial 52, [76, 75, 23], ⟨127, true, (178699/500000)⟩⟩, ⟨.polynomial 55, [68, 66, 12], ⟨145, true, (300197/1000000)⟩⟩, ⟨.polynomial 56, [65, 64, 9], ⟨568, true, (350877/1000000)⟩⟩, ⟨.polynomial 57, [9, 42, 8, 6, 61], ⟨14, true, (1901/10000)⟩⟩]
def state25 : List Endpoint := [⟨14, true, (1901/10000)⟩, ⟨568, true, (350877/1000000)⟩, ⟨145, true, (300197/1000000)⟩, ⟨127, true, (178699/500000)⟩, ⟨258, true, (1186/3125)⟩, ⟨125, true, (100137/250000)⟩, ⟨58, true, (44257/100000)⟩, ⟨45, true, (375899/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 58, [9, 6, 8, 43, 62], ⟨18, true, (42271/200000)⟩⟩, ⟨.polynomial 1, [90, 88, 10, 30, 61], ⟨15, true, (128141/1000000)⟩⟩, ⟨.polynomial 2, [91, 88, 90, 8, 63], ⟨56, true, (191647/1000000)⟩⟩, ⟨.polynomial 59, [11, 32, 51, 9, 65], ⟨89, true, (211817/1000000)⟩⟩, ⟨.polynomial 3, [93, 79, 12, 81, 67], ⟨358, true, (37271/250000)⟩⟩, ⟨.polynomial 5, [81, 75, 80, 7, 58], ⟨148, true, (126511/1000000)⟩⟩, ⟨.polynomial 60, [95, 73, 3, 79, 27], ⟨57, true, (153109/1000000)⟩⟩, ⟨.polynomial 10, [16, 75, 94, 81, 66], ⟨139, true, (110851/1000000)⟩⟩]
def state26 : List Endpoint := [⟨139, true, (110851/1000000)⟩, ⟨57, true, (153109/1000000)⟩, ⟨148, true, (126511/1000000)⟩, ⟨358, true, (37271/250000)⟩, ⟨89, true, (211817/1000000)⟩, ⟨56, true, (191647/1000000)⟩, ⟨15, true, (128141/1000000)⟩, ⟨18, true, (42271/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 66, [96, 9, 94, 38, 34], ⟨368, true, (164411/1000000)⟩⟩, ⟨.polynomial 11, [17, 79, 15, 84, 60], ⟨48, true, (14013/100000)⟩⟩, ⟨.polynomial 61, [92, 18, 11, 102, 14, 98, 72], ⟨268, true, (59007/500000)⟩⟩, ⟨.polynomial 62, [87, 97, 5, 99, 86, 30, 61], ⟨46, true, (93973/1000000)⟩⟩, ⟨.polynomial 13, [94, 8, 90, 18, 45, 98, 76], ⟨569, true, (38031/200000)⟩⟩, ⟨.polynomial 14, [92, 9, 44, 99, 91, 26, 77], ⟨679, true, (26899/200000)⟩⟩, ⟨.polynomial 67, [86, 47, 37, 48, 6, 96, 68], ⟨369, true, (104921/1000000)⟩⟩, ⟨.polynomial 16, [84, 19, 37, 20, 9, 96, 70], ⟨178, true, (7809/62500)⟩⟩]
def state27 : List Endpoint := [⟨178, true, (7809/62500)⟩, ⟨369, true, (104921/1000000)⟩, ⟨679, true, (26899/200000)⟩, ⟨569, true, (38031/200000)⟩, ⟨46, true, (93973/1000000)⟩, ⟨268, true, (59007/500000)⟩, ⟨48, true, (14013/100000)⟩, ⟨368, true, (164411/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨178, true, (7809/62500)⟩, ⟨369, true, (104921/1000000)⟩, ⟨679, true, (26899/200000)⟩, ⟨569, true, (38031/200000)⟩, ⟨46, true, (93973/1000000)⟩, ⟨268, true, (59007/500000)⟩, ⟨48, true, (14013/100000)⟩, ⟨368, true, (164411/1000000)⟩, ⟨139, true, (110851/1000000)⟩, ⟨57, true, (153109/1000000)⟩, ⟨148, true, (126511/1000000)⟩, ⟨358, true, (37271/250000)⟩, ⟨56, true, (191647/1000000)⟩, ⟨15, true, (128141/1000000)⟩, ⟨18, true, (42271/200000)⟩, ⟨14, true, (1901/10000)⟩, ⟨568, true, (350877/1000000)⟩, ⟨127, true, (178699/500000)⟩, ⟨258, true, (1186/3125)⟩, ⟨125, true, (100137/250000)⟩, ⟨38, true, (6947/20000)⟩, ⟨13, true, (76587/250000)⟩, ⟨78, true, (49221/250000)⟩, ⟨37, true, (191919/500000)⟩, ⟨157, true, (114197/1000000)⟩, ⟨17, true, (154369/1000000)⟩, ⟨346, true, (35843/200000)⟩, ⟨478, true, (97743/1000000)⟩, ⟨146, true, (207123/1000000)⟩, ⟨356, true, (178147/500000)⟩, ⟨235, true, (41409/100000)⟩, ⟨347, true, (143041/1000000)⟩, ⟨39, true, (60911/200000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 24, 25, 29, 30, 31, 32, 34, 38, 44, 46, 50, 54, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 18, [30, 53, 57, 68, 65, 60, 33], ⟨237, true, (57159/250000)⟩⟩, ⟨.polynomial 20, [30, 54, 52, 61, 58, 29, 34], ⟨367, true, (34307/200000)⟩⟩, ⟨.polynomial 21, [75, 55, 15, 33, 23, 57, 38], ⟨47, true, (1639/12500)⟩⟩, ⟨.polynomial 22, [76, 30, 14, 0, 23, 58, 45], ⟨347, true, (144909/1000000)⟩⟩, ⟨.polynomial 25, [62, 74, 17, 11, 25, 20, 50], ⟨168, true, (200207/1000000)⟩⟩, ⟨.polynomial 63, [77, 9, 31], ⟨34, true, (91547/250000)⟩⟩, ⟨.polynomial 29, [78, 76, 13], ⟨38, true, (350411/1000000)⟩⟩, ⟨.polynomial 30, [16, 29, 57], ⟨58, true, (442993/1000000)⟩⟩]
def state28 : List Endpoint := [⟨58, true, (442993/1000000)⟩, ⟨38, true, (350411/1000000)⟩, ⟨34, true, (91547/250000)⟩, ⟨168, true, (200207/1000000)⟩, ⟨347, true, (144909/1000000)⟩, ⟨47, true, (1639/12500)⟩, ⟨367, true, (34307/200000)⟩, ⟨237, true, (57159/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 31, [7, 73, 65], ⟨235, true, (103659/250000)⟩⟩, ⟨.polynomial 33, [75, 71, 12], ⟨259, true, (75231/200000)⟩⟩, ⟨.polynomial 36, [74, 15, 5], ⟨128, true, (411221/1000000)⟩⟩, ⟨.polynomial 37, [74, 73, 13], ⟨279, true, (64099/200000)⟩⟩, ⟨.polynomial 38, [69, 10, 63], ⟨356, true, (71507/200000)⟩⟩, ⟨.polynomial 39, [37, 63, 13], ⟨158, true, (332141/1000000)⟩⟩, ⟨.polynomial 64, [4, 63], ⟨59, true, (33053/250000)⟩⟩, ⟨.polynomial 42, [6, 54], ⟨234, true, (134969/1000000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (134969/1000000)⟩, ⟨59, true, (33053/250000)⟩, ⟨158, true, (332141/1000000)⟩, ⟨356, true, (71507/200000)⟩, ⟨279, true, (64099/200000)⟩, ⟨128, true, (411221/1000000)⟩, ⟨259, true, (75231/200000)⟩, ⟨235, true, (103659/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [64, 21, 86, 90, 31, 84, 26], ⟨146, true, (20841/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [65, 22, 87, 91, 30, 36, 3], ⟨156, true, (216619/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [66, 23, 88, 92, 43, 35, 18], ⟨167, true, (3501/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [65, 6, 31, 91, 65], ⟨56, false, (398773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 7, 32, 92, 26, 79, 74], ⟨468, true, (2821/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 8, 33, 93, 92, 29, 73], ⟨169, true, (24257/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,1, false⟩, [68, 79, 31, 45, 97, 63, 60], ⟨127, false, (42361/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [69, 80, 32, 46, 29, 82, 77], ⟨478, true, (1227/12500)⟩⟩]
def state30 : List Endpoint := [⟨478, true, (1227/12500)⟩, ⟨127, false, (42361/62500)⟩, ⟨169, true, (24257/250000)⟩, ⟨468, true, (2821/25000)⟩, ⟨56, false, (398773/1000000)⟩, ⟨167, true, (3501/20000)⟩, ⟨156, true, (216619/1000000)⟩, ⟨146, true, (20841/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [69, 31, 94, 96, 97, 16], ⟨56, true, (95859/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [70, 32, 95, 97, 71, 36], ⟨356, false, (537751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [66, 27, 88, 95, 101, 47, 97], ⟨16, true, (60199/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [4, 8, 90, 91, 11, 87, 23], ⟨346, true, (179609/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 79, 26, 85, 101, 3], ⟨57, true, (76589/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [3, 80, 27, 86, 50, 42, 2], ⟨17, true, (77513/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [4, 81, 28, 87, 88, 12], ⟨157, true, (114597/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 0, 84, 86, 25, 104, 52], ⟨37, true, (12013/31250)⟩⟩]
def state31 : List Endpoint := [⟨37, true, (12013/31250)⟩, ⟨157, true, (114597/1000000)⟩, ⟨17, true, (77513/500000)⟩, ⟨57, true, (76589/500000)⟩, ⟨346, true, (179609/1000000)⟩, ⟨16, true, (60199/500000)⟩, ⟨356, false, (537751/1000000)⟩, ⟨56, true, (95859/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨37, true, (12013/31250)⟩, ⟨157, true, (114597/1000000)⟩, ⟨17, true, (77513/500000)⟩, ⟨57, true, (76589/500000)⟩, ⟨346, true, (179609/1000000)⟩, ⟨16, true, (60199/500000)⟩, ⟨356, false, (537751/1000000)⟩, ⟨478, true, (1227/12500)⟩, ⟨169, true, (24257/250000)⟩, ⟨468, true, (2821/25000)⟩, ⟨56, false, (398773/1000000)⟩, ⟨167, true, (3501/20000)⟩, ⟨156, true, (216619/1000000)⟩, ⟨146, true, (20841/100000)⟩, ⟨59, true, (33053/250000)⟩, ⟨356, true, (71507/200000)⟩, ⟨279, true, (64099/200000)⟩, ⟨128, true, (411221/1000000)⟩, ⟨259, true, (75231/200000)⟩, ⟨235, true, (103659/250000)⟩, ⟨58, true, (442993/1000000)⟩, ⟨38, true, (350411/1000000)⟩, ⟨168, true, (200207/1000000)⟩, ⟨347, true, (144909/1000000)⟩, ⟨47, true, (1639/12500)⟩, ⟨46, true, (93973/1000000)⟩, ⟨48, true, (14013/100000)⟩, ⟨15, true, (128141/1000000)⟩, ⟨18, true, (42271/200000)⟩, ⟨568, true, (350877/1000000)⟩, ⟨258, true, (1186/3125)⟩, ⟨39, true, (60911/200000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨15, false, (39450144273/62500000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 36, 38, 45, 46, 48, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [32, 1, 52, 54, 26, 20, 28], ⟨78, true, (101713/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [33, 2, 53, 55, 67, 31, 18], ⟨278, true, (48831/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [34, 3, 54, 56, 11, 31, 24], ⟨678, true, (167899/1000000)⟩⟩, ⟨.polynomial 46, [74, 28, 7], ⟨34, true, (183291/500000)⟩⟩, ⟨.polynomial 47, [75, 9, 59], ⟨13, true, (153199/500000)⟩⟩, ⟨.polynomial 49, [29, 8, 59], ⟨45, true, (188649/500000)⟩⟩, ⟨.polynomial 65, [9, 5, 55], ⟨58, true, (112401/250000)⟩⟩, ⟨.polynomial 0, [72, 70, 19], ⟨125, true, (402619/1000000)⟩⟩]
def state32 : List Endpoint := [⟨125, true, (402619/1000000)⟩, ⟨58, true, (112401/250000)⟩, ⟨45, true, (188649/500000)⟩, ⟨13, true, (153199/500000)⟩, ⟨34, true, (183291/500000)⟩, ⟨678, true, (167899/1000000)⟩, ⟨278, true, (48831/250000)⟩, ⟨78, true, (101713/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 50, [72, 6, 57], ⟨258, true, (95331/250000)⟩⟩, ⟨.polynomial 52, [72, 71, 20], ⟨127, true, (7221/20000)⟩⟩, ⟨.polynomial 55, [64, 62, 11], ⟨145, true, (300597/1000000)⟩⟩, ⟨.polynomial 56, [61, 60, 8], ⟨568, true, (353899/1000000)⟩⟩, ⟨.polynomial 57, [8, 39, 7, 6, 57], ⟨14, true, (191423/1000000)⟩⟩, ⟨.polynomial 58, [8, 6, 34, 40, 58], ⟨18, true, (53767/250000)⟩⟩, ⟨.polynomial 1, [86, 84, 9, 28, 57], ⟨15, true, (12903/100000)⟩⟩, ⟨.polynomial 2, [87, 84, 86, 8, 59], ⟨56, true, (192833/1000000)⟩⟩]
def state33 : List Endpoint := [⟨56, true, (192833/1000000)⟩, ⟨15, true, (12903/100000)⟩, ⟨18, true, (53767/250000)⟩, ⟨14, true, (191423/1000000)⟩, ⟨568, true, (353899/1000000)⟩, ⟨145, true, (300597/1000000)⟩, ⟨127, true, (7221/20000)⟩, ⟨258, true, (95331/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 59, [37, 30, 47, 9, 61], ⟨89, true, (53943/250000)⟩⟩, ⟨.polynomial 3, [89, 75, 38, 77, 63], ⟨358, true, (149673/1000000)⟩⟩, ⟨.polynomial 5, [77, 71, 76, 7, 54], ⟨148, true, (126579/1000000)⟩⟩, ⟨.polynomial 60, [91, 69, 3, 75, 25], ⟨57, true, (153371/1000000)⟩⟩, ⟨.polynomial 10, [15, 71, 90, 77, 62], ⟨139, true, (110859/1000000)⟩⟩, ⟨.polynomial 66, [92, 9, 90, 36, 31], ⟨368, true, (165917/1000000)⟩⟩, ⟨.polynomial 11, [43, 75, 15, 80, 56], ⟨48, true, (887/6250)⟩⟩, ⟨.polynomial 61, [88, 44, 11, 98, 14, 94, 68], ⟨268, true, (118877/1000000)⟩⟩]
def state34 : List Endpoint := [⟨268, true, (118877/1000000)⟩, ⟨48, true, (887/6250)⟩, ⟨368, true, (165917/1000000)⟩, ⟨139, true, (110859/1000000)⟩, ⟨57, true, (153371/1000000)⟩, ⟨148, true, (126579/1000000)⟩, ⟨358, true, (149673/1000000)⟩, ⟨89, true, (53943/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 62, [83, 93, 5, 95, 82, 29, 57], ⟨46, true, (93989/1000000)⟩⟩, ⟨.polynomial 13, [90, 8, 86, 18, 43, 94, 72], ⟨569, true, (193433/1000000)⟩⟩, ⟨.polynomial 14, [88, 9, 42, 95, 87, 25, 73], ⟨679, true, (1099/8000)⟩⟩, ⟨.polynomial 67, [82, 45, 35, 46, 6, 92, 64], ⟨369, true, (26447/250000)⟩⟩, ⟨.polynomial 16, [80, 19, 35, 20, 9, 92, 66], ⟨178, true, (125733/1000000)⟩⟩, ⟨.polynomial 18, [48, 81, 85, 96, 93, 88, 61], ⟨237, true, (228729/1000000)⟩⟩, ⟨.polynomial 20, [45, 82, 80, 89, 86, 43, 62], ⟨367, true, (171963/1000000)⟩⟩, ⟨.polynomial 21, [103, 83, 16, 54, 26, 85, 66], ⟨47, true, (131559/1000000)⟩⟩]
def state35 : List Endpoint := [⟨47, true, (131559/1000000)⟩, ⟨367, true, (171963/1000000)⟩, ⟨237, true, (228729/1000000)⟩, ⟨178, true, (125733/1000000)⟩, ⟨369, true, (26447/250000)⟩, ⟨679, true, (1099/8000)⟩, ⟨569, true, (193433/1000000)⟩, ⟨46, true, (93989/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨47, true, (131559/1000000)⟩, ⟨367, true, (171963/1000000)⟩, ⟨237, true, (228729/1000000)⟩, ⟨178, true, (125733/1000000)⟩, ⟨369, true, (26447/250000)⟩, ⟨679, true, (1099/8000)⟩, ⟨569, true, (193433/1000000)⟩, ⟨46, true, (93989/1000000)⟩, ⟨268, true, (118877/1000000)⟩, ⟨48, true, (887/6250)⟩, ⟨368, true, (165917/1000000)⟩, ⟨57, true, (153371/1000000)⟩, ⟨148, true, (126579/1000000)⟩, ⟨358, true, (149673/1000000)⟩, ⟨56, true, (192833/1000000)⟩, ⟨15, true, (12903/100000)⟩, ⟨18, true, (53767/250000)⟩, ⟨14, true, (191423/1000000)⟩, ⟨568, true, (353899/1000000)⟩, ⟨127, true, (7221/20000)⟩, ⟨258, true, (95331/250000)⟩, ⟨125, true, (402619/1000000)⟩, ⟨13, true, (153199/500000)⟩, ⟨78, true, (101713/500000)⟩, ⟨37, true, (12013/31250)⟩, ⟨157, true, (114597/1000000)⟩, ⟨17, true, (77513/500000)⟩, ⟨346, true, (179609/1000000)⟩, ⟨478, true, (1227/12500)⟩, ⟨38, true, (350411/1000000)⟩, ⟨39, true, (60911/200000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (724173/1000000)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 27, 31, 32, 33, 34, 36, 39, 53, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 22, [70, 28, 13, 0, 29, 52, 40], ⟨347, true, (145777/1000000)⟩⟩, ⟨.polynomial 25, [56, 68, 16, 11, 23, 19, 44], ⟨168, true, (201719/1000000)⟩⟩, ⟨.polynomial 63, [71, 9, 29], ⟨34, true, (183299/500000)⟩⟩, ⟨.polynomial 29, [72, 70, 13], ⟨38, true, (351917/1000000)⟩⟩, ⟨.polynomial 30, [15, 27, 51], ⟨58, true, (449797/1000000)⟩⟩, ⟨.polynomial 31, [7, 67, 59], ⟨235, true, (414729/1000000)⟩⟩, ⟨.polynomial 33, [69, 65, 12], ⟨259, true, (379433/1000000)⟩⟩, ⟨.polynomial 36, [68, 15, 5], ⟨128, true, (103399/250000)⟩⟩]
def state36 : List Endpoint := [⟨128, true, (103399/250000)⟩, ⟨259, true, (379433/1000000)⟩, ⟨235, true, (414729/1000000)⟩, ⟨58, true, (449797/1000000)⟩, ⟨38, true, (351917/1000000)⟩, ⟨34, true, (183299/500000)⟩, ⟨168, true, (201719/1000000)⟩, ⟨347, true, (145777/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 37, [68, 67, 13], ⟨279, true, (2587/8000)⟩⟩, ⟨.polynomial 38, [63, 10, 57], ⟨356, true, (357963/1000000)⟩⟩, ⟨.polynomial 39, [35, 57, 13], ⟨158, true, (33333/100000)⟩⟩, ⟨.polynomial 64, [4, 57], ⟨59, true, (33341/250000)⟩⟩, ⟨.polynomial 42, [6, 49], ⟨234, true, (134999/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 21, 80, 84, 30, 78, 25], ⟨146, true, (208873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [59, 22, 81, 85, 29, 35, 3], ⟨156, true, (217783/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [60, 23, 82, 86, 41, 34, 18], ⟨167, true, (17639/100000)⟩⟩]
def state37 : List Endpoint := [⟨167, true, (17639/100000)⟩, ⟨156, true, (217783/1000000)⟩, ⟨146, true, (208873/1000000)⟩, ⟨234, true, (134999/1000000)⟩, ⟨59, true, (33341/250000)⟩, ⟨158, true, (33333/100000)⟩, ⟨356, true, (357963/1000000)⟩, ⟨279, true, (2587/8000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [59, 6, 30, 85, 59], ⟨56, false, (79669/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 7, 31, 86, 26, 73, 68], ⟨468, true, (56809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,1, false⟩, [61, 72, 29, 42, 90, 57, 54], ⟨127, false, (338861/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [62, 73, 30, 43, 28, 75, 70], ⟨478, true, (24589/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [62, 30, 87, 89, 90, 15], ⟨56, true, (96433/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [63, 31, 88, 90, 64, 34], ⟨356, false, (537651/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [60, 26, 81, 88, 94, 44, 90], ⟨16, true, (24081/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [4, 7, 83, 84, 10, 80, 22], ⟨346, true, (179753/1000000)⟩⟩]
def state38 : List Endpoint := [⟨346, true, (179753/1000000)⟩, ⟨16, true, (24081/200000)⟩, ⟨356, false, (537651/1000000)⟩, ⟨56, true, (96433/500000)⟩, ⟨478, true, (24589/250000)⟩, ⟨127, false, (338861/500000)⟩, ⟨468, true, (56809/500000)⟩, ⟨56, false, (79669/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 72, 25, 78, 94, 3], ⟨57, true, (30681/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [3, 73, 26, 79, 47, 40, 2], ⟨17, true, (31067/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [4, 74, 27, 80, 81, 11], ⟨157, true, (5741/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 0, 77, 79, 24, 97, 49], ⟨37, true, (384557/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [59, 1, 78, 80, 37, 23, 44], ⟨78, true, (20639/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [60, 2, 79, 81, 93, 49, 21], ⟨278, true, (196031/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [61, 3, 80, 82, 12, 48, 28], ⟨678, true, (169181/1000000)⟩⟩, ⟨.polynomial 46, [100, 38, 7], ⟨34, true, (183371/500000)⟩⟩]
def state39 : List Endpoint := [⟨34, true, (183371/500000)⟩, ⟨678, true, (169181/1000000)⟩, ⟨278, true, (196031/1000000)⟩, ⟨78, true, (20639/100000)⟩, ⟨37, true, (384557/1000000)⟩, ⟨157, true, (5741/50000)⟩, ⟨17, true, (31067/200000)⟩, ⟨57, true, (30681/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨34, true, (183371/500000)⟩, ⟨678, true, (169181/1000000)⟩, ⟨278, true, (196031/1000000)⟩, ⟨78, true, (20639/100000)⟩, ⟨37, true, (384557/1000000)⟩, ⟨157, true, (5741/50000)⟩, ⟨17, true, (31067/200000)⟩, ⟨57, true, (30681/200000)⟩, ⟨346, true, (179753/1000000)⟩, ⟨16, true, (24081/200000)⟩, ⟨356, false, (537651/1000000)⟩, ⟨478, true, (24589/250000)⟩, ⟨56, false, (79669/200000)⟩, ⟨167, true, (17639/100000)⟩, ⟨156, true, (217783/1000000)⟩, ⟨146, true, (208873/1000000)⟩, ⟨59, true, (33341/250000)⟩, ⟨356, true, (357963/1000000)⟩, ⟨279, true, (2587/8000)⟩, ⟨259, true, (379433/1000000)⟩, ⟨235, true, (414729/1000000)⟩, ⟨38, true, (351917/1000000)⟩, ⟨347, true, (145777/1000000)⟩, ⟨47, true, (131559/1000000)⟩, ⟨15, true, (12903/100000)⟩, ⟨39, true, (60911/200000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 20, 22, 23, 25, 26, 28, 31, 32, 47, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 47, [62, 9, 47], ⟨13, true, (61281/200000)⟩⟩, ⟨.polynomial 49, [24, 8, 47], ⟨45, true, (94491/250000)⟩⟩, ⟨.polynomial 65, [9, 5, 43], ⟨58, true, (90559/200000)⟩⟩, ⟨.polynomial 0, [60, 58, 17], ⟨125, true, (403783/1000000)⟩⟩, ⟨.polynomial 50, [60, 6, 45], ⟨258, true, (382031/1000000)⟩⟩, ⟨.polynomial 52, [60, 59, 18], ⟨127, true, (36239/100000)⟩⟩, ⟨.polynomial 55, [52, 50, 11], ⟨145, true, (15041/50000)⟩⟩, ⟨.polynomial 56, [49, 48, 8], ⟨568, true, (355181/1000000)⟩⟩]
def state40 : List Endpoint := [⟨568, true, (355181/1000000)⟩, ⟨145, true, (15041/50000)⟩, ⟨127, true, (36239/100000)⟩, ⟨258, true, (382031/1000000)⟩, ⟨125, true, (403783/1000000)⟩, ⟨58, true, (90559/200000)⟩, ⟨45, true, (94491/250000)⟩, ⟨13, true, (61281/200000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 57, [8, 32, 7, 6, 45], ⟨14, true, (96037/500000)⟩⟩, ⟨.polynomial 58, [8, 6, 30, 33, 46], ⟨18, true, (216819/1000000)⟩⟩, ⟨.polynomial 1, [73, 71, 9, 26, 45], ⟨15, true, (25893/200000)⟩⟩, ⟨.polynomial 2, [74, 71, 73, 8, 47], ⟨56, true, (193371/1000000)⟩⟩, ⟨.polynomial 59, [33, 28, 37, 9, 49], ⟨89, true, (54407/250000)⟩⟩, ⟨.polynomial 3, [76, 63, 34, 65, 51], ⟨358, true, (74981/500000)⟩⟩, ⟨.polynomial 5, [65, 59, 64, 7, 44], ⟨148, true, (15827/125000)⟩⟩, ⟨.polynomial 60, [78, 57, 3, 63, 25], ⟨57, true, (38373/250000)⟩⟩]
def state41 : List Endpoint := [⟨57, true, (38373/250000)⟩, ⟨148, true, (15827/125000)⟩, ⟨358, true, (74981/500000)⟩, ⟨89, true, (54407/250000)⟩, ⟨56, true, (193371/1000000)⟩, ⟨15, true, (25893/200000)⟩, ⟨18, true, (216819/1000000)⟩, ⟨14, true, (96037/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 66, [78, 8, 76, 33, 28], ⟨368, true, (83247/500000)⟩⟩, ⟨.polynomial 11, [38, 62, 14, 67, 45], ⟨48, true, (71377/500000)⟩⟩, ⟨.polynomial 61, [75, 39, 10, 84, 13, 80, 55], ⟨268, true, (5963/50000)⟩⟩, ⟨.polynomial 62, [70, 79, 4, 81, 69, 28, 46], ⟨46, true, (18799/200000)⟩⟩, ⟨.polynomial 13, [77, 7, 73, 17, 39, 80, 59], ⟨569, true, (194979/1000000)⟩⟩, ⟨.polynomial 14, [75, 8, 39, 81, 74, 24, 60], ⟨679, true, (27761/200000)⟩⟩, ⟨.polynomial 16, [66, 17, 33, 18, 7, 78, 54], ⟨178, true, (126113/1000000)⟩⟩, ⟨.polynomial 18, [43, 67, 71, 82, 79, 74, 49], ⟨237, true, (45749/200000)⟩⟩]
def state42 : List Endpoint := [⟨237, true, (45749/200000)⟩, ⟨178, true, (126113/1000000)⟩, ⟨679, true, (27761/200000)⟩, ⟨569, true, (194979/1000000)⟩, ⟨46, true, (18799/200000)⟩, ⟨268, true, (5963/50000)⟩, ⟨48, true, (71377/500000)⟩, ⟨368, true, (83247/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 20, [41, 68, 66, 75, 72, 39, 50], ⟨367, true, (172113/1000000)⟩⟩, ⟨.polynomial 21, [88, 69, 14, 47, 24, 71, 54], ⟨47, true, (65883/500000)⟩⟩, ⟨.polynomial 22, [89, 37, 12, 0, 47, 72, 60], ⟨347, true, (29239/200000)⟩⟩, ⟨.polynomial 25, [76, 87, 16, 10, 26, 19, 64], ⟨168, true, (202357/1000000)⟩⟩, ⟨.polynomial 63, [90, 8, 36], ⟨34, true, (91687/250000)⟩⟩, ⟨.polynomial 29, [91, 89, 12], ⟨38, true, (176247/500000)⟩⟩, ⟨.polynomial 30, [14, 33, 71], ⟨58, true, (226441/500000)⟩⟩, ⟨.polynomial 31, [7, 87, 79], ⟨235, true, (82949/200000)⟩⟩]
def state43 : List Endpoint := [⟨235, true, (82949/200000)⟩, ⟨58, true, (226441/500000)⟩, ⟨38, true, (176247/500000)⟩, ⟨34, true, (91687/250000)⟩, ⟨168, true, (202357/1000000)⟩, ⟨347, true, (29239/200000)⟩, ⟨47, true, (65883/500000)⟩, ⟨367, true, (172113/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 33, [89, 85, 11], ⟨259, true, (380979/1000000)⟩⟩, ⟨.polynomial 36, [88, 14, 5], ⟨128, true, (414617/1000000)⟩⟩, ⟨.polynomial 37, [88, 87, 12], ⟨279, true, (64961/200000)⟩⟩, ⟨.polynomial 38, [83, 10, 77], ⟨356, true, (358113/1000000)⟩⟩, ⟨.polynomial 39, [41, 77, 13], ⟨158, true, (333933/1000000)⟩⟩, ⟨.polynomial 64, [4, 77], ⟨59, true, (33477/250000)⟩⟩, ⟨.polynomial 42, [6, 70], ⟨234, true, (33751/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 20, 99, 103, 30, 98, 24], ⟨146, true, (209099/1000000)⟩⟩]
def state44 : List Endpoint := [⟨146, true, (209099/1000000)⟩, ⟨234, true, (33751/250000)⟩, ⟨59, true, (33477/250000)⟩, ⟨158, true, (333933/1000000)⟩, ⟨356, true, (358113/1000000)⟩, ⟨279, true, (64961/200000)⟩, ⟨128, true, (414617/1000000)⟩, ⟨259, true, (380979/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨146, true, (209099/1000000)⟩, ⟨234, true, (33751/250000)⟩, ⟨59, true, (33477/250000)⟩, ⟨158, true, (333933/1000000)⟩, ⟨356, true, (358113/1000000)⟩, ⟨279, true, (64961/200000)⟩, ⟨128, true, (414617/1000000)⟩, ⟨259, true, (380979/1000000)⟩, ⟨235, true, (82949/200000)⟩, ⟨58, true, (226441/500000)⟩, ⟨38, true, (176247/500000)⟩, ⟨34, true, (91687/250000)⟩, ⟨168, true, (202357/1000000)⟩, ⟨347, true, (29239/200000)⟩, ⟨47, true, (65883/500000)⟩, ⟨367, true, (172113/1000000)⟩, ⟨178, true, (126113/1000000)⟩, ⟨46, true, (18799/200000)⟩, ⟨268, true, (5963/50000)⟩, ⟨48, true, (71377/500000)⟩, ⟨368, true, (83247/500000)⟩, ⟨57, true, (38373/250000)⟩, ⟨358, true, (74981/500000)⟩, ⟨56, true, (193371/1000000)⟩, ⟨15, true, (25893/200000)⟩, ⟨18, true, (216819/1000000)⟩, ⟨568, true, (355181/1000000)⟩, ⟨127, true, (36239/100000)⟩, ⟨258, true, (382031/1000000)⟩, ⟨125, true, (403783/1000000)⟩, ⟨13, true, (61281/200000)⟩, ⟨37, true, (384557/1000000)⟩, ⟨17, true, (31067/200000)⟩, ⟨16, true, (24081/200000)⟩, ⟨39, true, (60911/200000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 23, 24, 26, 28, 29, 30, 32, 34, 35, 36, 39, 44, 46, 49, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [48, 18, 68, 72, 24, 29, 3], ⟨156, true, (43677/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [49, 19, 69, 73, 33, 28, 17], ⟨167, true, (176953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [48, 6, 25, 72, 48], ⟨56, false, (79639/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [49, 7, 26, 73, 22, 61, 57], ⟨468, true, (56989/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,1, false⟩, [50, 60, 25, 35, 77, 46, 44], ⟨127, false, (10589/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [51, 61, 26, 36, 24, 63, 59], ⟨478, true, (6153/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [51, 26, 74, 76, 77, 15], ⟨56, true, (96693/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [52, 27, 75, 77, 53, 29], ⟨356, false, (537603/1000000)⟩⟩]
def state45 : List Endpoint := [⟨356, false, (537603/1000000)⟩, ⟨56, true, (96693/500000)⟩, ⟨478, true, (6153/62500)⟩, ⟨127, false, (10589/15625)⟩, ⟨468, true, (56989/500000)⟩, ⟨56, false, (79639/200000)⟩, ⟨167, true, (176953/1000000)⟩, ⟨156, true, (43677/200000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [3, 6, 70, 71, 9, 67, 21], ⟨346, true, (22477/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [1, 60, 24, 65, 80, 2], ⟨57, true, (38377/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [2, 61, 25, 66, 40, 34, 43], ⟨17, true, (155481/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [3, 62, 26, 67, 21, 54, 79], ⟨78, false, (46311/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [4, 63, 27, 68, 69, 11], ⟨157, true, (57467/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 0, 66, 68, 24, 84, 43], ⟨37, true, (76921/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [49, 1, 67, 69, 33, 23, 39], ⟨78, true, (2597/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [50, 2, 68, 70, 81, 43, 21], ⟨278, true, (196323/1000000)⟩⟩]
def state46 : List Endpoint := [⟨278, true, (196323/1000000)⟩, ⟨78, true, (2597/12500)⟩, ⟨37, true, (76921/200000)⟩, ⟨157, true, (57467/500000)⟩, ⟨78, false, (46311/100000)⟩, ⟨17, true, (155481/1000000)⟩, ⟨57, true, (38377/250000)⟩, ⟨346, true, (22477/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [51, 3, 69, 71, 12, 42, 28], ⟨678, true, (10609/62500)⟩⟩, ⟨.polynomial 46, [87, 34, 8], ⟨34, true, (366811/1000000)⟩⟩, ⟨.polynomial 49, [32, 8, 73], ⟨45, true, (189137/500000)⟩⟩, ⟨.polynomial 65, [9, 4, 69], ⟨58, true, (113567/250000)⟩⟩, ⟨.polynomial 0, [85, 83, 19], ⟨125, true, (80877/200000)⟩⟩, ⟨.polynomial 50, [85, 5, 71], ⟨258, true, (382323/1000000)⟩⟩, ⟨.polynomial 52, [85, 84, 20], ⟨127, true, (362953/1000000)⟩⟩, ⟨.polynomial 55, [78, 76, 10], ⟨145, true, (150467/500000)⟩⟩]
def state47 : List Endpoint := [⟨145, true, (150467/500000)⟩, ⟨127, true, (362953/1000000)⟩, ⟨258, true, (382323/1000000)⟩, ⟨125, true, (80877/200000)⟩, ⟨58, true, (113567/250000)⟩, ⟨45, true, (189137/500000)⟩, ⟨34, true, (366811/1000000)⟩, ⟨678, true, (10609/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 56, [75, 74, 7], ⟨568, true, (11117/31250)⟩⟩, ⟨.polynomial 57, [7, 49, 55, 6, 71], ⟨14, true, (38477/200000)⟩⟩, ⟨.polynomial 58, [56, 6, 36, 50, 72], ⟨18, true, (217619/1000000)⟩⟩, ⟨.polynomial 1, [98, 96, 57, 29, 71], ⟨15, true, (129669/1000000)⟩⟩, ⟨.polynomial 2, [99, 96, 98, 8, 73], ⟨56, true, (9681/50000)⟩⟩, ⟨.polynomial 59, [39, 31, 63, 9, 75], ⟨89, true, (218473/1000000)⟩⟩, ⟨.polynomial 3, [101, 88, 40, 90, 77], ⟨358, true, (150073/1000000)⟩⟩, ⟨.polynomial 5, [90, 85, 89, 7, 70], ⟨148, true, (31659/250000)⟩⟩]
def state48 : List Endpoint := [⟨148, true, (31659/250000)⟩, ⟨358, true, (150073/1000000)⟩, ⟨89, true, (218473/1000000)⟩, ⟨56, true, (9681/50000)⟩, ⟨15, true, (129669/1000000)⟩, ⟨18, true, (217619/1000000)⟩, ⟨14, true, (38477/200000)⟩, ⟨568, true, (11117/31250)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨148, true, (31659/250000)⟩, ⟨358, true, (150073/1000000)⟩, ⟨89, true, (218473/1000000)⟩, ⟨56, true, (9681/50000)⟩, ⟨15, true, (129669/1000000)⟩, ⟨18, true, (217619/1000000)⟩, ⟨14, true, (38477/200000)⟩, ⟨568, true, (11117/31250)⟩, ⟨127, true, (362953/1000000)⟩, ⟨258, true, (382323/1000000)⟩, ⟨125, true, (80877/200000)⟩, ⟨58, true, (113567/250000)⟩, ⟨78, true, (2597/12500)⟩, ⟨37, true, (76921/200000)⟩, ⟨157, true, (57467/500000)⟩, ⟨78, false, (46311/100000)⟩, ⟨17, true, (155481/1000000)⟩, ⟨346, true, (22477/125000)⟩, ⟨356, false, (537603/1000000)⟩, ⟨478, true, (6153/62500)⟩, ⟨56, false, (79639/200000)⟩, ⟨146, true, (209099/1000000)⟩, ⟨356, true, (358113/1000000)⟩, ⟨279, true, (64961/200000)⟩, ⟨259, true, (380979/1000000)⟩, ⟨235, true, (82949/200000)⟩, ⟨38, true, (176247/500000)⟩, ⟨347, true, (29239/200000)⟩, ⟨47, true, (65883/500000)⟩, ⟨13, true, (61281/200000)⟩, ⟨16, true, (24081/200000)⟩, ⟨39, true, (60911/200000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 17, 18, 19, 20, 21, 23, 24, 26, 29, 32, 36, 37, 39, 40, 42, 45, 46, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 60, [67, 48, 3, 53, 18], ⟨57, true, (153549/1000000)⟩⟩, ⟨.polynomial 66, [67, 8, 65, 23, 21], ⟨368, true, (41681/250000)⟩⟩, ⟨.polynomial 11, [28, 53, 13, 57, 36], ⟨48, true, (143117/1000000)⟩⟩, ⟨.polynomial 61, [64, 29, 10, 73, 12, 69, 46], ⟨268, true, (119417/1000000)⟩⟩, ⟨.polynomial 62, [60, 68, 4, 70, 59, 34, 37], ⟨46, true, (46999/500000)⟩⟩, ⟨.polynomial 68, [56, 18, 6, 33, 60, 4, 20], ⟨345, true, (150769/1000000)⟩⟩, ⟨.polynomial 13, [67, 8, 63, 17, 30, 70, 51], ⟨569, true, (12231/62500)⟩⟩, ⟨.polynomial 14, [65, 9, 30, 71, 64, 19, 52], ⟨679, true, (69741/500000)⟩⟩]
def state49 : List Endpoint := [⟨679, true, (69741/500000)⟩, ⟨569, true, (12231/62500)⟩, ⟨345, true, (150769/1000000)⟩, ⟨46, true, (46999/500000)⟩, ⟨268, true, (119417/1000000)⟩, ⟨48, true, (143117/1000000)⟩, ⟨368, true, (41681/250000)⟩, ⟨57, true, (153549/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 16, [58, 17, 27, 18, 8, 68, 46], ⟨178, true, (25259/200000)⟩⟩, ⟨.polynomial 18, [34, 59, 62, 72, 69, 65, 41], ⟨237, true, (228747/1000000)⟩⟩, ⟨.polynomial 20, [32, 60, 58, 66, 63, 31, 42], ⟨367, true, (172177/1000000)⟩⟩, ⟨.polynomial 21, [78, 61, 15, 38, 40, 63, 46], ⟨47, true, (26373/200000)⟩⟩, ⟨.polynomial 22, [79, 31, 13, 0, 38, 64, 52], ⟨347, true, (146373/1000000)⟩⟩, ⟨.polynomial 25, [67, 77, 17, 11, 42, 20, 56], ⟨168, true, (40527/200000)⟩⟩, ⟨.polynomial 63, [80, 9, 31], ⟨34, true, (183407/500000)⟩⟩, ⟨.polynomial 29, [81, 79, 13], ⟨38, true, (88181/250000)⟩⟩]
def state50 : List Endpoint := [⟨38, true, (88181/250000)⟩, ⟨34, true, (183407/500000)⟩, ⟨168, true, (40527/200000)⟩, ⟨347, true, (146373/1000000)⟩, ⟨47, true, (26373/200000)⟩, ⟨367, true, (172177/1000000)⟩, ⟨237, true, (228747/1000000)⟩, ⟨178, true, (25259/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 30, [15, 28, 63], ⟨58, true, (454309/1000000)⟩⟩, ⟨.polynomial 31, [7, 77, 70], ⟨235, true, (414747/1000000)⟩⟩, ⟨.polynomial 33, [79, 75, 11], ⟨259, true, (5964/15625)⟩⟩, ⟨.polynomial 36, [78, 15, 5], ⟨128, true, (103763/250000)⟩⟩, ⟨.polynomial 37, [78, 77, 12], ⟨279, true, (162741/500000)⟩⟩, ⟨.polynomial 38, [74, 10, 69], ⟨356, true, (358177/1000000)⟩⟩, ⟨.polynomial 39, [36, 69, 13], ⟨158, true, (334229/1000000)⟩⟩, ⟨.polynomial 64, [4, 69], ⟨59, true, (1677/12500)⟩⟩]
def state51 : List Endpoint := [⟨59, true, (1677/12500)⟩, ⟨158, true, (334229/1000000)⟩, ⟨356, true, (358177/1000000)⟩, ⟨279, true, (162741/500000)⟩, ⟨128, true, (103763/250000)⟩, ⟨259, true, (5964/15625)⟩, ⟨235, true, (414747/1000000)⟩, ⟨58, true, (454309/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 42, [6, 62], ⟨234, true, (27001/200000)⟩⟩, ⟨.polynomial 69, [19], ⟨135, false, (849231/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 22, 90, 94, 32, 89, 26], ⟨146, true, (41841/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [72, 23, 91, 95, 31, 37, 4], ⟨156, true, (5467/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 24, 92, 96, 44, 36, 19], ⟨167, true, (177207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [72, 7, 32, 95, 72], ⟨56, false, (398131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 8, 33, 96, 27, 85, 81], ⟨468, true, (22827/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,1, false⟩, [74, 84, 30, 44, 100, 70, 68], ⟨127, false, (135537/200000)⟩⟩]
def state52 : List Endpoint := [⟨127, false, (135537/200000)⟩, ⟨468, true, (22827/200000)⟩, ⟨56, false, (398131/1000000)⟩, ⟨167, true, (177207/1000000)⟩, ⟨156, true, (5467/25000)⟩, ⟨146, true, (41841/200000)⟩, ⟨135, false, (849231/1000000)⟩, ⟨234, true, (27001/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [75, 85, 31, 45, 29, 87, 83], ⟨478, true, (98487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [75, 31, 97, 99, 100, 16], ⟨56, true, (96813/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [76, 32, 98, 100, 77, 35], ⟨356, false, (33599/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [3, 6, 93, 94, 10, 91, 22], ⟨346, true, (89921/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [1, 84, 25, 89, 103, 2], ⟨57, true, (30711/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [2, 85, 26, 90, 66, 41, 67], ⟨17, true, (155549/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [3, 86, 27, 91, 22, 78, 102], ⟨78, false, (463057/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [4, 87, 28, 92, 93, 11], ⟨157, true, (114989/1000000)⟩⟩]
def state53 : List Endpoint := [⟨157, true, (114989/1000000)⟩, ⟨78, false, (463057/1000000)⟩, ⟨17, true, (155549/1000000)⟩, ⟨57, true, (30711/200000)⟩, ⟨346, true, (89921/500000)⟩, ⟨356, false, (33599/62500)⟩, ⟨56, true, (96813/500000)⟩, ⟨478, true, (98487/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨157, true, (114989/1000000)⟩, ⟨78, false, (463057/1000000)⟩, ⟨17, true, (155549/1000000)⟩, ⟨57, true, (30711/200000)⟩, ⟨346, true, (89921/500000)⟩, ⟨356, false, (33599/62500)⟩, ⟨478, true, (98487/1000000)⟩, ⟨468, true, (22827/200000)⟩, ⟨56, false, (398131/1000000)⟩, ⟨167, true, (177207/1000000)⟩, ⟨156, true, (5467/25000)⟩, ⟨146, true, (41841/200000)⟩, ⟨135, false, (849231/1000000)⟩, ⟨234, true, (27001/200000)⟩, ⟨59, true, (1677/12500)⟩, ⟨356, true, (358177/1000000)⟩, ⟨279, true, (162741/500000)⟩, ⟨128, true, (103763/250000)⟩, ⟨259, true, (5964/15625)⟩, ⟨235, true, (414747/1000000)⟩, ⟨58, true, (454309/1000000)⟩, ⟨38, true, (88181/250000)⟩, ⟨34, true, (183407/500000)⟩, ⟨168, true, (40527/200000)⟩, ⟨347, true, (146373/1000000)⟩, ⟨47, true, (26373/200000)⟩, ⟨345, true, (150769/1000000)⟩, ⟨46, true, (46999/500000)⟩, ⟨48, true, (143117/1000000)⟩, ⟨15, true, (129669/1000000)⟩, ⟨18, true, (217619/1000000)⟩, ⟨568, true, (11117/31250)⟩, ⟨258, true, (382323/1000000)⟩, ⟨13, true, (61281/200000)⟩, ⟨16, true, (24081/200000)⟩, ⟨39, true, (60911/200000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 34, 35, 37, 44, 45, 47, 49, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [36, 0, 53, 55, 22, 70, 33], ⟨37, true, (3077/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [37, 1, 54, 56, 29, 21, 31], ⟨78, true, (208377/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [38, 2, 55, 57, 67, 34, 19], ⟨278, true, (98223/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [39, 3, 56, 58, 10, 34, 26], ⟨678, true, (16999/100000)⟩⟩, ⟨.polynomial 46, [73, 31, 8], ⟨34, true, (9171/25000)⟩⟩, ⟨.polynomial 49, [30, 8, 60], ⟨45, true, (18921/50000)⟩⟩, ⟨.polynomial 65, [9, 4, 56], ⟨58, true, (113733/250000)⟩⟩, ⟨.polynomial 0, [71, 69, 17], ⟨125, true, (10117/25000)⟩⟩]
def state54 : List Endpoint := [⟨125, true, (10117/25000)⟩, ⟨58, true, (113733/250000)⟩, ⟨45, true, (18921/50000)⟩, ⟨34, true, (9171/25000)⟩, ⟨678, true, (16999/100000)⟩, ⟨278, true, (98223/500000)⟩, ⟨78, true, (208377/1000000)⟩, ⟨37, true, (3077/8000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 50, [71, 5, 58], ⟨258, true, (191223/500000)⟩⟩, ⟨.polynomial 52, [71, 70, 18], ⟨127, true, (363207/1000000)⟩⟩, ⟨.polynomial 55, [65, 63, 10], ⟨145, true, (300989/1000000)⟩⟩, ⟨.polynomial 56, [62, 61, 7], ⟨568, true, (35599/100000)⟩⟩, ⟨.polynomial 57, [7, 41, 45, 6, 58], ⟨14, true, (19253/100000)⟩⟩, ⟨.polynomial 58, [46, 6, 34, 42, 59], ⟨18, true, (108989/500000)⟩⟩, ⟨.polynomial 1, [84, 82, 47, 28, 58], ⟨15, true, (32441/250000)⟩⟩, ⟨.polynomial 2, [85, 82, 84, 8, 60], ⟨56, true, (193731/1000000)⟩⟩]
def state55 : List Endpoint := [⟨56, true, (193731/1000000)⟩, ⟨15, true, (32441/250000)⟩, ⟨18, true, (108989/500000)⟩, ⟨14, true, (19253/100000)⟩, ⟨568, true, (35599/100000)⟩, ⟨145, true, (300989/1000000)⟩, ⟨127, true, (363207/1000000)⟩, ⟨258, true, (191223/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 59, [37, 30, 51, 9, 62], ⟨89, true, (54713/250000)⟩⟩, ⟨.polynomial 3, [87, 75, 38, 43, 64], ⟨358, true, (18769/125000)⟩⟩, ⟨.polynomial 5, [77, 72, 76, 7, 57], ⟨148, true, (25329/200000)⟩⟩, ⟨.polynomial 60, [89, 70, 3, 75, 24], ⟨57, true, (76787/500000)⟩⟩, ⟨.polynomial 66, [89, 8, 87, 35, 28], ⟨368, true, (166823/1000000)⟩⟩, ⟨.polynomial 11, [42, 75, 14, 79, 59], ⟨48, true, (35819/250000)⟩⟩, ⟨.polynomial 61, [86, 43, 10, 95, 13, 91, 68], ⟨268, true, (119483/1000000)⟩⟩, ⟨.polynomial 62, [82, 90, 4, 92, 81, 57, 60], ⟨46, true, (93999/1000000)⟩⟩]
def state56 : List Endpoint := [⟨46, true, (93999/1000000)⟩, ⟨268, true, (119483/1000000)⟩, ⟨48, true, (35819/250000)⟩, ⟨368, true, (166823/1000000)⟩, ⟨57, true, (76787/500000)⟩, ⟨148, true, (25329/200000)⟩, ⟨358, true, (18769/125000)⟩, ⟨89, true, (54713/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 68, [78, 23, 6, 49, 82, 4, 25], ⟨345, true, (3017/20000)⟩⟩, ⟨.polynomial 13, [89, 8, 85, 18, 43, 92, 73], ⟨569, true, (196023/1000000)⟩⟩, ⟨.polynomial 14, [87, 9, 42, 93, 86, 24, 74], ⟨679, true, (139793/1000000)⟩⟩, ⟨.polynomial 16, [80, 18, 33, 19, 8, 90, 68], ⟨178, true, (63189/500000)⟩⟩, ⟨.polynomial 18, [47, 81, 84, 94, 91, 87, 64], ⟨237, true, (57187/250000)⟩⟩, ⟨.polynomial 20, [44, 82, 80, 88, 85, 40, 65], ⟨367, true, (86103/500000)⟩⟩, ⟨.polynomial 21, [100, 83, 15, 54, 63, 85, 42], ⟨47, true, (131921/1000000)⟩⟩, ⟨.polynomial 22, [101, 37, 13, 0, 52, 86, 74], ⟨347, true, (73227/500000)⟩⟩]
def state57 : List Endpoint := [⟨347, true, (73227/500000)⟩, ⟨47, true, (131921/1000000)⟩, ⟨367, true, (86103/500000)⟩, ⟨237, true, (57187/250000)⟩, ⟨178, true, (63189/500000)⟩, ⟨679, true, (139793/1000000)⟩, ⟨569, true, (196023/1000000)⟩, ⟨345, true, (3017/20000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨347, true, (73227/500000)⟩, ⟨47, true, (131921/1000000)⟩, ⟨367, true, (86103/500000)⟩, ⟨237, true, (57187/250000)⟩, ⟨178, true, (63189/500000)⟩, ⟨679, true, (139793/1000000)⟩, ⟨569, true, (196023/1000000)⟩, ⟨345, true, (3017/20000)⟩, ⟨46, true, (93999/1000000)⟩, ⟨268, true, (119483/1000000)⟩, ⟨48, true, (35819/250000)⟩, ⟨368, true, (166823/1000000)⟩, ⟨57, true, (76787/500000)⟩, ⟨148, true, (25329/200000)⟩, ⟨358, true, (18769/125000)⟩, ⟨56, true, (193731/1000000)⟩, ⟨15, true, (32441/250000)⟩, ⟨18, true, (108989/500000)⟩, ⟨14, true, (19253/100000)⟩, ⟨568, true, (35599/100000)⟩, ⟨127, true, (363207/1000000)⟩, ⟨258, true, (191223/500000)⟩, ⟨125, true, (10117/25000)⟩, ⟨78, true, (208377/1000000)⟩, ⟨37, true, (3077/8000)⟩, ⟨157, true, (114989/1000000)⟩, ⟨17, true, (155549/1000000)⟩, ⟨234, true, (27001/200000)⟩, ⟨13, true, (61281/200000)⟩, ⟨16, true, (24081/200000)⟩, ⟨39, true, (60911/200000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (315593869227/500000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 30, 31, 32, 34, 45, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 25, [51, 61, 16, 11, 28, 19, 40], ⟨168, true, (101379/500000)⟩⟩, ⟨.polynomial 29, [64, 62, 12], ⟨38, true, (352823/1000000)⟩⟩, ⟨.polynomial 30, [14, 25, 46], ⟨58, true, (454951/1000000)⟩⟩, ⟨.polynomial 31, [6, 60, 53], ⟨235, true, (103687/250000)⟩⟩, ⟨.polynomial 33, [62, 58, 10], ⟨259, true, (382023/1000000)⟩⟩, ⟨.polynomial 36, [61, 14, 4], ⟨128, true, (415241/1000000)⟩⟩, ⟨.polynomial 37, [61, 60, 11], ⟨279, true, (325793/1000000)⟩⟩, ⟨.polynomial 38, [57, 9, 52], ⟨356, true, (179103/500000)⟩⟩]
def state58 : List Endpoint := [⟨356, true, (179103/500000)⟩, ⟨279, true, (325793/1000000)⟩, ⟨128, true, (415241/1000000)⟩, ⟨259, true, (382023/1000000)⟩, ⟨235, true, (103687/250000)⟩, ⟨58, true, (454951/1000000)⟩, ⟨38, true, (352823/1000000)⟩, ⟨168, true, (101379/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 39, [33, 52, 12], ⟨158, true, (334367/1000000)⟩⟩, ⟨.polynomial 64, [4, 52], ⟨59, true, (5371/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [52, 19, 71, 75, 28, 70, 23], ⟨146, true, (209253/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [53, 20, 72, 76, 27, 33, 2], ⟨156, true, (10941/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [54, 21, 73, 77, 38, 32, 16], ⟨167, true, (88661/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [53, 5, 28, 76, 53], ⟨56, false, (199051/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 6, 29, 77, 24, 66, 62], ⟨468, true, (28551/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,1, false⟩, [55, 65, 27, 39, 81, 52, 50], ⟨127, false, (677679/1000000)⟩⟩]
def state59 : List Endpoint := [⟨127, false, (677679/1000000)⟩, ⟨468, true, (28551/250000)⟩, ⟨56, false, (199051/500000)⟩, ⟨167, true, (88661/500000)⟩, ⟨156, true, (10941/50000)⟩, ⟨146, true, (209253/1000000)⟩, ⟨59, true, (5371/40000)⟩, ⟨158, true, (334367/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [56, 66, 28, 40, 26, 68, 64], ⟨478, true, (19701/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [56, 28, 78, 80, 81, 14], ⟨56, true, (38747/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [57, 29, 79, 81, 58, 32], ⟨356, false, (537571/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [3, 6, 74, 75, 46, 72, 19], ⟨346, true, (89927/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [1, 65, 22, 70, 84, 2], ⟨57, true, (76789/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [2, 66, 23, 71, 49, 37, 50], ⟨17, true, (155581/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [3, 67, 24, 72, 73, 10], ⟨157, true, (14377/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [54, 0, 70, 72, 33, 20, 40], ⟨78, true, (52163/250000)⟩⟩]
def state60 : List Endpoint := [⟨78, true, (52163/250000)⟩, ⟨157, true, (14377/125000)⟩, ⟨17, true, (155581/1000000)⟩, ⟨57, true, (76789/500000)⟩, ⟨346, true, (89927/500000)⟩, ⟨356, false, (537571/1000000)⟩, ⟨56, true, (38747/200000)⟩, ⟨478, true, (19701/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [55, 1, 71, 73, 83, 45, 18], ⟨278, true, (196499/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [56, 2, 72, 74, 10, 44, 24], ⟨678, true, (85049/500000)⟩⟩, ⟨.polynomial 46, [89, 34, 6], ⟨34, true, (366853/1000000)⟩⟩, ⟨.polynomial 49, [28, 6, 76], ⟨45, true, (378499/1000000)⟩⟩, ⟨.polynomial 65, [7, 4, 72], ⟨58, true, (45523/100000)⟩⟩, ⟨.polynomial 0, [87, 85, 17], ⟨125, true, (20241/50000)⟩⟩, ⟨.polynomial 50, [87, 5, 74], ⟨258, true, (382499/1000000)⟩⟩, ⟨.polynomial 52, [87, 86, 18], ⟨127, true, (181661/500000)⟩⟩]
def state61 : List Endpoint := [⟨127, true, (181661/500000)⟩, ⟨258, true, (382499/1000000)⟩, ⟨125, true, (20241/50000)⟩, ⟨58, true, (45523/100000)⟩, ⟨45, true, (378499/1000000)⟩, ⟨34, true, (366853/1000000)⟩, ⟨678, true, (85049/500000)⟩, ⟨278, true, (196499/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨127, true, (181661/500000)⟩, ⟨258, true, (382499/1000000)⟩, ⟨125, true, (20241/50000)⟩, ⟨58, true, (45523/100000)⟩, ⟨45, true, (378499/1000000)⟩, ⟨34, true, (366853/1000000)⟩, ⟨678, true, (85049/500000)⟩, ⟨78, true, (52163/250000)⟩, ⟨157, true, (14377/125000)⟩, ⟨17, true, (155581/1000000)⟩, ⟨346, true, (89927/500000)⟩, ⟨356, false, (537571/1000000)⟩, ⟨478, true, (19701/200000)⟩, ⟨56, false, (199051/500000)⟩, ⟨146, true, (209253/1000000)⟩, ⟨59, true, (5371/40000)⟩, ⟨356, true, (179103/500000)⟩, ⟨279, true, (325793/1000000)⟩, ⟨259, true, (382023/1000000)⟩, ⟨235, true, (103687/250000)⟩, ⟨38, true, (352823/1000000)⟩, ⟨345, true, (3017/20000)⟩, ⟨15, true, (32441/250000)⟩, ⟨13, true, (61281/200000)⟩, ⟨16, true, (24081/200000)⟩, ⟨39, true, (60911/200000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 18, 21, 22, 24, 25, 27, 28, 30, 39, 48, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 55, [42, 40, 8], ⟨145, true, (37627/125000)⟩⟩, ⟨.polynomial 56, [39, 38, 7], ⟨568, true, (178049/500000)⟩⟩, ⟨.polynomial 57, [7, 24, 25, 6, 35], ⟨14, true, (192601/1000000)⟩⟩, ⟨.polynomial 58, [26, 6, 23, 25, 36], ⟨18, true, (10907/50000)⟩⟩, ⟨.polynomial 1, [61, 59, 27, 19, 35], ⟨15, true, (129807/1000000)⟩⟩, ⟨.polynomial 2, [62, 59, 61, 8, 37], ⟨56, true, (96891/500000)⟩⟩, ⟨.polynomial 59, [26, 21, 31, 9, 39], ⟨89, true, (109511/500000)⟩⟩, ⟨.polynomial 3, [64, 52, 27, 28, 41], ⟨358, true, (150207/1000000)⟩⟩]
def state62 : List Endpoint := [⟨358, true, (150207/1000000)⟩, ⟨89, true, (109511/500000)⟩, ⟨56, true, (96891/500000)⟩, ⟨15, true, (129807/1000000)⟩, ⟨18, true, (10907/50000)⟩, ⟨14, true, (192601/1000000)⟩, ⟨568, true, (178049/500000)⟩, ⟨145, true, (37627/125000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 5, [54, 49, 53, 7, 37], ⟨148, true, (126649/1000000)⟩⟩, ⟨.polynomial 60, [66, 47, 3, 52, 20], ⟨57, true, (76793/500000)⟩⟩, ⟨.polynomial 66, [66, 8, 64, 26, 23], ⟨368, true, (166867/1000000)⟩⟩, ⟨.polynomial 11, [31, 52, 14, 56, 39], ⟨48, true, (71673/500000)⟩⟩, ⟨.polynomial 61, [63, 32, 10, 72, 13, 68, 45], ⟨268, true, (119511/1000000)⟩⟩, ⟨.polynomial 62, [59, 67, 4, 69, 58, 37, 40], ⟨46, true, (47/500)⟩⟩, ⟨.polynomial 13, [65, 7, 61, 17, 32, 68, 49], ⟨569, true, (196171/1000000)⟩⟩, ⟨.polynomial 14, [63, 8, 32, 69, 62, 22, 50], ⟨679, true, (139933/1000000)⟩⟩]
def state63 : List Endpoint := [⟨679, true, (139933/1000000)⟩, ⟨569, true, (196171/1000000)⟩, ⟨46, true, (47/500)⟩, ⟨268, true, (119511/1000000)⟩, ⟨48, true, (71673/500000)⟩, ⟨368, true, (166867/1000000)⟩, ⟨57, true, (76793/500000)⟩, ⟨148, true, (126649/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 16, [56, 17, 28, 18, 7, 66, 46], ⟨178, true, (7901/62500)⟩⟩, ⟨.polynomial 20, [33, 57, 55, 63, 60, 31, 43], ⟨367, true, (172219/1000000)⟩⟩, ⟨.polynomial 25, [62, 72, 13, 7, 41, 16, 51], ⟨168, true, (50703/250000)⟩⟩, ⟨.polynomial 63, [75, 5, 29], ⟨34, true, (183427/500000)⟩⟩, ⟨.polynomial 29, [76, 74, 9], ⟨38, true, (352867/1000000)⟩⟩, ⟨.polynomial 30, [11, 28, 58], ⟨58, true, (227619/500000)⟩⟩, ⟨.polynomial 33, [73, 69, 7], ⟨259, true, (382171/1000000)⟩⟩, ⟨.polynomial 36, [72, 10, 4], ⟨128, true, (415323/1000000)⟩⟩]
def state64 : List Endpoint := [⟨128, true, (415323/1000000)⟩, ⟨259, true, (382171/1000000)⟩, ⟨58, true, (227619/500000)⟩, ⟨38, true, (352867/1000000)⟩, ⟨34, true, (183427/500000)⟩, ⟨168, true, (50703/250000)⟩, ⟨367, true, (172219/1000000)⟩, ⟨178, true, (7901/62500)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 37, [72, 71, 8], ⟨279, true, (325933/1000000)⟩⟩, ⟨.polynomial 38, [68, 7, 63], ⟨356, true, (358219/1000000)⟩⟩, ⟨.polynomial 39, [34, 63, 9], ⟨158, true, (10451/31250)⟩⟩, ⟨.polynomial 64, [4, 63], ⟨59, true, (134327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 15, 82, 86, 25, 81, 19], ⟨146, true, (52319/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [64, 16, 83, 87, 24, 31, 2], ⟨156, true, (43777/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [65, 17, 84, 88, 39, 30, 13], ⟨167, true, (88687/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [64, 5, 25, 87, 64], ⟨56, false, (398089/1000000)⟩⟩]
def state65 : List Endpoint := [⟨56, false, (398089/1000000)⟩, ⟨167, true, (88687/500000)⟩, ⟨156, true, (43777/200000)⟩, ⟨146, true, (52319/250000)⟩, ⟨59, true, (134327/1000000)⟩, ⟨158, true, (10451/31250)⟩, ⟨356, true, (358219/1000000)⟩, ⟨279, true, (325933/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨56, false, (398089/1000000)⟩, ⟨167, true, (88687/500000)⟩, ⟨156, true, (43777/200000)⟩, ⟨146, true, (52319/250000)⟩, ⟨59, true, (134327/1000000)⟩, ⟨356, true, (358219/1000000)⟩, ⟨279, true, (325933/1000000)⟩, ⟨128, true, (415323/1000000)⟩, ⟨259, true, (382171/1000000)⟩, ⟨58, true, (227619/500000)⟩, ⟨38, true, (352867/1000000)⟩, ⟨34, true, (183427/500000)⟩, ⟨168, true, (50703/250000)⟩, ⟨367, true, (172219/1000000)⟩, ⟨48, true, (71673/500000)⟩, ⟨368, true, (166867/1000000)⟩, ⟨358, true, (150207/1000000)⟩, ⟨56, true, (96891/500000)⟩, ⟨18, true, (10907/50000)⟩, ⟨568, true, (178049/500000)⟩, ⟨258, true, (382499/1000000)⟩, ⟨235, true, (103687/250000)⟩, ⟨13, true, (61281/200000)⟩, ⟨39, true, (60911/200000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 24, 26, 28, 30, 33, 51, 55, 57, 58, 60, 64, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [27, 5, 17, 47, 14, 37, 33], ⟨468, true, (57117/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [27, 16, 46, 48, 49, 10], ⟨56, true, (193783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [28, 17, 47, 49, 29, 18], ⟨356, false, (537561/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [0, 33, 16, 38, 51, 1], ⟨57, true, (153589/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [1, 34, 17, 39, 40, 6], ⟨157, true, (11503/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [29, 0, 37, 39, 16, 53, 27], ⟨37, true, (192319/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [30, 1, 38, 40, 20, 15, 24], ⟨78, true, (104387/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [31, 2, 39, 41, 51, 27, 14], ⟨278, true, (98261/500000)⟩⟩]
def state66 : List Endpoint := [⟨278, true, (98261/500000)⟩, ⟨78, true, (104387/500000)⟩, ⟨37, true, (192319/500000)⟩, ⟨157, true, (11503/100000)⟩, ⟨57, true, (153589/1000000)⟩, ⟨356, false, (537561/1000000)⟩, ⟨56, true, (193783/1000000)⟩, ⟨468, true, (57117/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [32, 3, 40, 42, 7, 27, 20], ⟨678, true, (34029/200000)⟩⟩, ⟨.polynomial 65, [5, 2, 38], ⟨58, true, (455363/1000000)⟩⟩, ⟨.polynomial 50, [52, 2, 39], ⟨258, true, (191261/500000)⟩⟩, ⟨.polynomial 52, [52, 51, 12], ⟨127, true, (181687/500000)⟩⟩, ⟨.polynomial 55, [46, 44, 7], ⟨145, true, (30103/100000)⟩⟩, ⟨.polynomial 56, [43, 42, 4], ⟨568, true, (71229/200000)⟩⟩, ⟨.polynomial 2, [62, 59, 61, 4, 40], ⟨56, true, (48451/250000)⟩⟩, ⟨.polynomial 59, [25, 19, 38, 5, 42], ⟨89, true, (219099/1000000)⟩⟩]
def state67 : List Endpoint := [⟨89, true, (219099/1000000)⟩, ⟨56, true, (48451/250000)⟩, ⟨568, true, (71229/200000)⟩, ⟨145, true, (30103/100000)⟩, ⟨127, true, (181687/500000)⟩, ⟨258, true, (191261/500000)⟩, ⟨58, true, (455363/1000000)⟩, ⟨678, true, (34029/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 60, [64, 46, 1, 51, 13], ⟨57, true, (153593/1000000)⟩⟩, ⟨.polynomial 66, [64, 3, 62, 22, 17], ⟨368, true, (83443/500000)⟩⟩, ⟨.polynomial 11, [28, 51, 8, 55, 43], ⟨48, true, (71689/500000)⟩⟩, ⟨.polynomial 61, [62, 29, 5, 70, 8, 66, 46], ⟨268, true, (119523/1000000)⟩⟩, ⟨.polynomial 13, [63, 4, 59, 10, 28, 65, 48], ⟨569, true, (196237/1000000)⟩⟩, ⟨.polynomial 14, [61, 5, 27, 66, 60, 14, 49], ⟨679, true, (34999/250000)⟩⟩, ⟨.polynomial 20, [27, 54, 52, 60, 57, 25, 46], ⟨367, true, (6889/40000)⟩⟩, ⟨.polynomial 70, [72, 68, 3], ⟨28, true, (305523/1000000)⟩⟩]
def state68 : List Endpoint := [⟨28, true, (305523/1000000)⟩, ⟨367, true, (6889/40000)⟩, ⟨679, true, (34999/250000)⟩, ⟨569, true, (196237/1000000)⟩, ⟨268, true, (119523/1000000)⟩, ⟨48, true, (71689/500000)⟩, ⟨368, true, (83443/500000)⟩, ⟨57, true, (153593/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨28, true, (305523/1000000)⟩, ⟨367, true, (6889/40000)⟩, ⟨679, true, (34999/250000)⟩, ⟨569, true, (196237/1000000)⟩, ⟨48, true, (71689/500000)⟩, ⟨368, true, (83443/500000)⟩, ⟨57, true, (153593/1000000)⟩, ⟨145, true, (30103/100000)⟩, ⟨127, true, (181687/500000)⟩, ⟨37, true, (192319/500000)⟩, ⟨235, true, (103687/250000)⟩, ⟨35, false, (212327/250000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 5, 6, 7, 11, 12, 18, 45, 51, 54, 55, 56, 57, 59, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 75] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 29, [25, 23, 5], ⟨38, true, (176443/500000)⟩⟩, ⟨.polynomial 33, [23, 19, 4], ⟨259, true, (382237/1000000)⟩⟩, ⟨.polynomial 37, [21, 20, 4], ⟨279, true, (81499/250000)⟩⟩, ⟨.polynomial 38, [19, 4, 15], ⟨356, true, (14329/40000)⟩⟩, ⟨.polynomial 71, [11], ⟨134, false, (69897/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [16, 21, 11, 14, 9, 22, 20], ⟨478, true, (24629/250000)⟩⟩]
def state69 : List Endpoint := [⟨478, true, (24629/250000)⟩, ⟨134, false, (69897/100000)⟩, ⟨356, true, (14329/40000)⟩, ⟨279, true, (81499/250000)⟩, ⟨259, true, (382237/1000000)⟩, ⟨38, true, (176443/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-176443/500000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-71689/500000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-103687/250000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-382237/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((69897/100000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-24629/250000),[])]
def factor10 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-181687/500000),[])]
def factor20 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-14329/40000),[])]
def factor21 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-81499/250000),[])]
def factor22 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[7]), (-1,[0])]
def factor31 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation33
def factor33 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-305523/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (176443/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((176443/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (71689/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((71689/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (103687/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((103687/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (382237/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((382237/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (69897/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((69897/100000):ℚ):ℝ) at he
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
  · have he := hb (⟨478, true, (24629/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((24629/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (181687/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((181687/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (14329/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((14329/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (81499/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((81499/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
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
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (305523/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((305523/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((71703/500000),(366103/1000000)), ((64933/500000),(388607/1000000)), ((622357/1000000),(791369/1000000)), ((142839/250000),(154171/200000)), ((142839/250000),(791369/1000000)), ((73863/125000),(214881/250000)), ((222337/1000000),(88189/200000)), ((35821/200000),(366103/1000000)), ((127183/250000),(35477/50000)), ((666881/1000000),(220/251)), ((898043/1000000),1), ((81273/250000),(524591/1000000)), ((64933/500000),(210559/500000)), ((152761/200000),1)]

def box0 : Box := [((64211/500000),(41603/100000)), ((25027/200000),(1358/3125)), ((116671/200000),(415703/500000)), ((441067/1000000),(212327/250000)), ((126843/250000),(212327/250000)), ((8556/15625),(435799/500000)), ((2688/15625),(142783/250000)), ((141667/1000000),(41603/100000)), ((383367/1000000),(220/251)), ((540111/1000000),(220/251)), ((770837/1000000),1), ((297689/1000000),(31657/55000)), ((25027/200000),(467071/1000000)), ((180589/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(64211/500000)⟩, ⟨1,11,true,(297689/1000000)⟩, ⟨2,2,true,(116671/200000)⟩, ⟨3,3,true,(441067/1000000)⟩, ⟨4,1,false,(1358/3125)⟩, ⟨5,4,true,(126843/250000)⟩, ⟨5,12,false,(467071/1000000)⟩, ⟨6,2,false,(415703/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((64211/500000),(41603/100000)), ((25027/200000),(1358/3125)), ((116671/200000),(415703/500000)), ((5209/10000),(403547/500000)), ((126843/250000),(212327/250000)), ((8556/15625),(435789/500000)), ((2688/15625),(113171/200000)), ((141667/1000000),(41603/100000)), ((402539/1000000),(165711/200000)), ((540111/1000000),(220/251)), ((838893/1000000),1), ((297689/1000000),(31657/55000)), ((25027/200000),(467071/1000000)), ((361871/500000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(5209/10000)⟩, ⟨6,10,true,(838893/1000000)⟩, ⟨7,3,false,(403547/500000)⟩, ⟨8,5,false,(435789/500000)⟩, ⟨8,13,true,(361871/500000)⟩, ⟨9,8,false,(165711/200000)⟩, ⟨10,6,false,(113171/200000)⟩, ⟨11,8,true,(402539/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((64211/500000),(41603/100000)), ((25027/200000),(1358/3125)), ((116671/200000),(415703/500000)), ((5209/10000),(403547/500000)), ((126843/250000),(212327/250000)), ((8556/15625),(435789/500000)), ((43627/200000),(256491/500000)), ((38219/250000),(206657/500000)), ((402573/1000000),(754097/1000000)), ((309237/500000),(220/251)), ((838893/1000000),1), ((297689/1000000),(31657/55000)), ((25027/200000),(467071/1000000)), ((361871/500000),1)]
def cutGroup2 : List Cut := [⟨12,9,true,(309237/500000)⟩, ⟨13,7,true,(38219/250000)⟩, ⟨14,7,false,(206657/500000)⟩, ⟨15,6,false,(256491/500000)⟩, ⟨16,6,true,(172497/1000000)⟩, ⟨17,6,true,(43627/200000)⟩, ⟨18,8,false,(754097/1000000)⟩, ⟨19,8,true,(402573/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((131677/1000000),(41603/100000)), ((25027/200000),(1358/3125)), ((116671/200000),(163487/200000)), ((5209/10000),(403547/500000)), ((126843/250000),(163487/200000)), ((8556/15625),(432833/500000)), ((43627/200000),(480581/1000000)), ((38219/250000),(206657/500000)), ((227269/500000),(754097/1000000)), ((309237/500000),(220/251)), ((838893/1000000),1), ((297689/1000000),(31657/55000)), ((25027/200000),(467071/1000000)), ((361871/500000),1)]
def cutGroup3 : List Cut := [⟨20,6,false,(480581/1000000)⟩, ⟨21,8,true,(451131/1000000)⟩, ⟨22,8,true,(227269/500000)⟩, ⟨23,4,false,(415703/500000)⟩, ⟨24,0,true,(131677/1000000)⟩, ⟨25,2,false,(163487/200000)⟩, ⟨26,4,false,(163487/200000)⟩, ⟨27,5,false,(432833/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134639/1000000),(206657/500000)), ((63609/500000),(1358/3125)), ((116671/200000),(163487/200000)), ((5209/10000),(403547/500000)), ((5209/10000),(163487/200000)), ((569689/1000000),(432833/500000)), ((43627/200000),(480581/1000000)), ((38219/250000),(206657/500000)), ((466713/1000000),(754097/1000000)), ((309237/500000),(220/251)), ((838893/1000000),1), ((297689/1000000),(31657/55000)), ((7919/62500),(467071/1000000)), ((361871/500000),1)]
def cutGroup4 : List Cut := [⟨28,12,true,(7919/62500)⟩, ⟨29,1,true,(7919/62500)⟩, ⟨30,0,false,(206657/500000)⟩, ⟨31,4,true,(5209/10000)⟩, ⟨32,5,true,(569689/1000000)⟩, ⟨33,8,true,(466713/1000000)⟩, ⟨0,0,true,(134639/1000000)⟩, ⟨34,1,true,(63609/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((134639/1000000),(206657/500000)), ((63609/500000),(402687/1000000)), ((607041/1000000),(101627/125000)), ((546391/1000000),(403547/500000)), ((5209/10000),(163487/200000)), ((569689/1000000),(432833/500000)), ((43627/200000),(480581/1000000)), ((38219/250000),(206657/500000)), ((466713/1000000),(754097/1000000)), ((309237/500000),(220/251)), ((873069/1000000),1), ((154863/500000),(31657/55000)), ((63609/500000),(217599/500000)), ((361871/500000),1)]
def cutGroup5 : List Cut := [⟨1,11,true,(154863/500000)⟩, ⟨2,2,true,(607041/1000000)⟩, ⟨35,12,true,(63609/500000)⟩, ⟨4,1,false,(402687/1000000)⟩, ⟨5,12,false,(217599/500000)⟩, ⟨6,2,false,(101627/125000)⟩, ⟨6,3,true,(546391/1000000)⟩, ⟨6,10,true,(873069/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((134639/1000000),(206657/500000)), ((63609/500000),(402687/1000000)), ((607041/1000000),(101627/125000)), ((546391/1000000),(782659/1000000)), ((5209/10000),(163487/200000)), ((569689/1000000),(43263/50000)), ((43627/200000),(480581/1000000)), ((169441/1000000),(395821/1000000)), ((482527/1000000),(754097/1000000)), ((2016/3125),(220/251)), ((873069/1000000),1), ((154863/500000),(570429/1000000)), ((63609/500000),(217599/500000)), ((750429/1000000),1)]
def cutGroup6 : List Cut := [⟨6,11,false,(570429/1000000)⟩, ⟨7,3,false,(782659/1000000)⟩, ⟨8,5,false,(43263/50000)⟩, ⟨8,13,true,(750429/1000000)⟩, ⟨11,8,true,(482527/1000000)⟩, ⟨12,9,true,(2016/3125)⟩, ⟨13,7,true,(169441/1000000)⟩, ⟨14,7,false,(395821/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((16951/125000),(206657/500000)), ((63609/500000),(402687/1000000)), ((607041/1000000),(160671/200000)), ((546391/1000000),(782659/1000000)), ((5209/10000),(101627/125000)), ((569689/1000000),(43263/50000)), ((110109/500000),(456541/1000000)), ((169441/1000000),(395821/1000000)), ((482527/1000000),(72389/100000)), ((2016/3125),(220/251)), ((873069/1000000),1), ((154863/500000),(272997/500000)), ((63609/500000),(217599/500000)), ((750429/1000000),1)]
def cutGroup7 : List Cut := [⟨15,6,false,(473853/1000000)⟩, ⟨17,6,true,(110109/500000)⟩, ⟨18,8,false,(72389/100000)⟩, ⟨20,6,false,(456541/1000000)⟩, ⟨23,4,false,(101627/125000)⟩, ⟨24,0,true,(16951/125000)⟩, ⟨25,2,false,(160671/200000)⟩, ⟨25,11,false,(272997/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((16951/125000),(395821/1000000)), ((2559/20000),(402687/1000000)), ((607041/1000000),(160671/200000)), ((546391/1000000),(782659/1000000)), ((546391/1000000),(160671/200000)), ((72563/125000),(431227/500000)), ((110109/500000),(456541/1000000)), ((169441/1000000),(395821/1000000)), ((19393/40000),(72389/100000)), ((2016/3125),(220/251)), ((873069/1000000),1), ((154863/500000),(272997/500000)), ((2559/20000),(217599/500000)), ((750429/1000000),1)]
def cutGroup8 : List Cut := [⟨26,4,false,(160671/200000)⟩, ⟨27,5,false,(431227/500000)⟩, ⟨28,12,true,(2559/20000)⟩, ⟨29,1,true,(2559/20000)⟩, ⟨30,0,false,(395821/1000000)⟩, ⟨31,4,true,(546391/1000000)⟩, ⟨32,5,true,(72563/125000)⟩, ⟨33,8,true,(19393/40000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((71703/500000),(395821/1000000)), ((129337/1000000),(388607/1000000)), ((622357/1000000),(160671/200000)), ((546391/1000000),(782659/1000000)), ((546391/1000000),(160671/200000)), ((72563/125000),(431227/500000)), ((110109/500000),(456541/1000000)), ((169441/1000000),(395821/1000000)), ((19393/40000),(72389/100000)), ((2016/3125),(220/251)), ((873069/1000000),1), ((81273/250000),(272997/500000)), ((129337/1000000),(210559/500000)), ((750429/1000000),1)]
def cutGroup9 : List Cut := [⟨0,0,true,(27539/200000)⟩, ⟨36,0,true,(71703/500000)⟩, ⟨34,1,true,(129337/1000000)⟩, ⟨1,11,true,(81273/250000)⟩, ⟨2,2,true,(622357/1000000)⟩, ⟨35,12,true,(129337/1000000)⟩, ⟨4,1,false,(388607/1000000)⟩, ⟨5,12,false,(210559/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((71703/500000),(395821/1000000)), ((129337/1000000),(388607/1000000)), ((622357/1000000),(49797/62500)), ((142839/250000),(154171/200000)), ((546391/1000000),(160671/200000)), ((72563/125000),(431011/500000)), ((110109/500000),(90033/200000)), ((169441/1000000),(395821/1000000)), ((19393/40000),(72389/100000)), ((2016/3125),(220/251)), ((898043/1000000),1), ((81273/250000),(107279/200000)), ((129337/1000000),(210559/500000)), ((152761/200000),1)]
def cutGroup10 : List Cut := [⟨6,2,false,(49797/62500)⟩, ⟨6,3,true,(142839/250000)⟩, ⟨6,10,true,(898043/1000000)⟩, ⟨6,11,false,(107279/200000)⟩, ⟨7,3,false,(154171/200000)⟩, ⟨8,5,false,(431011/500000)⟩, ⟨8,13,true,(152761/200000)⟩, ⟨10,6,false,(90033/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((71703/500000),(395821/1000000)), ((129337/1000000),(388607/1000000)), ((622357/1000000),(49797/62500)), ((142839/250000),(154171/200000)), ((546391/1000000),(160671/200000)), ((72563/125000),(431011/500000)), ((222337/1000000),(88189/200000)), ((35821/200000),(366103/1000000)), ((127183/250000),(35477/50000)), ((666881/1000000),(220/251)), ((898043/1000000),1), ((81273/250000),(107279/200000)), ((129337/1000000),(210559/500000)), ((152761/200000),1)]
def cutGroup11 : List Cut := [⟨11,8,true,(127183/250000)⟩, ⟨12,9,true,(666881/1000000)⟩, ⟨13,7,true,(35821/200000)⟩, ⟨14,7,false,(366103/1000000)⟩, ⟨15,6,false,(55931/125000)⟩, ⟨17,6,true,(222337/1000000)⟩, ⟨18,8,false,(35477/50000)⟩, ⟨20,6,false,(88189/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((71703/500000),(366103/1000000)), ((64933/500000),(388607/1000000)), ((622357/1000000),(791369/1000000)), ((142839/250000),(154171/200000)), ((546391/1000000),(791369/1000000)), ((72563/125000),(214881/250000)), ((222337/1000000),(88189/200000)), ((35821/200000),(366103/1000000)), ((127183/250000),(35477/50000)), ((666881/1000000),(220/251)), ((898043/1000000),1), ((81273/250000),(524591/1000000)), ((64933/500000),(210559/500000)), ((152761/200000),1)]
def cutGroup12 : List Cut := [⟨23,4,false,(49797/62500)⟩, ⟨25,2,false,(791369/1000000)⟩, ⟨25,11,false,(524591/1000000)⟩, ⟨26,4,false,(791369/1000000)⟩, ⟨27,5,false,(214881/250000)⟩, ⟨28,12,true,(64933/500000)⟩, ⟨29,1,true,(64933/500000)⟩, ⟨30,0,false,(366103/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨31,4,true,(142839/250000)⟩, ⟨32,5,true,(73863/125000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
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
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  exact coordinate_bounds p hbox hs hstate69


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (4,6,0) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-186719802571/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-42469581/3125000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-44155937217/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-78829000967/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((1582694724241/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-31047860281/100000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((3200612763/125000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-171374625713/1000000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-855887602763/25100000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-162740380897/1000000000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((41739039913/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-10809070357/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-226406842841/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-117107525997/500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((415041757971/7843750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-84672492103/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((5562966261/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,7,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-169031127927/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb19 := (Bracket.fact (4,6,0) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 3, false, false⟩]) ht18 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb20 := (Bracket.fact (2,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨145, false, (106141420303/250000000000)⟩, ⟨345, false, (83391475171/200000000000)⟩, ⟨38, false, (61440686259/125000000000)⟩, ⟨35, false, (791369/1000000)⟩, ⟨34, false, (42900699093/62500000000)⟩, ⟨28, false, (53461568277/125000000000)⟩, ⟨25, false, (268029688243/500000000000)⟩, ⟨678, true, (23728984471/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨156, true, (54849644377/250000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144630104119/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (143858579697/250000000000)⟩, ⟨345, true, (208631/1000000)⟩, ⟨278, true, (171374625713/1000000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (145826877591/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (443844273499/1000000000000)⟩, ⟨14, true, (224801/1000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (106141420303/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((106141420303/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (83391475171/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((83391475171/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (61440686259/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((61440686259/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (791369/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((791369/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (42900699093/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((42900699093/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (53461568277/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((53461568277/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (268029688243/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((268029688243/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    floor_seed hs (6,7,8) false (23728984471/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 7 8 true
              [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10])] ((-23728984471/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (54849644377/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-54849644377/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (144630104119/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-144630104119/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (143858579697/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-143858579697/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (208631/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-208631/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,7,8) false (171374625713/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
              [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-171374625713/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (145826877591/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-145826877591/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (443844273499/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-443844273499/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,1) true (224801/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-224801/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (1,[356, 157]), (-1,[357, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 0 3 6 8
def clause : Clause := [[(-1,[36, 148]), (-1,[368, 14]), (-1,[68, 134]), (1,[38, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause]
theorem clauses_hold (_p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 30, 23], ⟨56, false, (17503/50000)⟩⟩, ⟨.polynomial 1, [24, 22, 11], ⟨125, true, (202699/500000)⟩⟩, ⟨.polynomial 2, [24, 22, 10], ⟨258, true, (178687/500000)⟩⟩, ⟨.polynomial 3, [3, 16, 14], ⟨157, false, (119283/500000)⟩⟩, ⟨.polynomial 4, [13, 12, 11], ⟨568, true, (56183/200000)⟩⟩, ⟨.polynomial 5, [34, 30, 33, 31, 4], ⟨38, true, (302289/1000000)⟩⟩, ⟨.polynomial 5, [35, 31, 34, 32, 8], ⟨56, true, (215287/1000000)⟩⟩, ⟨.polynomial 6, [36, 24, 1, 26, 11], ⟨358, true, (185907/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (185907/1000000)⟩, ⟨56, true, (215287/1000000)⟩, ⟨38, true, (302289/1000000)⟩, ⟨568, true, (56183/200000)⟩, ⟨157, false, (119283/500000)⟩, ⟨258, true, (178687/500000)⟩, ⟨125, true, (202699/500000)⟩, ⟨56, false, (17503/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [26, 20, 25, 22, 9], ⟨148, true, (11911/62500)⟩⟩, ⟨.polynomial 8, [7, 24, 31, 25, 5], ⟨235, true, (9589/25000)⟩⟩, ⟨.polynomial 9, [26, 19, 25, 20, 6], ⟨356, true, (77763/250000)⟩⟩, ⟨.polynomial 10, [34, 5, 6, 42, 8, 39, 14], ⟨268, true, (55267/500000)⟩⟩, ⟨.polynomial 11, [40, 9, 37, 2, 6, 35, 18], ⟨368, true, (90493/500000)⟩⟩, ⟨.polynomial 12, [41, 4, 0, 40, 38, 31, 15], ⟨146, true, (227709/1000000)⟩⟩, ⟨.polynomial 13, [36, 5, 22, 38, 11, 25, 14], ⟨278, true, (123899/500000)⟩⟩, ⟨.polynomial 14, [4, 26, 24, 33, 30, 1, 15], ⟨367, true, (244061/1000000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (244061/1000000)⟩, ⟨278, true, (123899/500000)⟩, ⟨146, true, (227709/1000000)⟩, ⟨368, true, (90493/500000)⟩, ⟨268, true, (55267/500000)⟩, ⟨356, true, (77763/250000)⟩, ⟨235, true, (9589/25000)⟩, ⟨148, true, (11911/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [46, 41, 4], ⟨28, true, (148267/500000)⟩⟩, ⟨.polynomial 16, [45, 42, 4], ⟨38, true, (183493/500000)⟩⟩, ⟨.polynomial 17, [40, 3, 26], ⟨258, true, (216899/500000)⟩⟩, ⟨.polynomial 18, [34, 3, 28], ⟨356, true, (430061/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,8, false⟩, [26, 43, 13, 50, 3, 1], ⟨268, true, (7919/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [26, 0, 46, 51, 48, 45, 12], ⟨146, true, (286113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [25, 2, 15, 50, 4, 14], ⟨368, true, (110641/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [25, 0, 48, 51, 26, 15], ⟨356, false, (45673/100000)⟩⟩]
def state2 : List Endpoint := [⟨356, false, (45673/100000)⟩, ⟨368, true, (110641/500000)⟩, ⟨146, true, (286113/1000000)⟩, ⟨268, true, (7919/62500)⟩, ⟨356, true, (430061/1000000)⟩, ⟨258, true, (216899/500000)⟩, ⟨38, true, (183493/500000)⟩, ⟨28, true, (148267/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨356, false, (45673/100000)⟩, ⟨146, true, (286113/1000000)⟩, ⟨367, true, (244061/1000000)⟩, ⟨145, false, (106141420303/250000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (143858579697/250000000000)⟩]
theorem retainChecked3 : references state2 [0, 2, 8, 24, 33, 35, 39, 42] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [0, 4, 2, 6, 7, 3, 1], ⟨147, false, (15247/200000)⟩⟩]
def state3 : List Endpoint := [⟨147, false, (15247/200000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  exact false_of_endpoints (index := areaIndex (4,1,7))
    (l := 6) (u := 0) (low := (93/1000)) (high := (15247/200000))
    hstate3 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpppm.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS
  exact Stage1.excluded p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpppmppp
