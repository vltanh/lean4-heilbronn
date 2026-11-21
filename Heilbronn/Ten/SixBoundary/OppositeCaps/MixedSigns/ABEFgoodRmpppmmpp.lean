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

/-! The scalar contradiction of the AB/EF route Rmpppmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpppmmpp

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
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

def seeds : List Endpoint := [⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (724173/1000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨156, true, (16851021447/125000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (1606366247781/5500000000000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (35944106923/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((35944106923/50000000000))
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
    cap_seed hs (2,1,9) false (313422289171/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((313422289171/550000000000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (37673/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-37673/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,5,8,9⟩
def clause : Clause := [[(1,[25, 89]), (-1,[28, 59]), (-1,[29, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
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
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 2 6 8
def clause : Clause := [[(-1,[26, 148]), (-1,[268, 14]), (-1,[68, 124]), (1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 1 0 3 6 8
def clause : Clause := [[(-1,[36, 158]), (-1,[368, 15]), (-1,[68, 135]), (1,[38, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,2,3,9⟩
def clause : Clause := [[(-1,[25, 359]), (1,[35, 259]), (-1,[59, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 6 2 5 1 9
def clause : Clause := [[(1,[125, 69]), (-1,[159, 26]), (-1,[129, 56]), (-1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (1,[356, 157]), (-1,[357, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 8 2 5 1 9
def clause : Clause := [[(1,[125, 89]), (-1,[159, 28]), (-1,[129, 58]), (-1,[259, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [[(-1,[27, 358]), (1,[278, 35]), (-1,[78, 235]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C64.terms (by
      have h := p.upper_area.2
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    signed_clause hs C83.terms (by
      have h := p.upper_area.1
      norm_num [C83.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 66, 57], ⟨368, false, (365539/1000000)⟩⟩, ⟨.polynomial 1, [52, 49, 28], ⟨125, true, (40101/125000)⟩⟩, ⟨.polynomial 2, [72, 63, 71, 64, 21], ⟨89, true, (10121/62500)⟩⟩, ⟨.polynomial 3, [70, 65, 68, 66, 18], ⟨18, true, (25299/200000)⟩⟩, ⟨.polynomial 4, [72, 63, 71, 65, 16], ⟨15, true, (111143/1000000)⟩⟩, ⟨.polynomial 5, [73, 62, 71, 67, 18], ⟨56, true, (166269/1000000)⟩⟩, ⟨.polynomial 6, [74, 47, 71, 49, 22], ⟨358, true, (135947/1000000)⟩⟩, ⟨.polynomial 7, [50, 36, 49, 38, 8], ⟨347, true, (1017/10000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (1017/10000)⟩, ⟨358, true, (135947/1000000)⟩, ⟨56, true, (166269/1000000)⟩, ⟨15, true, (111143/1000000)⟩, ⟨18, true, (25299/200000)⟩, ⟨89, true, (10121/62500)⟩, ⟨125, true, (40101/125000)⟩, ⟨368, false, (365539/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 38, 49, 40, 13], ⟨148, true, (122939/1000000)⟩⟩, ⟨.polynomial 9, [81, 46, 77, 59, 18], ⟨57, true, (62477/500000)⟩⟩, ⟨.polynomial 10, [78, 35, 5, 46, 14], ⟨59, true, (14063/125000)⟩⟩, ⟨.polynomial 11, [9, 48, 61, 50, 20], ⟨157, true, (98477/1000000)⟩⟩, ⟨.polynomial 12, [67, 37, 10, 48, 16], ⟨259, true, (135937/1000000)⟩⟩, ⟨.polynomial 13, [80, 45, 8, 55, 17], ⟨14, true, (37647/250000)⟩⟩, ⟨.polynomial 14, [79, 44, 76, 55, 17], ⟨48, true, (50653/500000)⟩⟩, ⟨.polynomial 15, [37, 88, 59, 83, 2, 81, 27], ⟨256, true, (4217/40000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (4217/40000)⟩, ⟨48, true, (50653/500000)⟩, ⟨14, true, (37647/250000)⟩, ⟨259, true, (135937/1000000)⟩, ⟨157, true, (98477/1000000)⟩, ⟨59, true, (14063/125000)⟩, ⟨57, true, (62477/500000)⟩, ⟨148, true, (122939/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [58, 6, 45, 84, 8, 11, 27], ⟨137, true, (95739/500000)⟩⟩, ⟨.polynomial 17, [65, 14, 61, 13, 64, 74, 35], ⟨169, true, (105383/1000000)⟩⟩, ⟨.polynomial 18, [84, 67, 75, 73, 83, 2, 37], ⟨368, true, (30639/250000)⟩⟩, ⟨.polynomial 19, [48, 68, 47, 17, 10, 69, 27], ⟨178, true, (97413/1000000)⟩⟩, ⟨.polynomial 20, [88, 64, 56, 91, 9, 74, 32], ⟨256, true, (61997/500000)⟩⟩, ⟨.polynomial 21, [92, 12, 66, 7, 78, 74, 39], ⟨146, true, (17651/125000)⟩⟩, ⟨.polynomial 22, [77, 51, 59, 75, 72, 64, 23], ⟨237, true, (205779/1000000)⟩⟩, ⟨.polynomial 23, [73, 14, 44, 76, 72, 52, 24], ⟨278, true, (150377/1000000)⟩⟩]
def state2 : List Endpoint := [⟨278, true, (150377/1000000)⟩, ⟨237, true, (205779/1000000)⟩, ⟨146, true, (17651/125000)⟩, ⟨256, true, (61997/500000)⟩, ⟨178, true, (97413/1000000)⟩, ⟨368, true, (30639/250000)⟩, ⟨169, true, (105383/1000000)⟩, ⟨137, true, (95739/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62, 53, 48, 66, 61, 2, 25], ⟨367, true, (147303/1000000)⟩⟩, ⟨.polynomial 25, [93, 54, 20, 17, 92, 56, 29], ⟨47, true, (119853/1000000)⟩⟩, ⟨.polynomial 26, [94, 54, 19, 0, 91, 57, 36], ⟨347, true, (129287/1000000)⟩⟩, ⟨.polynomial 27, [93, 53, 8, 22, 84, 66, 40], ⟨156, true, (36737/250000)⟩⟩, ⟨.polynomial 28, [67, 86, 23, 3, 95, 52, 43], ⟨167, true, (49333/500000)⟩⟩, ⟨.polynomial 29, [68, 86, 24, 10, 96, 52, 44], ⟨168, true, (156529/1000000)⟩⟩, ⟨.polynomial 30, [98, 10, 25, 64, 97, 51, 34], ⟨78, true, (1529/12500)⟩⟩, ⟨.polynomial 31, [46, 21, 68], ⟨37, false, (315677/500000)⟩⟩]
def state3 : List Endpoint := [⟨37, false, (315677/500000)⟩, ⟨78, true, (1529/12500)⟩, ⟨168, true, (156529/1000000)⟩, ⟨167, true, (49333/500000)⟩, ⟨156, true, (36737/250000)⟩, ⟨347, true, (129287/1000000)⟩, ⟨47, true, (119853/1000000)⟩, ⟨367, true, (147303/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [98, 90, 7], ⟨37, true, (333303/1000000)⟩⟩, ⟨.polynomial 33, [99, 90, 14], ⟨38, true, (77139/250000)⟩⟩, ⟨.polynomial 34, [24, 3, 55], ⟨58, true, (170137/500000)⟩⟩, ⟨.polynomial 35, [12, 85, 72], ⟨235, true, (391779/1000000)⟩⟩, ⟨.polynomial 36, [15, 84, 8], ⟨125, true, (181971/500000)⟩⟩, ⟨.polynomial 37, [87, 13, 58], ⟨258, true, (336377/1000000)⟩⟩, ⟨.polynomial 38, [86, 84, 9], ⟨127, true, (142333/500000)⟩⟩, ⟨.polynomial 39, [87, 84, 9], ⟨128, true, (342529/1000000)⟩⟩]
def state4 : List Endpoint := [⟨128, true, (342529/1000000)⟩, ⟨127, true, (142333/500000)⟩, ⟨258, true, (336377/1000000)⟩, ⟨125, true, (181971/500000)⟩, ⟨235, true, (391779/1000000)⟩, ⟨58, true, (170137/500000)⟩, ⟨38, true, (77139/250000)⟩, ⟨37, true, (333303/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨128, true, (342529/1000000)⟩, ⟨127, true, (142333/500000)⟩, ⟨258, true, (336377/1000000)⟩, ⟨125, true, (181971/500000)⟩, ⟨235, true, (391779/1000000)⟩, ⟨58, true, (170137/500000)⟩, ⟨38, true, (77139/250000)⟩, ⟨37, true, (333303/1000000)⟩, ⟨37, false, (315677/500000)⟩, ⟨168, true, (156529/1000000)⟩, ⟨347, true, (129287/1000000)⟩, ⟨47, true, (119853/1000000)⟩, ⟨237, true, (205779/1000000)⟩, ⟨256, true, (61997/500000)⟩, ⟨178, true, (97413/1000000)⟩, ⟨169, true, (105383/1000000)⟩, ⟨137, true, (95739/500000)⟩, ⟨48, true, (50653/500000)⟩, ⟨14, true, (37647/250000)⟩, ⟨157, true, (98477/1000000)⟩, ⟨59, true, (14063/125000)⟩, ⟨57, true, (62477/500000)⟩, ⟨148, true, (122939/1000000)⟩, ⟨358, true, (135947/1000000)⟩, ⟨56, true, (166269/1000000)⟩, ⟨15, true, (111143/1000000)⟩, ⟨368, false, (365539/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (724173/1000000)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨13, false, (39450144273/62500000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 17, 19, 20, 22, 23, 25, 26, 28, 29, 30, 31, 33, 34, 35, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 69, 70, 71, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 88, 90, 92, 93, 94, 96, 97, 99, 100, 104, 106, 107, 108, 110, 111, 113] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [64, 63, 15], ⟨129, true, (291383/1000000)⟩⟩, ⟨.polynomial 41, [20, 49, 15], ⟨158, true, (28889/100000)⟩⟩, ⟨.polynomial 42, [9, 42], ⟨78, true, (76803/500000)⟩⟩, ⟨.polynomial 43, [78, 11], ⟨17, true, (26703/250000)⟩⟩, ⟨.polynomial 44, [8, 39], ⟨234, true, (127529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,8, false⟩, [51, 18, 29, 83, 82, 7], ⟨268, true, (99297/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [52, 19, 30, 84, 77, 5, 56], ⟨169, true, (71359/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [52, 1, 77, 85, 25, 74, 29], ⟨146, true, (97999/500000)⟩⟩]
def state5 : List Endpoint := [⟨146, true, (97999/500000)⟩, ⟨169, true, (71359/500000)⟩, ⟨268, true, (99297/1000000)⟩, ⟨234, true, (127529/1000000)⟩, ⟨17, true, (26703/250000)⟩, ⟨78, true, (76803/500000)⟩, ⟨158, true, (28889/100000)⟩, ⟨129, true, (291383/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [53, 2, 78, 86, 4, 9, 22], ⟨167, true, (134053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [53, 72, 78, 87, 85, 13, 65], ⟨356, true, (73663/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [54, 73, 79, 88, 17, 22, 64], ⟨367, true, (152751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [55, 74, 80, 89, 32, 76, 58], ⟨567, true, (98407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [54, 2, 36, 86, 18, 35], ⟨368, true, (18587/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [54, 68, 85, 87, 30, 73, 35], ⟨468, true, (49317/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [54, 1, 84, 88, 90, 19], ⟨56, true, (87199/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [55, 2, 85, 89, 57, 38], ⟨356, false, (269983/500000)⟩⟩]
def state6 : List Endpoint := [⟨356, false, (269983/500000)⟩, ⟨56, true, (87199/500000)⟩, ⟨468, true, (49317/500000)⟩, ⟨368, true, (18587/125000)⟩, ⟨567, true, (98407/1000000)⟩, ⟨367, true, (152751/1000000)⟩, ⟨356, true, (73663/200000)⟩, ⟨167, true, (134053/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [56, 3, 86, 90, 41, 74, 14], ⟨156, true, (9879/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [53, 74, 82, 29, 20, 75], ⟨157, true, (6501/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [51, 11, 81, 82, 13, 79, 77], ⟨346, true, (39303/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [50, 1, 35, 76, 79, 71, 41], ⟨478, true, (48139/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [4, 8, 9, 77, 96, 5], ⟨57, true, (39129/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [5, 9, 10, 78, 96, 46, 93], ⟨17, true, (13203/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 10, 11, 79, 80, 5], ⟨157, true, (57657/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [52, 70, 77, 80, 91, 36, 86], ⟨267, true, (4849/50000)⟩⟩]
def state7 : List Endpoint := [⟨267, true, (4849/50000)⟩, ⟨157, true, (57657/500000)⟩, ⟨17, true, (13203/100000)⟩, ⟨57, true, (39129/250000)⟩, ⟨478, true, (48139/500000)⟩, ⟨346, true, (39303/200000)⟩, ⟨157, true, (6501/62500)⟩, ⟨156, true, (9879/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 1, 75, 77, 97, 9, 96], ⟨67, true, (26693/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [53, 2, 76, 78, 91, 27, 25], ⟨278, true, (176401/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [54, 3, 77, 79, 12, 75, 35], ⟨678, true, (34737/250000)⟩⟩, ⟨.polynomial 45, [105, 12, 40], ⟨25, true, (12231/31250)⟩⟩, ⟨.polynomial 46, [102, 101, 9], ⟨34, true, (76503/200000)⟩⟩, ⟨.polynomial 0, [103, 99, 16], ⟨38, true, (41837/125000)⟩⟩, ⟨.polynomial 47, [41, 9, 83], ⟨45, true, (369369/1000000)⟩⟩, ⟨.polynomial 48, [10, 28, 79], ⟨58, true, (201561/500000)⟩⟩]
def state8 : List Endpoint := [⟨58, true, (201561/500000)⟩, ⟨45, true, (369369/1000000)⟩, ⟨38, true, (41837/125000)⟩, ⟨34, true, (76503/200000)⟩, ⟨25, true, (12231/31250)⟩, ⟨678, true, (34737/250000)⟩, ⟨278, true, (176401/1000000)⟩, ⟨67, true, (26693/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨58, true, (201561/500000)⟩, ⟨45, true, (369369/1000000)⟩, ⟨38, true, (41837/125000)⟩, ⟨34, true, (76503/200000)⟩, ⟨25, true, (12231/31250)⟩, ⟨678, true, (34737/250000)⟩, ⟨278, true, (176401/1000000)⟩, ⟨67, true, (26693/250000)⟩, ⟨267, true, (4849/50000)⟩, ⟨157, true, (57657/500000)⟩, ⟨17, true, (13203/100000)⟩, ⟨478, true, (48139/500000)⟩, ⟨156, true, (9879/50000)⟩, ⟨356, false, (269983/500000)⟩, ⟨567, true, (98407/1000000)⟩, ⟨356, true, (73663/200000)⟩, ⟨167, true, (134053/1000000)⟩, ⟨146, true, (97999/500000)⟩, ⟨169, true, (71359/500000)⟩, ⟨78, true, (76803/500000)⟩, ⟨235, true, (391779/1000000)⟩, ⟨347, true, (129287/1000000)⟩, ⟨256, true, (61997/500000)⟩, ⟨59, true, (14063/125000)⟩, ⟨15, true, (111143/1000000)⟩, ⟨368, false, (365539/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 20, 22, 23, 24, 25, 29, 36, 42, 45, 52, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 110, 111] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 1, [22, 60, 12], ⟨125, true, (207287/500000)⟩⟩, ⟨.polynomial 49, [62, 7, 46], ⟨258, true, (362401/1000000)⟩⟩, ⟨.polynomial 50, [62, 10, 18], ⟨127, true, (324033/1000000)⟩⟩, ⟨.polynomial 51, [63, 62, 21], ⟨129, true, (164359/500000)⟩⟩, ⟨.polynomial 52, [53, 51, 13], ⟨145, true, (150657/500000)⟩⟩, ⟨.polynomial 53, [19, 50, 10], ⟨568, true, (66071/200000)⟩⟩, ⟨.polynomial 54, [9, 30, 76, 7, 45], ⟨14, true, (34279/200000)⟩⟩, ⟨.polynomial 3, [77, 7, 9, 31, 46], ⟨18, true, (88113/500000)⟩⟩]
def state9 : List Endpoint := [⟨18, true, (88113/500000)⟩, ⟨14, true, (34279/200000)⟩, ⟨568, true, (66071/200000)⟩, ⟨145, true, (150657/500000)⟩, ⟨129, true, (164359/500000)⟩, ⟨127, true, (324033/1000000)⟩, ⟨258, true, (362401/1000000)⟩, ⟨125, true, (207287/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 4, [79, 74, 78, 31, 45], ⟨15, true, (117827/1000000)⟩⟩, ⟨.polynomial 5, [80, 74, 78, 9, 47], ⟨56, true, (36999/200000)⟩⟩, ⟨.polynomial 6, [81, 66, 12, 68, 50], ⟨358, true, (36663/250000)⟩⟩, ⟨.polynomial 8, [68, 59, 67, 6, 42], ⟨148, true, (1267/10000)⟩⟩, ⟨.polynomial 55, [16, 64, 35, 32, 51], ⟨259, true, (18047/100000)⟩⟩, ⟨.polynomial 10, [84, 59, 4, 65, 43], ⟨59, true, (1147/10000)⟩⟩, ⟨.polynomial 56, [85, 28, 4, 67, 27], ⟨57, true, (158341/1000000)⟩⟩, ⟨.polynomial 14, [17, 63, 15, 71, 44], ⟨48, true, (130887/1000000)⟩⟩]
def state10 : List Endpoint := [⟨48, true, (130887/1000000)⟩, ⟨57, true, (158341/1000000)⟩, ⟨59, true, (1147/10000)⟩, ⟨259, true, (18047/100000)⟩, ⟨148, true, (1267/10000)⟩, ⟨358, true, (36663/250000)⟩, ⟨56, true, (36999/200000)⟩, ⟨15, true, (117827/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [38, 18, 10, 89, 14, 85, 55], ⟨268, true, (124721/1000000)⟩⟩, ⟨.polynomial 58, [63, 89, 13, 7, 4, 84, 50], ⟨69, true, (106679/1000000)⟩⟩, ⟨.polynomial 18, [87, 16, 83, 38, 20, 40, 61], ⟨368, true, (6731/40000)⟩⟩, ⟨.polynomial 19, [66, 17, 30, 18, 7, 80, 53], ⟨178, true, (123769/1000000)⟩⟩, ⟨.polynomial 20, [91, 79, 72, 92, 6, 84, 57], ⟨256, true, (24849/200000)⟩⟩, ⟨.polynomial 22, [41, 68, 74, 84, 82, 78, 48], ⟨237, true, (224861/1000000)⟩⟩, ⟨.polynomial 24, [37, 69, 36, 79, 75, 39, 49], ⟨367, true, (176117/1000000)⟩⟩, ⟨.polynomial 25, [94, 70, 14, 44, 93, 72, 53], ⟨47, true, (389/3125)⟩⟩]
def state11 : List Endpoint := [⟨47, true, (389/3125)⟩, ⟨367, true, (176117/1000000)⟩, ⟨237, true, (224861/1000000)⟩, ⟨256, true, (24849/200000)⟩, ⟨178, true, (123769/1000000)⟩, ⟨368, true, (6731/40000)⟩, ⟨69, true, (106679/1000000)⟩, ⟨268, true, (124721/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [95, 35, 13, 0, 26, 73, 59], ⟨347, true, (8793/62500)⟩⟩, ⟨.polynomial 29, [79, 90, 16, 6, 95, 19, 64], ⟨168, true, (90353/500000)⟩⟩, ⟨.polynomial 32, [95, 33, 3], ⟨37, true, (375889/1000000)⟩⟩, ⟨.polynomial 33, [96, 92, 8], ⟨38, true, (14171/40000)⟩⟩, ⟨.polynomial 34, [13, 47, 73], ⟨58, true, (404947/1000000)⟩⟩, ⟨.polynomial 35, [7, 90, 82], ⟨235, true, (410861/1000000)⟩⟩, ⟨.polynomial 36, [9, 90, 42], ⟨125, true, (16593/40000)⟩⟩, ⟨.polynomial 39, [91, 14, 5], ⟨128, true, (398427/1000000)⟩⟩]
def state12 : List Endpoint := [⟨128, true, (398427/1000000)⟩, ⟨125, true, (16593/40000)⟩, ⟨235, true, (410861/1000000)⟩, ⟨58, true, (404947/1000000)⟩, ⟨38, true, (14171/40000)⟩, ⟨37, true, (375889/1000000)⟩, ⟨168, true, (90353/500000)⟩, ⟨347, true, (8793/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 41, [41, 77, 12], ⟨158, true, (332083/1000000)⟩⟩, ⟨.polynomial 44, [3, 67], ⟨234, true, (6687/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [77, 13, 24, 106, 100, 30, 80], ⟨169, true, (19841/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 18, 100, 107, 28, 98, 23], ⟨146, true, (204709/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [78, 19, 101, 108, 27, 5, 3], ⟨156, true, (212777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [79, 20, 102, 109, 47, 34, 17], ⟨167, true, (163019/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 97, 20, 110, 109, 8, 90], ⟨356, true, (187413/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [80, 98, 21, 111, 24, 100, 83], ⟨567, true, (104057/1000000)⟩⟩]
def state13 : List Endpoint := [⟨567, true, (104057/1000000)⟩, ⟨356, true, (187413/500000)⟩, ⟨167, true, (163019/1000000)⟩, ⟨156, true, (212777/1000000)⟩, ⟨146, true, (204709/1000000)⟩, ⟨169, true, (19841/125000)⟩, ⟨234, true, (6687/50000)⟩, ⟨158, true, (332083/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨567, true, (104057/1000000)⟩, ⟨356, true, (187413/500000)⟩, ⟨167, true, (163019/1000000)⟩, ⟨156, true, (212777/1000000)⟩, ⟨146, true, (204709/1000000)⟩, ⟨169, true, (19841/125000)⟩, ⟨234, true, (6687/50000)⟩, ⟨128, true, (398427/1000000)⟩, ⟨235, true, (410861/1000000)⟩, ⟨58, true, (404947/1000000)⟩, ⟨38, true, (14171/40000)⟩, ⟨37, true, (375889/1000000)⟩, ⟨168, true, (90353/500000)⟩, ⟨347, true, (8793/62500)⟩, ⟨47, true, (389/3125)⟩, ⟨367, true, (176117/1000000)⟩, ⟨256, true, (24849/200000)⟩, ⟨178, true, (123769/1000000)⟩, ⟨48, true, (130887/1000000)⟩, ⟨57, true, (158341/1000000)⟩, ⟨59, true, (1147/10000)⟩, ⟨358, true, (36663/250000)⟩, ⟨56, true, (36999/200000)⟩, ⟨15, true, (117827/1000000)⟩, ⟨18, true, (88113/500000)⟩, ⟨568, true, (66071/200000)⟩, ⟨258, true, (362401/1000000)⟩, ⟨368, false, (365539/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨345, true, (37673/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 24, 25, 26, 29, 30, 31, 32, 34, 38, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [41, 1, 22, 71, 41], ⟨56, false, (190741/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [42, 2, 23, 72, 11, 22], ⟨368, true, (172411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [43, 3, 24, 73, 20, 60, 52], ⟨468, true, (2743/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [44, 58, 22, 14, 21, 61, 53], ⟨478, true, (24287/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [44, 2, 71, 75, 44], ⟨36, false, (17883/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [45, 3, 72, 76, 78, 14], ⟨56, true, (185303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [46, 4, 73, 77, 47, 27], ⟨356, false, (538161/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [41, 12, 68, 69, 13, 66, 64], ⟨346, true, (200699/1000000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (200699/1000000)⟩, ⟨356, false, (538161/1000000)⟩, ⟨56, true, (185303/1000000)⟩, ⟨36, false, (17883/62500)⟩, ⟨478, true, (24287/250000)⟩, ⟨468, true, (2743/25000)⟩, ⟨368, true, (172411/1000000)⟩, ⟨56, false, (190741/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [1, 8, 23, 63, 49, 3], ⟨37, false, (293883/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 9, 24, 64, 82, 3], ⟨57, true, (166211/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [3, 10, 25, 65, 82, 33, 79], ⟨17, true, (137089/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [4, 11, 26, 66, 21, 48, 78], ⟨78, false, (43893/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [5, 12, 27, 67, 68, 15], ⟨157, true, (12301/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [43, 59, 65, 68, 79, 29, 74], ⟨267, true, (24253/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [43, 1, 63, 65, 32, 23, 38], ⟨78, true, (18493/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [44, 2, 64, 66, 79, 41, 22], ⟨278, true, (95131/500000)⟩⟩]
def state15 : List Endpoint := [⟨278, true, (95131/500000)⟩, ⟨78, true, (18493/100000)⟩, ⟨267, true, (24253/250000)⟩, ⟨157, true, (12301/100000)⟩, ⟨78, false, (43893/100000)⟩, ⟨17, true, (137089/1000000)⟩, ⟨57, true, (166211/1000000)⟩, ⟨37, false, (293883/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [45, 3, 65, 67, 13, 41, 28], ⟨678, true, (159063/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [45, 34, 64, 4, 11, 86, 84], ⟨67, true, (108891/1000000)⟩⟩, ⟨.polynomial 45, [92, 12, 34], ⟨25, true, (100637/250000)⟩⟩, ⟨.polynomial 46, [90, 89, 11], ⟨34, true, (386699/1000000)⟩⟩, ⟨.polynomial 59, [91, 2, 35], ⟨37, true, (47251/125000)⟩⟩, ⟨.polynomial 0, [92, 88, 19], ⟨38, true, (358411/1000000)⟩⟩, ⟨.polynomial 47, [36, 12, 73], ⟨45, true, (383691/1000000)⟩⟩, ⟨.polynomial 48, [13, 8, 70], ⟨58, true, (444141/1000000)⟩⟩]
def state16 : List Endpoint := [⟨58, true, (444141/1000000)⟩, ⟨45, true, (383691/1000000)⟩, ⟨38, true, (358411/1000000)⟩, ⟨37, true, (47251/125000)⟩, ⟨34, true, (386699/1000000)⟩, ⟨25, true, (100637/250000)⟩, ⟨67, true, (108891/1000000)⟩, ⟨678, true, (159063/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 1, [40, 86, 27], ⟨125, true, (215011/500000)⟩⟩, ⟨.polynomial 49, [88, 9, 72], ⟨258, true, (188131/500000)⟩⟩, ⟨.polynomial 50, [88, 12, 28], ⟨127, true, (353031/1000000)⟩⟩, ⟨.polynomial 51, [89, 88, 32], ⟨129, true, (43091/125000)⟩⟩, ⟨.polynomial 52, [79, 77, 15], ⟨145, true, (30901/100000)⟩⟩, ⟨.polynomial 53, [29, 76, 12], ⟨568, true, (8903/25000)⟩⟩, ⟨.polynomial 54, [10, 53, 102, 7, 71], ⟨14, true, (179691/1000000)⟩⟩, ⟨.polynomial 3, [103, 7, 9, 54, 72], ⟨18, true, (24453/125000)⟩⟩]
def state17 : List Endpoint := [⟨18, true, (24453/125000)⟩, ⟨14, true, (179691/1000000)⟩, ⟨568, true, (8903/25000)⟩, ⟨145, true, (30901/100000)⟩, ⟨129, true, (43091/125000)⟩, ⟨127, true, (353031/1000000)⟩, ⟨258, true, (188131/500000)⟩, ⟨125, true, (215011/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 4, [105, 100, 104, 52, 71], ⟨15, true, (5929/50000)⟩⟩, ⟨.polynomial 5, [106, 100, 104, 9, 73], ⟨56, true, (23989/125000)⟩⟩, ⟨.polynomial 6, [107, 92, 12, 94, 76], ⟨358, true, (15121/100000)⟩⟩, ⟨.polynomial 8, [94, 85, 93, 6, 68], ⟨148, true, (127997/1000000)⟩⟩, ⟨.polynomial 55, [17, 90, 56, 44, 77], ⟨259, true, (7509/40000)⟩⟩, ⟨.polynomial 10, [110, 85, 4, 91, 69], ⟨59, true, (114947/1000000)⟩⟩, ⟨.polynomial 56, [111, 38, 4, 93, 31], ⟨57, true, (167353/1000000)⟩⟩, ⟨.polynomial 60, [110, 9, 106, 40, 38], ⟨368, true, (89097/500000)⟩⟩]
def state18 : List Endpoint := [⟨368, true, (89097/500000)⟩, ⟨57, true, (167353/1000000)⟩, ⟨59, true, (114947/1000000)⟩, ⟨259, true, (7509/40000)⟩, ⟨148, true, (127997/1000000)⟩, ⟨358, true, (15121/100000)⟩, ⟨56, true, (23989/125000)⟩, ⟨15, true, (5929/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨368, true, (89097/500000)⟩, ⟨57, true, (167353/1000000)⟩, ⟨59, true, (114947/1000000)⟩, ⟨259, true, (7509/40000)⟩, ⟨148, true, (127997/1000000)⟩, ⟨358, true, (15121/100000)⟩, ⟨56, true, (23989/125000)⟩, ⟨15, true, (5929/50000)⟩, ⟨18, true, (24453/125000)⟩, ⟨14, true, (179691/1000000)⟩, ⟨568, true, (8903/25000)⟩, ⟨129, true, (43091/125000)⟩, ⟨127, true, (353031/1000000)⟩, ⟨258, true, (188131/500000)⟩, ⟨125, true, (215011/500000)⟩, ⟨58, true, (444141/1000000)⟩, ⟨38, true, (358411/1000000)⟩, ⟨37, true, (47251/125000)⟩, ⟨67, true, (108891/1000000)⟩, ⟨78, true, (18493/100000)⟩, ⟨157, true, (12301/100000)⟩, ⟨78, false, (43893/100000)⟩, ⟨17, true, (137089/1000000)⟩, ⟨37, false, (293883/500000)⟩, ⟨478, true, (24287/250000)⟩, ⟨567, true, (104057/1000000)⟩, ⟨356, true, (187413/500000)⟩, ⟨156, true, (212777/1000000)⟩, ⟨146, true, (204709/1000000)⟩, ⟨235, true, (410861/1000000)⟩, ⟨347, true, (8793/62500)⟩, ⟨47, true, (389/3125)⟩, ⟨256, true, (24849/200000)⟩, ⟨368, false, (365539/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨135, false, (212327/250000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 22, 25, 27, 28, 29, 31, 36, 40, 41, 43, 44, 48, 53, 54, 56, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 14, [16, 56, 15, 64, 37], ⟨48, true, (142371/1000000)⟩⟩, ⟨.polynomial 57, [33, 17, 11, 81, 14, 77, 48], ⟨268, true, (33157/250000)⟩⟩, ⟨.polynomial 58, [56, 81, 13, 8, 5, 76, 43], ⟨69, true, (114127/1000000)⟩⟩, ⟨.polynomial 61, [59, 20, 8, 34, 67, 4, 24], ⟨345, true, (158433/1000000)⟩⟩, ⟨.polynomial 19, [59, 17, 28, 18, 8, 72, 46], ⟨178, true, (128509/1000000)⟩⟩, ⟨.polynomial 20, [83, 71, 65, 84, 7, 76, 50], ⟨256, true, (62137/500000)⟩⟩, ⟨.polynomial 22, [35, 61, 67, 76, 74, 71, 41], ⟨237, true, (22809/100000)⟩⟩, ⟨.polynomial 24, [33, 62, 32, 72, 68, 35, 42], ⟨367, true, (91661/500000)⟩⟩]
def state19 : List Endpoint := [⟨367, true, (91661/500000)⟩, ⟨237, true, (22809/100000)⟩, ⟨256, true, (62137/500000)⟩, ⟨178, true, (128509/1000000)⟩, ⟨345, true, (158433/1000000)⟩, ⟨69, true, (114127/1000000)⟩, ⟨268, true, (33157/250000)⟩, ⟨48, true, (142371/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 25, [86, 63, 15, 38, 85, 65, 46], ⟨47, true, (126187/1000000)⟩⟩, ⟨.polynomial 26, [87, 33, 14, 0, 25, 66, 52], ⟨347, true, (145089/1000000)⟩⟩, ⟨.polynomial 29, [72, 82, 17, 10, 87, 20, 57], ⟨168, true, (11919/62500)⟩⟩, ⟨.polynomial 32, [87, 29, 3], ⟨37, true, (385213/1000000)⟩⟩, ⟨.polynomial 33, [88, 84, 12], ⟨38, true, (182097/500000)⟩⟩, ⟨.polynomial 34, [14, 32, 66], ⟨58, true, (445283/1000000)⟩⟩, ⟨.polynomial 35, [7, 82, 75], ⟨235, true, (41409/100000)⟩⟩, ⟨.polynomial 36, [9, 82, 42], ⟨125, true, (430051/1000000)⟩⟩]
def state20 : List Endpoint := [⟨125, true, (430051/1000000)⟩, ⟨235, true, (41409/100000)⟩, ⟨58, true, (445283/1000000)⟩, ⟨38, true, (182097/500000)⟩, ⟨37, true, (385213/1000000)⟩, ⟨168, true, (11919/62500)⟩, ⟨347, true, (145089/1000000)⟩, ⟨47, true, (126187/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 39, [83, 14, 5], ⟨128, true, (104083/250000)⟩⟩, ⟨.polynomial 62, [78, 9, 42], ⟨356, true, (380379/1000000)⟩⟩, ⟨.polynomial 41, [38, 71, 13], ⟨158, true, (344519/1000000)⟩⟩, ⟨.polynomial 63, [6, 42], ⟨378, true, (30989/200000)⟩⟩, ⟨.polynomial 44, [5, 62], ⟨234, true, (134791/1000000)⟩⟩, ⟨.polynomial 64, [17], ⟨135, false, (841567/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [73, 16, 28, 101, 95, 33, 76], ⟨169, true, (165817/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 21, 95, 102, 32, 93, 27], ⟨146, true, (8333/40000)⟩⟩]
def state21 : List Endpoint := [⟨146, true, (8333/40000)⟩, ⟨169, true, (165817/1000000)⟩, ⟨135, false, (841567/1000000)⟩, ⟨234, true, (134791/1000000)⟩, ⟨378, true, (30989/200000)⟩, ⟨158, true, (344519/1000000)⟩, ⟨356, true, (380379/1000000)⟩, ⟨128, true, (104083/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [74, 22, 96, 103, 31, 8, 5], ⟨156, true, (218387/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [75, 23, 97, 104, 47, 37, 20], ⟨167, true, (172479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [75, 92, 23, 105, 27, 94, 78], ⟨567, true, (52791/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [74, 9, 33, 103, 74], ⟨36, false, (277017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [75, 10, 34, 104, 75], ⟨56, false, (375929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [76, 11, 35, 105, 16, 34], ⟨368, true, (44917/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 12, 36, 106, 29, 94, 86], ⟨468, true, (115111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [78, 92, 32, 19, 30, 95, 87], ⟨478, true, (49203/500000)⟩⟩]
def state22 : List Endpoint := [⟨478, true, (49203/500000)⟩, ⟨468, true, (115111/1000000)⟩, ⟨368, true, (44917/250000)⟩, ⟨56, false, (375929/1000000)⟩, ⟨36, false, (277017/1000000)⟩, ⟨567, true, (52791/500000)⟩, ⟨167, true, (172479/1000000)⟩, ⟨156, true, (218387/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨478, true, (49203/500000)⟩, ⟨468, true, (115111/1000000)⟩, ⟨368, true, (44917/250000)⟩, ⟨56, false, (375929/1000000)⟩, ⟨36, false, (277017/1000000)⟩, ⟨567, true, (52791/500000)⟩, ⟨167, true, (172479/1000000)⟩, ⟨156, true, (218387/1000000)⟩, ⟨146, true, (8333/40000)⟩, ⟨169, true, (165817/1000000)⟩, ⟨135, false, (841567/1000000)⟩, ⟨234, true, (134791/1000000)⟩, ⟨378, true, (30989/200000)⟩, ⟨128, true, (104083/250000)⟩, ⟨235, true, (41409/100000)⟩, ⟨58, true, (445283/1000000)⟩, ⟨38, true, (182097/500000)⟩, ⟨168, true, (11919/62500)⟩, ⟨347, true, (145089/1000000)⟩, ⟨47, true, (126187/1000000)⟩, ⟨367, true, (91661/500000)⟩, ⟨256, true, (62137/500000)⟩, ⟨178, true, (128509/1000000)⟩, ⟨345, true, (158433/1000000)⟩, ⟨48, true, (142371/1000000)⟩, ⟨59, true, (114947/1000000)⟩, ⟨358, true, (15121/100000)⟩, ⟨15, true, (5929/50000)⟩, ⟨18, true, (24453/125000)⟩, ⟨568, true, (8903/25000)⟩, ⟨258, true, (188131/500000)⟩, ⟨368, false, (365539/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 31, 34, 37, 39, 40, 42, 45, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [43, 2, 69, 73, 75, 15], ⟨56, true, (24013/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [44, 3, 70, 74, 45, 27], ⟨356, false, (33587/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [39, 11, 65, 66, 13, 64, 62], ⟨346, true, (201407/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [1, 8, 23, 61, 47, 7], ⟨37, false, (145851/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 9, 24, 62, 79, 3], ⟨57, true, (42399/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [3, 10, 25, 63, 79, 32, 76], ⟨17, true, (138269/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [4, 11, 26, 64, 22, 46, 75], ⟨78, false, (216539/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [5, 12, 27, 65, 5], ⟨367, false, (33881/100000)⟩⟩]
def state23 : List Endpoint := [⟨367, false, (33881/100000)⟩, ⟨78, false, (216539/500000)⟩, ⟨17, true, (138269/1000000)⟩, ⟨57, true, (42399/250000)⟩, ⟨37, false, (145851/250000)⟩, ⟨346, true, (201407/1000000)⟩, ⟨356, false, (33587/62500)⟩, ⟨56, true, (24013/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 13, 28, 66, 67, 15], ⟨157, true, (62711/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [43, 58, 64, 67, 77, 30, 72], ⟨267, true, (12127/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [43, 1, 62, 64, 34, 25, 38], ⟨78, true, (40527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [44, 2, 63, 65, 77, 41, 24], ⟨278, true, (195637/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [45, 3, 64, 66, 13, 41, 29], ⟨678, true, (168681/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [45, 35, 63, 4, 12, 84, 82], ⟨67, true, (27679/250000)⟩⟩, ⟨.polynomial 45, [90, 13, 35], ⟨25, true, (204689/500000)⟩⟩, ⟨.polynomial 46, [88, 87, 12], ⟨34, true, (387407/1000000)⟩⟩]
def state24 : List Endpoint := [⟨34, true, (387407/1000000)⟩, ⟨25, true, (204689/500000)⟩, ⟨67, true, (27679/250000)⟩, ⟨678, true, (168681/1000000)⟩, ⟨278, true, (195637/1000000)⟩, ⟨78, true, (40527/200000)⟩, ⟨267, true, (12127/125000)⟩, ⟨157, true, (62711/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 59, [89, 2, 36], ⟨37, true, (193519/500000)⟩⟩, ⟨.polynomial 0, [90, 86, 19], ⟨38, true, (91417/250000)⟩⟩, ⟨.polynomial 47, [37, 13, 72], ⟨45, true, (388783/1000000)⟩⟩, ⟨.polynomial 48, [14, 8, 69], ⟨58, true, (465231/1000000)⟩⟩, ⟨.polynomial 1, [41, 84, 27], ⟨125, true, (435661/1000000)⟩⟩, ⟨.polynomial 49, [86, 9, 71], ⟨258, true, (381637/1000000)⟩⟩, ⟨.polynomial 50, [86, 12, 28], ⟨127, true, (72499/200000)⟩⟩, ⟨.polynomial 51, [87, 86, 32], ⟨129, true, (351817/1000000)⟩⟩]
def state25 : List Endpoint := [⟨129, true, (351817/1000000)⟩, ⟨127, true, (72499/200000)⟩, ⟨258, true, (381637/1000000)⟩, ⟨125, true, (435661/1000000)⟩, ⟨58, true, (465231/1000000)⟩, ⟨45, true, (388783/1000000)⟩, ⟨38, true, (91417/250000)⟩, ⟨37, true, (193519/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 65, [82, 44, 29], ⟨356, true, (23869/62500)⟩⟩, ⟨.polynomial 52, [79, 77, 16], ⟨145, true, (155711/500000)⟩⟩, ⟨.polynomial 53, [31, 76, 13], ⟨568, true, (367263/1000000)⟩⟩, ⟨.polynomial 54, [11, 54, 101, 8, 71], ⟨14, true, (36361/200000)⟩⟩, ⟨.polynomial 3, [102, 8, 10, 55, 72], ⟨18, true, (50971/250000)⟩⟩, ⟨.polynomial 4, [104, 99, 103, 54, 71], ⟨15, true, (14833/125000)⟩⟩, ⟨.polynomial 5, [105, 99, 103, 10, 73], ⟨56, true, (48867/250000)⟩⟩, ⟨.polynomial 6, [106, 92, 13, 54, 76], ⟨358, true, (31243/200000)⟩⟩]
def state26 : List Endpoint := [⟨358, true, (31243/200000)⟩, ⟨56, true, (48867/250000)⟩, ⟨15, true, (14833/125000)⟩, ⟨18, true, (50971/250000)⟩, ⟨14, true, (36361/200000)⟩, ⟨568, true, (367263/1000000)⟩, ⟨145, true, (155711/500000)⟩, ⟨356, true, (23869/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 8, [94, 85, 93, 6, 68], ⟨148, true, (128403/1000000)⟩⟩, ⟨.polynomial 55, [18, 90, 58, 47, 77], ⟨259, true, (7621/40000)⟩⟩, ⟨.polynomial 10, [109, 85, 4, 91, 44], ⟨59, true, (1813/15625)⟩⟩, ⟨.polynomial 56, [110, 40, 4, 93, 33], ⟨57, true, (85089/500000)⟩⟩, ⟨.polynomial 60, [109, 9, 105, 11, 39], ⟨368, true, (92667/500000)⟩⟩, ⟨.polynomial 66, [95, 24, 49, 42, 29], ⟨578, true, (47293/500000)⟩⟩, ⟨.polynomial 14, [20, 91, 18, 99, 73], ⟨48, true, (147399/1000000)⟩⟩, ⟨.polynomial 57, [60, 21, 12, 116, 17, 112, 83], ⟨268, true, (135511/1000000)⟩⟩]
def state27 : List Endpoint := [⟨268, true, (135511/1000000)⟩, ⟨48, true, (147399/1000000)⟩, ⟨578, true, (47293/500000)⟩, ⟨368, true, (92667/500000)⟩, ⟨57, true, (85089/500000)⟩, ⟨59, true, (1813/15625)⟩, ⟨259, true, (7621/40000)⟩, ⟨148, true, (128403/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨268, true, (135511/1000000)⟩, ⟨48, true, (147399/1000000)⟩, ⟨578, true, (47293/500000)⟩, ⟨368, true, (92667/500000)⟩, ⟨57, true, (85089/500000)⟩, ⟨59, true, (1813/15625)⟩, ⟨259, true, (7621/40000)⟩, ⟨148, true, (128403/1000000)⟩, ⟨358, true, (31243/200000)⟩, ⟨56, true, (48867/250000)⟩, ⟨15, true, (14833/125000)⟩, ⟨18, true, (50971/250000)⟩, ⟨14, true, (36361/200000)⟩, ⟨568, true, (367263/1000000)⟩, ⟨356, true, (23869/62500)⟩, ⟨129, true, (351817/1000000)⟩, ⟨127, true, (72499/200000)⟩, ⟨258, true, (381637/1000000)⟩, ⟨125, true, (435661/1000000)⟩, ⟨38, true, (91417/250000)⟩, ⟨37, true, (193519/500000)⟩, ⟨67, true, (27679/250000)⟩, ⟨678, true, (168681/1000000)⟩, ⟨278, true, (195637/1000000)⟩, ⟨78, true, (40527/200000)⟩, ⟨157, true, (62711/500000)⟩, ⟨78, false, (216539/500000)⟩, ⟨17, true, (138269/1000000)⟩, ⟨37, false, (145851/250000)⟩, ⟨478, true, (49203/500000)⟩, ⟨567, true, (52791/500000)⟩, ⟨156, true, (218387/1000000)⟩, ⟨146, true, (8333/40000)⟩, ⟨135, false, (841567/1000000)⟩, ⟨235, true, (41409/100000)⟩, ⟨347, true, (145089/1000000)⟩, ⟨47, true, (126187/1000000)⟩, ⟨368, false, (365539/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (13937993079/31250000000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 26, 27, 28, 29, 31, 33, 34, 36, 40, 45, 47, 48, 50, 54, 58, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 16, [67, 4, 57, 80, 35, 10, 47], ⟨137, true, (114783/500000)⟩⟩, ⟨.polynomial 58, [57, 82, 16, 10, 7, 77, 45], ⟨69, true, (117679/1000000)⟩⟩, ⟨.polynomial 61, [60, 22, 10, 38, 68, 6, 28], ⟨345, true, (82587/500000)⟩⟩, ⟨.polynomial 19, [60, 20, 32, 21, 10, 73, 48], ⟨178, true, (130877/1000000)⟩⟩, ⟨.polynomial 20, [84, 72, 66, 85, 9, 77, 52], ⟨256, true, (124397/1000000)⟩⟩, ⟨.polynomial 22, [39, 62, 68, 77, 75, 72, 44], ⟨237, true, (57159/250000)⟩⟩, ⟨.polynomial 24, [20, 63, 36, 73, 69, 38, 45], ⟨367, true, (186381/1000000)⟩⟩, ⟨.polynomial 25, [87, 64, 17, 42, 86, 66, 40], ⟨47, true, (63991/500000)⟩⟩]
def state28 : List Endpoint := [⟨47, true, (63991/500000)⟩, ⟨367, true, (186381/1000000)⟩, ⟨237, true, (57159/250000)⟩, ⟨256, true, (124397/1000000)⟩, ⟨178, true, (130877/1000000)⟩, ⟨345, true, (82587/500000)⟩, ⟨69, true, (117679/1000000)⟩, ⟨137, true, (114783/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 26, [88, 37, 16, 0, 27, 67, 54], ⟨347, true, (148067/1000000)⟩⟩, ⟨.polynomial 29, [73, 83, 19, 12, 88, 22, 59], ⟨168, true, (9769/50000)⟩⟩, ⟨.polynomial 32, [88, 31, 3], ⟨37, true, (390097/1000000)⟩⟩, ⟨.polynomial 33, [89, 85, 14], ⟨38, true, (185667/500000)⟩⟩, ⟨.polynomial 34, [16, 36, 14], ⟨58, true, (467399/1000000)⟩⟩, ⟨.polynomial 35, [7, 83, 76], ⟨235, true, (103659/250000)⟩⟩, ⟨.polynomial 36, [9, 83, 45], ⟨125, true, (54473/125000)⟩⟩, ⟨.polynomial 37, [85, 38, 17], ⟨258, true, (383223/1000000)⟩⟩]
def state29 : List Endpoint := [⟨258, true, (383223/1000000)⟩, ⟨125, true, (54473/125000)⟩, ⟨235, true, (103659/250000)⟩, ⟨58, true, (467399/1000000)⟩, ⟨38, true, (185667/500000)⟩, ⟨37, true, (390097/1000000)⟩, ⟨168, true, (9769/50000)⟩, ⟨347, true, (148067/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 39, [85, 16, 6], ⟨128, true, (423891/1000000)⟩⟩, ⟨.polynomial 67, [80, 16, 42], ⟨135, true, (111997/250000)⟩⟩, ⟨.polynomial 62, [81, 11, 48], ⟨356, true, (384963/1000000)⟩⟩, ⟨.polynomial 41, [44, 21, 15], ⟨158, true, (70177/200000)⟩⟩, ⟨.polynomial 68, [50, 22, 42], ⟨568, true, (368849/1000000)⟩⟩, ⟨.polynomial 63, [9, 49], ⟨378, true, (79783/500000)⟩⟩, ⟨.polynomial 44, [8, 67], ⟨234, true, (134969/1000000)⟩⟩, ⟨.polynomial 64, [20], ⟨135, false, (417413/500000)⟩⟩]
def state30 : List Endpoint := [⟨135, false, (417413/500000)⟩, ⟨234, true, (134969/1000000)⟩, ⟨378, true, (79783/500000)⟩, ⟨568, true, (368849/1000000)⟩, ⟨158, true, (70177/200000)⟩, ⟨356, true, (384963/1000000)⟩, ⟨135, true, (111997/250000)⟩, ⟨128, true, (423891/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [78, 19, 33, 105, 99, 39, 80], ⟨169, true, (33851/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 25, 99, 106, 37, 97, 32], ⟨146, true, (41883/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [79, 26, 100, 107, 36, 11, 6], ⟨156, true, (220687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [80, 27, 101, 108, 54, 43, 23], ⟨167, true, (175893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [80, 96, 26, 109, 32, 98, 83], ⟨567, true, (5303/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [79, 10, 38, 107, 79], ⟨36, false, (268877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [80, 11, 39, 108, 80], ⟨56, false, (74269/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [81, 12, 40, 109, 19, 39], ⟨368, true, (185419/1000000)⟩⟩]
def state31 : List Endpoint := [⟨368, true, (185419/1000000)⟩, ⟨56, false, (74269/200000)⟩, ⟨36, false, (268877/1000000)⟩, ⟨567, true, (5303/50000)⟩, ⟨167, true, (175893/1000000)⟩, ⟨156, true, (220687/1000000)⟩, ⟨146, true, (41883/200000)⟩, ⟨169, true, (33851/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨368, true, (185419/1000000)⟩, ⟨56, false, (74269/200000)⟩, ⟨36, false, (268877/1000000)⟩, ⟨567, true, (5303/50000)⟩, ⟨167, true, (175893/1000000)⟩, ⟨156, true, (220687/1000000)⟩, ⟨146, true, (41883/200000)⟩, ⟨169, true, (33851/200000)⟩, ⟨135, false, (417413/500000)⟩, ⟨234, true, (134969/1000000)⟩, ⟨378, true, (79783/500000)⟩, ⟨568, true, (368849/1000000)⟩, ⟨356, true, (384963/1000000)⟩, ⟨135, true, (111997/250000)⟩, ⟨128, true, (423891/1000000)⟩, ⟨258, true, (383223/1000000)⟩, ⟨235, true, (103659/250000)⟩, ⟨58, true, (467399/1000000)⟩, ⟨38, true, (185667/500000)⟩, ⟨37, true, (390097/1000000)⟩, ⟨168, true, (9769/50000)⟩, ⟨347, true, (148067/1000000)⟩, ⟨47, true, (63991/500000)⟩, ⟨367, true, (186381/1000000)⟩, ⟨256, true, (124397/1000000)⟩, ⟨178, true, (130877/1000000)⟩, ⟨345, true, (82587/500000)⟩, ⟨137, true, (114783/500000)⟩, ⟨48, true, (147399/1000000)⟩, ⟨57, true, (85089/500000)⟩, ⟨59, true, (1813/15625)⟩, ⟨358, true, (31243/200000)⟩, ⟨56, true, (48867/250000)⟩, ⟨15, true, (14833/125000)⟩, ⟨18, true, (50971/250000)⟩, ⟨368, false, (365539/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 33, 36, 37, 40, 41, 42, 43, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [48, 12, 32, 75, 28, 63, 56], ⟨468, true, (117657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [49, 62, 30, 20, 29, 64, 57], ⟨478, true, (24739/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [49, 2, 73, 77, 79, 19], ⟨56, true, (97917/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [50, 3, 74, 78, 51, 34], ⟨356, false, (134137/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [45, 11, 69, 70, 13, 68, 66], ⟨346, true, (201527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [1, 8, 28, 66, 53, 7], ⟨37, false, (580819/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 9, 29, 67, 83, 3], ⟨57, true, (171127/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [3, 10, 30, 68, 83, 40, 80], ⟨17, true, (138681/1000000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (138681/1000000)⟩, ⟨57, true, (171127/1000000)⟩, ⟨37, false, (580819/1000000)⟩, ⟨346, true, (201527/1000000)⟩, ⟨356, false, (134137/250000)⟩, ⟨56, true, (97917/500000)⟩, ⟨478, true, (24739/250000)⟩, ⟨468, true, (117657/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [4, 11, 31, 69, 26, 52, 79], ⟨78, false, (429989/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [5, 12, 32, 70, 5], ⟨367, false, (21093/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 13, 33, 71, 23, 15], ⟨157, true, (25361/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [7, 14, 34, 72, 42, 22], ⟨578, true, (94811/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [50, 65, 70, 73, 82, 36, 77], ⟨267, true, (12129/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [50, 2, 68, 70, 41, 30, 47], ⟨78, true, (211101/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [51, 3, 69, 71, 82, 29, 28], ⟨278, true, (99047/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [52, 4, 70, 72, 14, 26, 35], ⟨678, true, (17331/100000)⟩⟩]
def state33 : List Endpoint := [⟨678, true, (17331/100000)⟩, ⟨278, true, (99047/500000)⟩, ⟨78, true, (211101/1000000)⟩, ⟨267, true, (12129/125000)⟩, ⟨578, true, (94811/1000000)⟩, ⟨157, true, (25361/200000)⟩, ⟨367, false, (21093/62500)⟩, ⟨78, false, (429989/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [52, 41, 4, 5, 13, 89, 87], ⟨67, true, (111721/1000000)⟩⟩, ⟨.polynomial 46, [92, 91, 12], ⟨34, true, (387527/1000000)⟩⟩, ⟨.polynomial 59, [93, 1, 41], ⟨37, true, (195551/500000)⟩⟩, ⟨.polynomial 0, [94, 90, 19], ⟨38, true, (371419/1000000)⟩⟩, ⟨.polynomial 47, [42, 13, 77], ⟨45, true, (392109/1000000)⟩⟩, ⟨.polynomial 48, [14, 7, 9], ⟨58, true, (477039/1000000)⟩⟩, ⟨.polynomial 1, [46, 88, 27], ⟨125, true, (109521/250000)⟩⟩, ⟨.polynomial 49, [90, 8, 11], ⟨258, true, (77181/200000)⟩⟩]
def state34 : List Endpoint := [⟨258, true, (77181/200000)⟩, ⟨125, true, (109521/250000)⟩, ⟨58, true, (477039/1000000)⟩, ⟨45, true, (392109/1000000)⟩, ⟨38, true, (371419/1000000)⟩, ⟨37, true, (195551/500000)⟩, ⟨34, true, (387527/1000000)⟩, ⟨67, true, (111721/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 50, [90, 11, 28], ⟨127, true, (14637/40000)⟩⟩, ⟨.polynomial 51, [91, 90, 32], ⟨129, true, (71051/200000)⟩⟩, ⟨.polynomial 69, [87, 53, 15], ⟨135, true, (449371/1000000)⟩⟩, ⟨.polynomial 65, [88, 50, 30], ⟨356, true, (385441/1000000)⟩⟩, ⟨.polynomial 52, [85, 83, 17], ⟨145, true, (62561/200000)⟩⟩, ⟨.polynomial 53, [32, 17, 13], ⟨568, true, (374181/1000000)⟩⟩, ⟨.polynomial 54, [12, 63, 106, 9, 78], ⟨14, true, (182953/1000000)⟩⟩, ⟨.polynomial 3, [107, 9, 11, 64, 79], ⟨18, true, (104301/500000)⟩⟩]
def state35 : List Endpoint := [⟨18, true, (104301/500000)⟩, ⟨14, true, (182953/1000000)⟩, ⟨568, true, (374181/1000000)⟩, ⟨145, true, (62561/200000)⟩, ⟨356, true, (385441/1000000)⟩, ⟨135, true, (449371/1000000)⟩, ⟨129, true, (71051/200000)⟩, ⟨127, true, (14637/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨18, true, (104301/500000)⟩, ⟨14, true, (182953/1000000)⟩, ⟨568, true, (374181/1000000)⟩, ⟨145, true, (62561/200000)⟩, ⟨356, true, (385441/1000000)⟩, ⟨135, true, (449371/1000000)⟩, ⟨129, true, (71051/200000)⟩, ⟨127, true, (14637/40000)⟩, ⟨258, true, (77181/200000)⟩, ⟨125, true, (109521/250000)⟩, ⟨58, true, (477039/1000000)⟩, ⟨38, true, (371419/1000000)⟩, ⟨37, true, (195551/500000)⟩, ⟨67, true, (111721/1000000)⟩, ⟨678, true, (17331/100000)⟩, ⟨278, true, (99047/500000)⟩, ⟨78, true, (211101/1000000)⟩, ⟨367, false, (21093/62500)⟩, ⟨78, false, (429989/1000000)⟩, ⟨17, true, (138681/1000000)⟩, ⟨37, false, (580819/1000000)⟩, ⟨356, false, (134137/250000)⟩, ⟨478, true, (24739/250000)⟩, ⟨56, false, (74269/200000)⟩, ⟨567, true, (5303/50000)⟩, ⟨156, true, (220687/1000000)⟩, ⟨146, true, (41883/200000)⟩, ⟨135, false, (417413/500000)⟩, ⟨378, true, (79783/500000)⟩, ⟨235, true, (103659/250000)⟩, ⟨347, true, (148067/1000000)⟩, ⟨47, true, (63991/500000)⟩, ⟨256, true, (124397/1000000)⟩, ⟨345, true, (82587/500000)⟩, ⟨59, true, (1813/15625)⟩, ⟨368, false, (365539/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨345, false, (8621013733/15625000000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 22, 23, 24, 26, 28, 30, 33, 35, 37, 38, 40, 42, 48, 53, 54, 56, 58, 62, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 4, [77, 72, 76, 34, 46], ⟨15, true, (29759/250000)⟩⟩, ⟨.polynomial 5, [78, 72, 76, 11, 48], ⟨56, true, (197459/1000000)⟩⟩, ⟨.polynomial 6, [79, 65, 13, 35, 51], ⟨358, true, (160571/1000000)⟩⟩, ⟨.polynomial 8, [67, 59, 66, 6, 43], ⟨148, true, (128637/1000000)⟩⟩, ⟨.polynomial 10, [81, 58, 3, 64, 31], ⟨59, true, (117093/1000000)⟩⟩, ⟨.polynomial 56, [82, 29, 3, 66, 26], ⟨57, true, (171409/1000000)⟩⟩, ⟨.polynomial 12, [35, 60, 15, 66, 33], ⟨259, true, (96299/500000)⟩⟩, ⟨.polynomial 70, [12, 31, 68, 32, 28], ⟨157, true, (127079/1000000)⟩⟩]
def state36 : List Endpoint := [⟨157, true, (127079/1000000)⟩, ⟨259, true, (96299/500000)⟩, ⟨57, true, (171409/1000000)⟩, ⟨59, true, (117093/1000000)⟩, ⟨148, true, (128637/1000000)⟩, ⟨358, true, (160571/1000000)⟩, ⟨56, true, (197459/1000000)⟩, ⟨15, true, (29759/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 60, [83, 10, 79, 12, 31], ⟨368, true, (1189/6250)⟩⟩, ⟨.polynomial 66, [70, 23, 37, 33, 26], ⟨578, true, (97903/1000000)⟩⟩, ⟨.polynomial 14, [21, 66, 20, 73, 49], ⟨48, true, (75257/500000)⟩⟩, ⟨.polynomial 57, [43, 22, 13, 90, 19, 86, 59], ⟨268, true, (137631/1000000)⟩⟩, ⟨.polynomial 16, [76, 6, 67, 89, 42, 11, 57], ⟨137, true, (115481/500000)⟩⟩, ⟨.polynomial 58, [67, 91, 19, 11, 6, 86, 55], ⟨69, true, (14953/125000)⟩⟩, ⟨.polynomial 61, [70, 26, 11, 45, 77, 8, 32], ⟨345, true, (84727/500000)⟩⟩, ⟨.polynomial 71, [24, 86, 81, 25, 47, 15, 66], ⟨156, true, (221777/1000000)⟩⟩]
def state37 : List Endpoint := [⟨156, true, (221777/1000000)⟩, ⟨345, true, (84727/500000)⟩, ⟨69, true, (14953/125000)⟩, ⟨137, true, (115481/500000)⟩, ⟨268, true, (137631/1000000)⟩, ⟨48, true, (75257/500000)⟩, ⟨578, true, (97903/1000000)⟩, ⟨368, true, (1189/6250)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 19, [71, 24, 38, 25, 12, 83, 59], ⟨178, true, (66089/500000)⟩⟩, ⟨.polynomial 20, [94, 82, 77, 95, 12, 87, 63], ⟨256, true, (124519/1000000)⟩⟩, ⟨.polynomial 22, [47, 73, 79, 87, 85, 82, 55], ⟨237, true, (228729/1000000)⟩⟩, ⟨.polynomial 24, [23, 74, 43, 83, 80, 45, 56], ⟨367, true, (46889/250000)⟩⟩, ⟨.polynomial 25, [97, 75, 19, 50, 96, 77, 47], ⟨47, true, (25901/200000)⟩⟩, ⟨.polynomial 26, [98, 43, 18, 0, 32, 78, 65], ⟨347, true, (37537/250000)⟩⟩, ⟨.polynomial 29, [27, 93, 21, 13, 98, 24, 70], ⟨168, true, (198789/1000000)⟩⟩, ⟨.polynomial 32, [98, 36, 3], ⟨37, true, (392277/1000000)⟩⟩]
def state38 : List Endpoint := [⟨37, true, (392277/1000000)⟩, ⟨168, true, (198789/1000000)⟩, ⟨347, true, (37537/250000)⟩, ⟨47, true, (25901/200000)⟩, ⟨367, true, (46889/250000)⟩, ⟨237, true, (228729/1000000)⟩, ⟨256, true, (124519/1000000)⟩, ⟨178, true, (66089/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 33, [99, 95, 15], ⟨38, true, (4703/12500)⟩⟩, ⟨.polynomial 34, [19, 41, 15], ⟨58, true, (480413/1000000)⟩⟩, ⟨.polynomial 35, [7, 93, 87], ⟨235, true, (414729/1000000)⟩⟩, ⟨.polynomial 36, [9, 93, 11], ⟨125, true, (6864/15625)⟩⟩, ⟨.polynomial 37, [95, 43, 18], ⟨258, true, (388997/1000000)⟩⟩, ⟨.polynomial 39, [95, 17, 6], ⟨128, true, (21471/50000)⟩⟩, ⟨.polynomial 67, [91, 17, 22], ⟨135, true, (451041/1000000)⟩⟩, ⟨.polynomial 62, [92, 11, 55], ⟨356, true, (48327/125000)⟩⟩]
def state39 : List Endpoint := [⟨356, true, (48327/125000)⟩, ⟨135, true, (451041/1000000)⟩, ⟨128, true, (21471/50000)⟩, ⟨258, true, (388997/1000000)⟩, ⟨125, true, (6864/15625)⟩, ⟨235, true, (414729/1000000)⟩, ⟨58, true, (480413/1000000)⟩, ⟨38, true, (4703/12500)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 41, [24, 22, 15], ⟨158, true, (8929/25000)⟩⟩, ⟨.polynomial 68, [57, 23, 47], ⟨568, true, (377273/1000000)⟩⟩, ⟨.polynomial 63, [9, 54], ⟨378, true, (1301/8000)⟩⟩, ⟨.polynomial 44, [8, 78], ⟨234, true, (134999/1000000)⟩⟩, ⟨.polynomial 64, [21], ⟨135, false, (415273/500000)⟩⟩, ⟨.polynomial 64, [6], ⟨345, false, (548959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [90, 20, 36, 116, 110, 44, 92], ⟨169, true, (34211/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [90, 27, 110, 117, 40, 108, 35], ⟨146, true, (210083/1000000)⟩⟩]
def state40 : List Endpoint := [⟨146, true, (210083/1000000)⟩, ⟨169, true, (34211/200000)⟩, ⟨345, false, (548959/1000000)⟩, ⟨135, false, (415273/500000)⟩, ⟨234, true, (134999/1000000)⟩, ⟨378, true, (1301/8000)⟩, ⟨568, true, (377273/1000000)⟩, ⟨158, true, (8929/25000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨146, true, (210083/1000000)⟩, ⟨169, true, (34211/200000)⟩, ⟨345, false, (548959/1000000)⟩, ⟨135, false, (415273/500000)⟩, ⟨234, true, (134999/1000000)⟩, ⟨378, true, (1301/8000)⟩, ⟨568, true, (377273/1000000)⟩, ⟨158, true, (8929/25000)⟩, ⟨356, true, (48327/125000)⟩, ⟨135, true, (451041/1000000)⟩, ⟨128, true, (21471/50000)⟩, ⟨258, true, (388997/1000000)⟩, ⟨125, true, (6864/15625)⟩, ⟨235, true, (414729/1000000)⟩, ⟨58, true, (480413/1000000)⟩, ⟨38, true, (4703/12500)⟩, ⟨37, true, (392277/1000000)⟩, ⟨168, true, (198789/1000000)⟩, ⟨347, true, (37537/250000)⟩, ⟨47, true, (25901/200000)⟩, ⟨367, true, (46889/250000)⟩, ⟨256, true, (124519/1000000)⟩, ⟨178, true, (66089/500000)⟩, ⟨345, true, (84727/500000)⟩, ⟨69, true, (14953/125000)⟩, ⟨137, true, (115481/500000)⟩, ⟨268, true, (137631/1000000)⟩, ⟨48, true, (75257/500000)⟩, ⟨578, true, (97903/1000000)⟩, ⟨368, true, (1189/6250)⟩, ⟨57, true, (171409/1000000)⟩, ⟨59, true, (117093/1000000)⟩, ⟨358, true, (160571/1000000)⟩, ⟨56, true, (197459/1000000)⟩, ⟨15, true, (29759/250000)⟩, ⟨18, true, (104301/500000)⟩, ⟨127, true, (14637/40000)⟩, ⟨17, true, (138681/1000000)⟩, ⟨368, false, (365539/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40, 47, 59, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [53, 26, 73, 80, 34, 12, 7], ⟨156, true, (222739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [54, 27, 74, 81, 38, 37, 23], ⟨167, true, (5543/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [54, 69, 26, 82, 32, 71, 57], ⟨567, true, (106269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [53, 11, 36, 80, 53], ⟨36, false, (265233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [54, 12, 37, 81, 54], ⟨56, false, (92423/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 13, 38, 82, 32, 70, 63], ⟨468, true, (119181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [56, 69, 36, 22, 33, 71, 64], ⟨478, true, (99297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [56, 36, 80, 84, 86, 21], ⟨56, true, (49507/250000)⟩⟩]
def state41 : List Endpoint := [⟨56, true, (49507/250000)⟩, ⟨478, true, (99297/1000000)⟩, ⟨468, true, (119181/1000000)⟩, ⟨56, false, (92423/250000)⟩, ⟨36, false, (265233/1000000)⟩, ⟨567, true, (106269/1000000)⟩, ⟨167, true, (5543/31250)⟩, ⟨156, true, (222739/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [57, 37, 81, 85, 58, 40], ⟨356, false, (267907/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [52, 10, 76, 77, 13, 75, 73], ⟨346, true, (201547/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [1, 7, 30, 73, 60, 6], ⟨37, false, (579487/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 8, 31, 74, 90, 3], ⟨57, true, (172013/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [3, 9, 32, 75, 90, 46, 87], ⟨17, true, (139003/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [4, 10, 33, 76, 28, 59, 86], ⟨78, false, (214003/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [5, 11, 34, 77, 5], ⟨367, false, (67309/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 12, 35, 78, 24, 14], ⟨157, true, (32029/250000)⟩⟩]
def state42 : List Endpoint := [⟨157, true, (32029/250000)⟩, ⟨367, false, (67309/200000)⟩, ⟨78, false, (214003/500000)⟩, ⟨17, true, (139003/1000000)⟩, ⟨57, true, (172013/1000000)⟩, ⟨37, false, (579487/1000000)⟩, ⟨346, true, (201547/1000000)⟩, ⟨356, false, (267907/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [57, 71, 76, 79, 88, 37, 83], ⟨267, true, (97047/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [57, 1, 74, 76, 44, 31, 52], ⟨78, true, (108081/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [58, 2, 75, 77, 88, 29, 28], ⟨278, true, (200007/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [59, 3, 76, 78, 13, 25, 36], ⟨678, true, (551/3125)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [59, 42, 48, 4, 12, 95, 93], ⟨67, true, (112311/1000000)⟩⟩, ⟨.polynomial 46, [98, 97, 11], ⟨34, true, (387547/1000000)⟩⟩, ⟨.polynomial 59, [99, 1, 42], ⟨37, true, (392867/1000000)⟩⟩, ⟨.polynomial 47, [42, 11, 82], ⟨45, true, (197259/500000)⟩⟩]
def state43 : List Endpoint := [⟨45, true, (197259/500000)⟩, ⟨37, true, (392867/1000000)⟩, ⟨34, true, (387547/1000000)⟩, ⟨67, true, (112311/1000000)⟩, ⟨678, true, (551/3125)⟩, ⟨278, true, (200007/1000000)⟩, ⟨78, true, (108081/500000)⟩, ⟨267, true, (97047/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 48, [12, 6, 52], ⟨58, true, (243039/500000)⟩⟩, ⟨.polynomial 1, [46, 93, 24], ⟨125, true, (220129/500000)⟩⟩, ⟨.polynomial 49, [95, 7, 54], ⟨258, true, (39091/100000)⟩⟩, ⟨.polynomial 50, [95, 10, 25], ⟨127, true, (367423/1000000)⟩⟩, ⟨.polynomial 51, [96, 95, 29], ⟨129, true, (71411/200000)⟩⟩, ⟨.polynomial 69, [92, 54, 13], ⟨135, true, (226039/500000)⟩⟩, ⟨.polynomial 65, [93, 50, 27], ⟨356, true, (15473/40000)⟩⟩, ⟨.polynomial 52, [90, 88, 15], ⟨145, true, (78529/250000)⟩⟩]
def state44 : List Endpoint := [⟨145, true, (78529/250000)⟩, ⟨356, true, (15473/40000)⟩, ⟨135, true, (226039/500000)⟩, ⟨129, true, (71411/200000)⟩, ⟨127, true, (367423/1000000)⟩, ⟨258, true, (39091/100000)⟩, ⟨125, true, (220129/500000)⟩, ⟨58, true, (243039/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨145, true, (78529/250000)⟩, ⟨356, true, (15473/40000)⟩, ⟨135, true, (226039/500000)⟩, ⟨129, true, (71411/200000)⟩, ⟨127, true, (367423/1000000)⟩, ⟨258, true, (39091/100000)⟩, ⟨125, true, (220129/500000)⟩, ⟨58, true, (243039/500000)⟩, ⟨45, true, (197259/500000)⟩, ⟨37, true, (392867/1000000)⟩, ⟨34, true, (387547/1000000)⟩, ⟨67, true, (112311/1000000)⟩, ⟨678, true, (551/3125)⟩, ⟨278, true, (200007/1000000)⟩, ⟨78, true, (108081/500000)⟩, ⟨367, false, (67309/200000)⟩, ⟨78, false, (214003/500000)⟩, ⟨17, true, (139003/1000000)⟩, ⟨37, false, (579487/1000000)⟩, ⟨356, false, (267907/500000)⟩, ⟨478, true, (99297/1000000)⟩, ⟨56, false, (92423/250000)⟩, ⟨567, true, (106269/1000000)⟩, ⟨156, true, (222739/1000000)⟩, ⟨146, true, (210083/1000000)⟩, ⟨345, false, (548959/1000000)⟩, ⟨135, false, (415273/500000)⟩, ⟨378, true, (1301/8000)⟩, ⟨235, true, (414729/1000000)⟩, ⟨38, true, (4703/12500)⟩, ⟨347, true, (37537/250000)⟩, ⟨47, true, (25901/200000)⟩, ⟨256, true, (124519/1000000)⟩, ⟨345, true, (84727/500000)⟩, ⟨578, true, (97903/1000000)⟩, ⟨59, true, (117093/1000000)⟩, ⟨15, true, (29759/250000)⟩, ⟨368, false, (365539/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 23, 25, 27, 29, 31, 32, 34, 35, 37, 45, 47, 50, 51, 53, 55, 60, 63, 66, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 53, [22, 34, 12], ⟨568, true, (95123/250000)⟩⟩, ⟨.polynomial 54, [11, 37, 78, 9, 50], ⟨14, true, (183917/1000000)⟩⟩, ⟨.polynomial 3, [79, 9, 31, 38, 51], ⟨18, true, (21241/100000)⟩⟩, ⟨.polynomial 4, [81, 76, 80, 38, 50], ⟨15, true, (597/5000)⟩⟩, ⟨.polynomial 5, [82, 76, 80, 11, 52], ⟨56, true, (198983/1000000)⟩⟩, ⟨.polynomial 6, [83, 69, 34, 38, 55], ⟨358, true, (163641/1000000)⟩⟩, ⟨.polynomial 8, [71, 63, 70, 6, 31], ⟨148, true, (129511/1000000)⟩⟩, ⟨.polynomial 10, [85, 62, 3, 68, 33], ⟨59, true, (117819/1000000)⟩⟩]
def state45 : List Endpoint := [⟨59, true, (117819/1000000)⟩, ⟨148, true, (129511/1000000)⟩, ⟨358, true, (163641/1000000)⟩, ⟨56, true, (198983/1000000)⟩, ⟨15, true, (597/5000)⟩, ⟨18, true, (21241/100000)⟩, ⟨14, true, (183917/1000000)⟩, ⟨568, true, (95123/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 56, [86, 30, 3, 70, 27], ⟨57, true, (172179/1000000)⟩⟩, ⟨.polynomial 12, [37, 64, 15, 70, 35], ⟨259, true, (48583/250000)⟩⟩, ⟨.polynomial 70, [12, 32, 72, 33, 29], ⟨157, true, (128321/1000000)⟩⟩, ⟨.polynomial 60, [87, 10, 83, 12, 32], ⟨368, true, (96513/500000)⟩⟩, ⟨.polynomial 60, [33, 49, 84, 13, 11], ⟨36, false, (32577/125000)⟩⟩, ⟨.polynomial 66, [75, 25, 40, 35, 28], ⟨578, true, (4003/40000)⟩⟩, ⟨.polynomial 14, [43, 71, 21, 78, 55], ⟨48, true, (152973/1000000)⟩⟩, ⟨.polynomial 57, [47, 44, 14, 95, 20, 91, 64], ⟨268, true, (13963/100000)⟩⟩]
def state46 : List Endpoint := [⟨268, true, (13963/100000)⟩, ⟨48, true, (152973/1000000)⟩, ⟨578, true, (4003/40000)⟩, ⟨36, false, (32577/125000)⟩, ⟨368, true, (96513/500000)⟩, ⟨157, true, (128321/1000000)⟩, ⟨259, true, (48583/250000)⟩, ⟨57, true, (172179/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 16, [81, 7, 72, 94, 46, 12, 62], ⟨137, true, (231903/1000000)⟩⟩, ⟨.polynomial 58, [72, 96, 20, 12, 7, 91, 60], ⟨69, true, (15117/125000)⟩⟩, ⟨.polynomial 61, [75, 27, 12, 49, 82, 9, 34], ⟨345, true, (172291/1000000)⟩⟩, ⟨.polynomial 71, [25, 91, 86, 26, 51, 16, 71], ⟨156, true, (224857/1000000)⟩⟩, ⟨.polynomial 19, [76, 25, 40, 26, 13, 88, 64], ⟨178, true, (267/2000)⟩⟩, ⟨.polynomial 20, [99, 87, 82, 100, 13, 92, 68], ⟨256, true, (62301/500000)⟩⟩, ⟨.polynomial 22, [50, 78, 84, 92, 90, 87, 61], ⟨237, true, (45749/200000)⟩⟩, ⟨.polynomial 24, [24, 79, 45, 88, 85, 47, 62], ⟨367, true, (94037/500000)⟩⟩]
def state47 : List Endpoint := [⟨367, true, (94037/500000)⟩, ⟨237, true, (45749/200000)⟩, ⟨256, true, (62301/500000)⟩, ⟨178, true, (267/2000)⟩, ⟨156, true, (224857/1000000)⟩, ⟨345, true, (172291/1000000)⟩, ⟨69, true, (15117/125000)⟩, ⟨137, true, (231903/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 25, [102, 80, 20, 54, 101, 82, 50], ⟨47, true, (16317/125000)⟩⟩, ⟨.polynomial 26, [103, 45, 19, 0, 54, 83, 70], ⟨347, true, (151663/1000000)⟩⟩, ⟨.polynomial 29, [28, 98, 22, 14, 103, 25, 75], ⟨168, true, (6301/31250)⟩⟩, ⟨.polynomial 72, [106, 99, 11], ⟨28, true, (32563/100000)⟩⟩, ⟨.polynomial 32, [104, 39, 4], ⟨37, true, (78677/200000)⟩⟩, ⟨.polynomial 33, [105, 101, 17], ⟨38, true, (189513/500000)⟩⟩, ⟨.polynomial 34, [21, 44, 16], ⟨58, true, (15263/31250)⟩⟩, ⟨.polynomial 35, [8, 99, 93], ⟨235, true, (82949/200000)⟩⟩]
def state48 : List Endpoint := [⟨235, true, (82949/200000)⟩, ⟨58, true, (15263/31250)⟩, ⟨38, true, (189513/500000)⟩, ⟨37, true, (78677/200000)⟩, ⟨28, true, (32563/100000)⟩, ⟨168, true, (6301/31250)⟩, ⟨347, true, (151663/1000000)⟩, ⟨47, true, (16317/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨235, true, (82949/200000)⟩, ⟨58, true, (15263/31250)⟩, ⟨38, true, (189513/500000)⟩, ⟨37, true, (78677/200000)⟩, ⟨28, true, (32563/100000)⟩, ⟨168, true, (6301/31250)⟩, ⟨347, true, (151663/1000000)⟩, ⟨47, true, (16317/125000)⟩, ⟨367, true, (94037/500000)⟩, ⟨256, true, (62301/500000)⟩, ⟨178, true, (267/2000)⟩, ⟨156, true, (224857/1000000)⟩, ⟨345, true, (172291/1000000)⟩, ⟨69, true, (15117/125000)⟩, ⟨137, true, (231903/1000000)⟩, ⟨268, true, (13963/100000)⟩, ⟨48, true, (152973/1000000)⟩, ⟨578, true, (4003/40000)⟩, ⟨36, false, (32577/125000)⟩, ⟨368, true, (96513/500000)⟩, ⟨157, true, (128321/1000000)⟩, ⟨57, true, (172179/1000000)⟩, ⟨59, true, (117819/1000000)⟩, ⟨148, true, (129511/1000000)⟩, ⟨358, true, (163641/1000000)⟩, ⟨56, true, (198983/1000000)⟩, ⟨15, true, (597/5000)⟩, ⟨18, true, (21241/100000)⟩, ⟨14, true, (183917/1000000)⟩, ⟨129, true, (71411/200000)⟩, ⟨127, true, (367423/1000000)⟩, ⟨678, true, (551/3125)⟩, ⟨278, true, (200007/1000000)⟩, ⟨17, true, (139003/1000000)⟩, ⟨37, false, (579487/1000000)⟩, ⟨567, true, (106269/1000000)⟩, ⟨368, false, (365539/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 35, 36, 44, 45, 49, 50, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 36, [9, 66, 11], ⟨125, true, (442459/1000000)⟩⟩, ⟨.polynomial 37, [68, 33, 18], ⟨258, true, (196541/500000)⟩⟩, ⟨.polynomial 39, [68, 17, 7], ⟨128, true, (217131/500000)⟩⟩, ⟨.polynomial 67, [64, 17, 23], ⟨135, true, (56653/125000)⟩⟩, ⟨.polynomial 62, [65, 12, 39], ⟨356, true, (387343/1000000)⟩⟩, ⟨.polynomial 68, [40, 22, 36], ⟨568, true, (47833/125000)⟩⟩, ⟨.polynomial 63, [8, 40], ⟨378, true, (164323/1000000)⟩⟩, ⟨.polynomial 44, [7, 50], ⟨234, true, (33751/250000)⟩⟩]
def state49 : List Endpoint := [⟨234, true, (33751/250000)⟩, ⟨378, true, (164323/1000000)⟩, ⟨568, true, (47833/125000)⟩, ⟨356, true, (387343/1000000)⟩, ⟨135, true, (56653/125000)⟩, ⟨128, true, (217131/500000)⟩, ⟨258, true, (196541/500000)⟩, ⟨125, true, (442459/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 64, [20], ⟨135, false, (827709/1000000)⟩⟩, ⟨.polynomial 64, [5], ⟨345, false, (68347/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [62, 19, 35, 88, 82, 39, 64], ⟨169, true, (86099/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [62, 26, 82, 89, 39, 80, 34], ⟨146, true, (211037/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [63, 27, 83, 90, 45, 42, 22], ⟨167, true, (89239/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [63, 78, 26, 91, 34, 80, 66], ⟨567, true, (106399/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [62, 9, 39, 89, 62], ⟨56, false, (73793/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [63, 10, 40, 90, 31, 78, 71], ⟨468, true, (120351/1000000)⟩⟩]
def state50 : List Endpoint := [⟨468, true, (120351/1000000)⟩, ⟨56, false, (73793/200000)⟩, ⟨567, true, (106399/1000000)⟩, ⟨167, true, (89239/500000)⟩, ⟨146, true, (211037/1000000)⟩, ⟨169, true, (86099/500000)⟩, ⟨345, false, (68347/125000)⟩, ⟨135, false, (827709/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [64, 77, 37, 19, 32, 79, 72], ⟨478, true, (99567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [64, 36, 88, 92, 94, 18], ⟨56, true, (99689/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [65, 37, 89, 93, 66, 42], ⟨356, false, (8364/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [60, 8, 84, 85, 11, 83, 81], ⟨346, true, (4031/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [1, 6, 28, 81, 68, 38], ⟨37, false, (289109/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 7, 29, 82, 98, 3], ⟨57, true, (172583/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [3, 8, 30, 83, 98, 48, 95], ⟨17, true, (69623/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [4, 9, 31, 84, 25, 67, 94], ⟨78, false, (17071/40000)⟩⟩]
def state51 : List Endpoint := [⟨78, false, (17071/40000)⟩, ⟨17, true, (69623/500000)⟩, ⟨57, true, (172583/1000000)⟩, ⟨37, false, (289109/500000)⟩, ⟨346, true, (4031/20000)⟩, ⟨356, false, (8364/15625)⟩, ⟨56, true, (99689/500000)⟩, ⟨478, true, (99567/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [5, 10, 32, 85, 5], ⟨367, false, (335897/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 11, 33, 86, 21, 36], ⟨157, true, (129151/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [65, 79, 84, 87, 96, 35, 91], ⟨267, true, (48529/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [65, 1, 82, 84, 43, 28, 54], ⟨78, true, (54947/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [66, 2, 83, 85, 96, 26, 25], ⟨278, true, (201517/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [67, 3, 84, 86, 13, 23, 34], ⟨678, true, (22311/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [67, 40, 47, 4, 12, 103, 101], ⟨67, true, (56377/500000)⟩⟩, ⟨.polynomial 73, [109, 0, 4], ⟨27, true, (75703/250000)⟩⟩]
def state52 : List Endpoint := [⟨27, true, (75703/250000)⟩, ⟨67, true, (56377/500000)⟩, ⟨678, true, (22311/125000)⟩, ⟨278, true, (201517/1000000)⟩, ⟨78, true, (54947/250000)⟩, ⟨267, true, (48529/500000)⟩, ⟨157, true, (129151/1000000)⟩, ⟨367, false, (335897/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 46, [107, 106, 12], ⟨34, true, (7751/20000)⟩⟩, ⟨.polynomial 59, [108, 2, 41], ⟨37, true, (98457/250000)⟩⟩, ⟨.polynomial 47, [41, 12, 91], ⟨45, true, (396119/1000000)⟩⟩, ⟨.polynomial 48, [13, 7, 52], ⟨58, true, (246223/500000)⟩⟩, ⟨.polynomial 49, [103, 7, 53], ⟨258, true, (12331/31250)⟩⟩, ⟨.polynomial 50, [103, 10, 24], ⟨127, true, (46067/125000)⟩⟩, ⟨.polynomial 51, [104, 103, 27], ⟨129, true, (179099/500000)⟩⟩, ⟨.polynomial 69, [100, 53, 13], ⟨135, true, (227027/500000)⟩⟩]
def state53 : List Endpoint := [⟨135, true, (227027/500000)⟩, ⟨129, true, (179099/500000)⟩, ⟨127, true, (46067/125000)⟩, ⟨258, true, (12331/31250)⟩, ⟨58, true, (246223/500000)⟩, ⟨45, true, (396119/1000000)⟩, ⟨37, true, (98457/250000)⟩, ⟨34, true, (7751/20000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨135, true, (227027/500000)⟩, ⟨129, true, (179099/500000)⟩, ⟨127, true, (46067/125000)⟩, ⟨258, true, (12331/31250)⟩, ⟨58, true, (246223/500000)⟩, ⟨45, true, (396119/1000000)⟩, ⟨37, true, (98457/250000)⟩, ⟨34, true, (7751/20000)⟩, ⟨27, true, (75703/250000)⟩, ⟨67, true, (56377/500000)⟩, ⟨678, true, (22311/125000)⟩, ⟨78, true, (54947/250000)⟩, ⟨157, true, (129151/1000000)⟩, ⟨367, false, (335897/1000000)⟩, ⟨78, false, (17071/40000)⟩, ⟨17, true, (69623/500000)⟩, ⟨37, false, (289109/500000)⟩, ⟨356, false, (8364/15625)⟩, ⟨478, true, (99567/1000000)⟩, ⟨56, false, (73793/200000)⟩, ⟨567, true, (106399/1000000)⟩, ⟨146, true, (211037/1000000)⟩, ⟨345, false, (68347/125000)⟩, ⟨135, false, (827709/1000000)⟩, ⟨378, true, (164323/1000000)⟩, ⟨125, true, (442459/1000000)⟩, ⟨235, true, (82949/200000)⟩, ⟨38, true, (189513/500000)⟩, ⟨28, true, (32563/100000)⟩, ⟨347, true, (151663/1000000)⟩, ⟨47, true, (16317/125000)⟩, ⟨367, true, (94037/500000)⟩, ⟨256, true, (62301/500000)⟩, ⟨156, true, (224857/1000000)⟩, ⟨345, true, (172291/1000000)⟩, ⟨578, true, (4003/40000)⟩, ⟨59, true, (117819/1000000)⟩, ⟨15, true, (597/5000)⟩, ⟨368, false, (365539/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 19, 21, 23, 25, 26, 28, 30, 31, 33, 39, 40, 42, 44, 46, 47, 48, 49, 51, 52, 57, 62, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 65, [63, 31, 20], ⟨356, true, (387473/1000000)⟩⟩, ⟨.polynomial 52, [60, 58, 13], ⟨145, true, (315151/1000000)⟩⟩, ⟨.polynomial 53, [22, 37, 12], ⟨568, true, (192481/500000)⟩⟩, ⟨.polynomial 54, [10, 40, 81, 8, 53], ⟨14, true, (184609/1000000)⟩⟩, ⟨.polynomial 3, [82, 8, 31, 41, 54], ⟨18, true, (43011/200000)⟩⟩, ⟨.polynomial 4, [84, 79, 83, 41, 53], ⟨15, true, (3739/31250)⟩⟩, ⟨.polynomial 5, [85, 79, 83, 10, 55], ⟨56, true, (200057/1000000)⟩⟩, ⟨.polynomial 6, [86, 72, 34, 41, 58], ⟨358, true, (82807/500000)⟩⟩]
def state54 : List Endpoint := [⟨358, true, (82807/500000)⟩, ⟨56, true, (200057/1000000)⟩, ⟨15, true, (3739/31250)⟩, ⟨18, true, (43011/200000)⟩, ⟨14, true, (184609/1000000)⟩, ⟨568, true, (192481/500000)⟩, ⟨145, true, (315151/1000000)⟩, ⟨356, true, (387473/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 8, [74, 66, 73, 6, 30], ⟨148, true, (26041/200000)⟩⟩, ⟨.polynomial 10, [88, 65, 3, 71, 32], ⟨59, true, (118307/1000000)⟩⟩, ⟨.polynomial 56, [89, 30, 3, 73, 27], ⟨57, true, (172701/1000000)⟩⟩, ⟨.polynomial 12, [37, 67, 36, 73, 34], ⟨259, true, (195741/1000000)⟩⟩, ⟨.polynomial 70, [12, 32, 75, 45, 29], ⟨157, true, (32329/250000)⟩⟩, ⟨.polynomial 60, [90, 10, 86, 12, 32], ⟨368, true, (194697/1000000)⟩⟩, ⟨.polynomial 60, [33, 52, 87, 13, 11], ⟨36, false, (256743/1000000)⟩⟩, ⟨.polynomial 66, [78, 25, 39, 35, 28], ⟨578, true, (101469/1000000)⟩⟩]
def state55 : List Endpoint := [⟨578, true, (101469/1000000)⟩, ⟨36, false, (256743/1000000)⟩, ⟨368, true, (194697/1000000)⟩, ⟨157, true, (32329/250000)⟩, ⟨259, true, (195741/1000000)⟩, ⟨57, true, (172701/1000000)⟩, ⟨59, true, (118307/1000000)⟩, ⟨148, true, (26041/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 14, [43, 74, 20, 81, 58], ⟨48, true, (154597/1000000)⟩⟩, ⟨.polynomial 57, [49, 44, 14, 98, 20, 94, 67], ⟨268, true, (17621/125000)⟩⟩, ⟨.polynomial 16, [84, 7, 75, 97, 47, 12, 65], ⟨137, true, (2907/12500)⟩⟩, ⟨.polynomial 58, [75, 99, 20, 12, 7, 94, 63], ⟨69, true, (24371/200000)⟩⟩, ⟨.polynomial 61, [78, 26, 12, 50, 85, 9, 34], ⟨345, true, (174109/1000000)⟩⟩, ⟨.polynomial 71, [46, 94, 89, 25, 53, 16, 74], ⟨156, true, (113571/500000)⟩⟩, ⟨.polynomial 74, [78, 50, 23, 26, 10, 17, 66], ⟨89, true, (307719/1000000)⟩⟩, ⟨.polynomial 19, [80, 26, 41, 48, 14, 92, 68], ⟨178, true, (6729/50000)⟩⟩]
def state56 : List Endpoint := [⟨178, true, (6729/50000)⟩, ⟨89, true, (307719/1000000)⟩, ⟨156, true, (113571/500000)⟩, ⟨345, true, (174109/1000000)⟩, ⟨69, true, (24371/200000)⟩, ⟨137, true, (2907/12500)⟩, ⟨268, true, (17621/125000)⟩, ⟨48, true, (154597/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 20, [103, 91, 86, 104, 14, 96, 72], ⟨256, true, (124657/1000000)⟩⟩, ⟨.polynomial 75, [33, 17, 36, 51, 53, 88, 75], ⟨278, true, (101017/500000)⟩⟩, ⟨.polynomial 76, [82, 98, 27, 25, 14, 87, 70], ⟨369, true, (40979/200000)⟩⟩, ⟨.polynomial 22, [53, 84, 90, 98, 96, 93, 67], ⟨237, true, (228747/1000000)⟩⟩, ⟨.polynomial 24, [27, 85, 48, 94, 91, 49, 68], ⟨367, true, (47113/250000)⟩⟩, ⟨.polynomial 25, [108, 86, 23, 58, 107, 88, 52], ⟨47, true, (8203/62500)⟩⟩, ⟨.polynomial 26, [109, 48, 22, 0, 57, 89, 76], ⟨347, true, (76329/500000)⟩⟩, ⟨.polynomial 29, [31, 104, 25, 17, 109, 28, 81], ⟨168, true, (25451/125000)⟩⟩]
def state57 : List Endpoint := [⟨168, true, (25451/125000)⟩, ⟨347, true, (76329/500000)⟩, ⟨47, true, (8203/62500)⟩, ⟨367, true, (47113/250000)⟩, ⟨237, true, (228747/1000000)⟩, ⟨369, true, (40979/200000)⟩, ⟨278, true, (101017/500000)⟩, ⟨256, true, (124657/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨168, true, (25451/125000)⟩, ⟨347, true, (76329/500000)⟩, ⟨47, true, (8203/62500)⟩, ⟨367, true, (47113/250000)⟩, ⟨237, true, (228747/1000000)⟩, ⟨369, true, (40979/200000)⟩, ⟨278, true, (101017/500000)⟩, ⟨256, true, (124657/1000000)⟩, ⟨178, true, (6729/50000)⟩, ⟨89, true, (307719/1000000)⟩, ⟨156, true, (113571/500000)⟩, ⟨345, true, (174109/1000000)⟩, ⟨69, true, (24371/200000)⟩, ⟨137, true, (2907/12500)⟩, ⟨268, true, (17621/125000)⟩, ⟨48, true, (154597/1000000)⟩, ⟨578, true, (101469/1000000)⟩, ⟨36, false, (256743/1000000)⟩, ⟨368, true, (194697/1000000)⟩, ⟨157, true, (32329/250000)⟩, ⟨57, true, (172701/1000000)⟩, ⟨59, true, (118307/1000000)⟩, ⟨148, true, (26041/200000)⟩, ⟨358, true, (82807/500000)⟩, ⟨56, true, (200057/1000000)⟩, ⟨15, true, (3739/31250)⟩, ⟨18, true, (43011/200000)⟩, ⟨14, true, (184609/1000000)⟩, ⟨129, true, (179099/500000)⟩, ⟨127, true, (46067/125000)⟩, ⟨67, true, (56377/500000)⟩, ⟨678, true, (22311/125000)⟩, ⟨78, true, (54947/250000)⟩, ⟨17, true, (69623/500000)⟩, ⟨37, false, (289109/500000)⟩, ⟨567, true, (106399/1000000)⟩, ⟨368, false, (365539/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨129, false, (313422289171/550000000000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (7817165789/34375000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 33, 34, 41, 42, 43, 47, 48, 52, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 72, [78, 71, 14], ⟨28, true, (40871/125000)⟩⟩, ⟨.polynomial 32, [76, 31, 4], ⟨37, true, (197103/500000)⟩⟩, ⟨.polynomial 33, [77, 73, 20], ⟨38, true, (380697/1000000)⟩⟩, ⟨.polynomial 77, [78, 15, 8], ⟨39, true, (1679/4000)⟩⟩, ⟨.polynomial 34, [24, 36, 20], ⟨58, true, (246979/500000)⟩⟩, ⟨.polynomial 35, [9, 72, 66], ⟨235, true, (414747/1000000)⟩⟩, ⟨.polynomial 36, [13, 72, 16], ⟨125, true, (444799/1000000)⟩⟩, ⟨.polynomial 37, [74, 13, 23], ⟨258, true, (396503/1000000)⟩⟩]
def state58 : List Endpoint := [⟨258, true, (396503/1000000)⟩, ⟨125, true, (444799/1000000)⟩, ⟨235, true, (414747/1000000)⟩, ⟨58, true, (246979/500000)⟩, ⟨39, true, (1679/4000)⟩, ⟨38, true, (380697/1000000)⟩, ⟨37, true, (197103/500000)⟩, ⟨28, true, (40871/125000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 39, [74, 22, 8], ⟨128, true, (54697/125000)⟩⟩, ⟨.polynomial 67, [70, 22, 28], ⟨135, true, (113719/250000)⟩⟩, ⟨.polynomial 62, [71, 13, 45], ⟨356, true, (387851/1000000)⟩⟩, ⟨.polynomial 68, [46, 27, 42], ⟨568, true, (96589/250000)⟩⟩, ⟨.polynomial 63, [9, 46], ⟨378, true, (2069/12500)⟩⟩, ⟨.polynomial 44, [7, 56], ⟨234, true, (27001/200000)⟩⟩, ⟨.polynomial 64, [25], ⟨135, false, (825891/1000000)⟩⟩, ⟨.polynomial 64, [5], ⟨345, false, (136281/250000)⟩⟩]
def state59 : List Endpoint := [⟨345, false, (136281/250000)⟩, ⟨135, false, (825891/1000000)⟩, ⟨234, true, (27001/200000)⟩, ⟨378, true, (2069/12500)⟩, ⟨568, true, (96589/250000)⟩, ⟨356, true, (387851/1000000)⟩, ⟨135, true, (113719/250000)⟩, ⟨128, true, (54697/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [68, 23, 40, 94, 88, 44, 70], ⟨169, true, (17297/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [68, 31, 88, 95, 44, 86, 39], ⟨146, true, (211747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [69, 32, 89, 96, 51, 47, 26], ⟨167, true, (179343/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [69, 84, 31, 97, 39, 86, 72], ⟨567, true, (106487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [68, 9, 44, 95, 68], ⟨56, false, (368457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 10, 45, 96, 36, 84, 77], ⟨468, true, (121129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [70, 83, 42, 20, 37, 85, 78], ⟨478, true, (3117/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [70, 41, 94, 98, 100, 18], ⟨56, true, (25039/125000)⟩⟩]
def state60 : List Endpoint := [⟨56, true, (25039/125000)⟩, ⟨478, true, (3117/31250)⟩, ⟨468, true, (121129/1000000)⟩, ⟨56, false, (368457/1000000)⟩, ⟨567, true, (106487/1000000)⟩, ⟨167, true, (179343/1000000)⟩, ⟨146, true, (211747/1000000)⟩, ⟨169, true, (17297/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [71, 42, 95, 99, 20, 33], ⟨69, true, (24533/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [72, 43, 96, 100, 73, 48], ⟨356, false, (133741/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [67, 9, 91, 92, 12, 90, 88], ⟨346, true, (201551/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [1, 7, 30, 88, 75, 44], ⟨37, false, (144309/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 8, 31, 89, 105, 4], ⟨57, true, (86483/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [3, 9, 32, 90, 105, 54, 102], ⟨17, true, (139411/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [4, 10, 33, 91, 27, 74, 101], ⟨78, false, (425997/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [5, 11, 34, 92, 5], ⟨367, false, (335477/1000000)⟩⟩]
def state61 : List Endpoint := [⟨367, false, (335477/1000000)⟩, ⟨78, false, (425997/1000000)⟩, ⟨17, true, (139411/1000000)⟩, ⟨57, true, (86483/500000)⟩, ⟨37, false, (144309/250000)⟩, ⟨346, true, (201551/1000000)⟩, ⟨356, false, (133741/250000)⟩, ⟨69, true, (24533/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 12, 35, 93, 22, 42], ⟨157, true, (8127/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [72, 86, 91, 94, 103, 40, 98], ⟨267, true, (19413/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [72, 1, 89, 91, 49, 29, 60], ⟨78, true, (222247/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [73, 2, 90, 92, 103, 27, 26], ⟨278, true, (202657/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [74, 3, 91, 93, 14, 24, 36], ⟨678, true, (89981/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [74, 45, 53, 4, 13, 110, 108], ⟨67, true, (113089/1000000)⟩⟩, ⟨.polynomial 73, [116, 0, 4], ⟨27, true, (151577/500000)⟩⟩, ⟨.polynomial 46, [114, 113, 12], ⟨34, true, (387551/1000000)⟩⟩]
def state62 : List Endpoint := [⟨34, true, (387551/1000000)⟩, ⟨27, true, (151577/500000)⟩, ⟨67, true, (113089/1000000)⟩, ⟨678, true, (89981/500000)⟩, ⟨278, true, (202657/1000000)⟩, ⟨78, true, (222247/1000000)⟩, ⟨267, true, (19413/200000)⟩, ⟨157, true, (8127/62500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨34, true, (387551/1000000)⟩, ⟨27, true, (151577/500000)⟩, ⟨67, true, (113089/1000000)⟩, ⟨678, true, (89981/500000)⟩, ⟨278, true, (202657/1000000)⟩, ⟨78, true, (222247/1000000)⟩, ⟨267, true, (19413/200000)⟩, ⟨157, true, (8127/62500)⟩, ⟨367, false, (335477/1000000)⟩, ⟨78, false, (425997/1000000)⟩, ⟨17, true, (139411/1000000)⟩, ⟨57, true, (86483/500000)⟩, ⟨37, false, (144309/250000)⟩, ⟨356, false, (133741/250000)⟩, ⟨69, true, (24533/200000)⟩, ⟨478, true, (3117/31250)⟩, ⟨56, false, (368457/1000000)⟩, ⟨567, true, (106487/1000000)⟩, ⟨167, true, (179343/1000000)⟩, ⟨146, true, (211747/1000000)⟩, ⟨169, true, (17297/100000)⟩, ⟨345, false, (136281/250000)⟩, ⟨135, false, (825891/1000000)⟩, ⟨378, true, (2069/12500)⟩, ⟨125, true, (444799/1000000)⟩, ⟨235, true, (414747/1000000)⟩, ⟨38, true, (380697/1000000)⟩, ⟨28, true, (40871/125000)⟩, ⟨347, true, (76329/500000)⟩, ⟨47, true, (8203/62500)⟩, ⟨367, true, (47113/250000)⟩, ⟨369, true, (40979/200000)⟩, ⟨256, true, (124657/1000000)⟩, ⟨89, true, (307719/1000000)⟩, ⟨156, true, (113571/500000)⟩, ⟨345, true, (174109/1000000)⟩, ⟨137, true, (2907/12500)⟩, ⟨578, true, (101469/1000000)⟩, ⟨59, true, (118307/1000000)⟩, ⟨15, true, (3739/31250)⟩, ⟨368, false, (365539/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 27, 33, 34, 37, 39, 41, 42, 43, 45, 47, 49, 50, 51, 53, 56, 61, 65, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 59, [75, 2, 30], ⟨37, true, (394541/1000000)⟩⟩, ⟨.polynomial 78, [76, 15, 32], ⟨39, true, (5257/12500)⟩⟩, ⟨.polynomial 47, [31, 13, 62], ⟨45, true, (198607/500000)⟩⟩, ⟨.polynomial 48, [14, 8, 40], ⟨58, true, (248341/500000)⟩⟩, ⟨.polynomial 49, [73, 8, 41], ⟨258, true, (198563/500000)⟩⟩, ⟨.polynomial 50, [73, 11, 23], ⟨127, true, (5772/15625)⟩⟩, ⟨.polynomial 51, [74, 73, 26], ⟨129, true, (35897/100000)⟩⟩, ⟨.polynomial 69, [71, 43, 14], ⟨135, true, (56949/125000)⟩⟩]
def state63 : List Endpoint := [⟨135, true, (56949/125000)⟩, ⟨129, true, (35897/100000)⟩, ⟨127, true, (5772/15625)⟩, ⟨258, true, (198563/500000)⟩, ⟨58, true, (248341/500000)⟩, ⟨45, true, (198607/500000)⟩, ⟨39, true, (5257/12500)⟩, ⟨37, true, (394541/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 65, [72, 38, 25], ⟨356, true, (387939/1000000)⟩⟩, ⟨.polynomial 52, [69, 67, 16], ⟨145, true, (4938/15625)⟩⟩, ⟨.polynomial 53, [27, 47, 13], ⟨568, true, (193959/500000)⟩⟩, ⟨.polynomial 54, [11, 50, 87, 8, 62], ⟨14, true, (92541/500000)⟩⟩, ⟨.polynomial 3, [88, 8, 38, 51, 63], ⟨18, true, (27099/125000)⟩⟩, ⟨.polynomial 4, [90, 86, 89, 51, 62], ⟨15, true, (14977/125000)⟩⟩, ⟨.polynomial 5, [91, 86, 89, 10, 64], ⟨56, true, (200771/1000000)⟩⟩, ⟨.polynomial 79, [90, 48, 13, 87, 65], ⟨69, true, (122801/1000000)⟩⟩]
def state64 : List Endpoint := [⟨69, true, (122801/1000000)⟩, ⟨56, true, (200771/1000000)⟩, ⟨15, true, (14977/125000)⟩, ⟨18, true, (27099/125000)⟩, ⟨14, true, (92541/500000)⟩, ⟨568, true, (193959/500000)⟩, ⟨145, true, (4938/15625)⟩, ⟨356, true, (387939/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 6, [93, 81, 42, 51, 68], ⟨358, true, (10429/62500)⟩⟩, ⟨.polynomial 8, [83, 76, 82, 7, 38], ⟨148, true, (130749/1000000)⟩⟩, ⟨.polynomial 10, [95, 75, 4, 81, 40], ⟨59, true, (3707/31250)⟩⟩, ⟨.polynomial 56, [96, 36, 4, 83, 32], ⟨57, true, (86523/500000)⟩⟩, ⟨.polynomial 12, [45, 77, 44, 83, 42], ⟨259, true, (196963/1000000)⟩⟩, ⟨.polynomial 70, [13, 38, 85, 55, 34], ⟨157, true, (65087/500000)⟩⟩, ⟨.polynomial 60, [97, 11, 94, 13, 38], ⟨368, true, (195829/1000000)⟩⟩, ⟨.polynomial 60, [39, 63, 95, 14, 12], ⟨36, false, (63549/250000)⟩⟩]
def state65 : List Endpoint := [⟨36, false, (63549/250000)⟩, ⟨368, true, (195829/1000000)⟩, ⟨157, true, (65087/500000)⟩, ⟨259, true, (196963/1000000)⟩, ⟨57, true, (86523/500000)⟩, ⟨59, true, (3707/31250)⟩, ⟨148, true, (130749/1000000)⟩, ⟨358, true, (10429/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 66, [88, 27, 47, 41, 32], ⟨578, true, (102427/1000000)⟩⟩, ⟨.polynomial 14, [51, 84, 21, 90, 69], ⟨48, true, (31129/200000)⟩⟩, ⟨.polynomial 57, [58, 52, 15, 105, 21, 101, 77], ⟨268, true, (141839/1000000)⟩⟩, ⟨.polynomial 16, [93, 7, 85, 104, 55, 13, 75], ⟨137, true, (46599/200000)⟩⟩, ⟨.polynomial 61, [87, 27, 11, 57, 93, 8, 37], ⟨345, true, (4383/25000)⟩⟩, ⟨.polynomial 71, [53, 101, 97, 25, 61, 16, 83], ⟨156, true, (228819/1000000)⟩⟩, ⟨.polynomial 74, [87, 57, 23, 26, 9, 17, 75], ⟨89, true, (77743/250000)⟩⟩, ⟨.polynomial 19, [89, 26, 46, 55, 13, 100, 77], ⟨178, true, (67723/500000)⟩⟩]
def state66 : List Endpoint := [⟨178, true, (67723/500000)⟩, ⟨89, true, (77743/250000)⟩, ⟨156, true, (228819/1000000)⟩, ⟨345, true, (4383/25000)⟩, ⟨137, true, (46599/200000)⟩, ⟨268, true, (141839/1000000)⟩, ⟨48, true, (31129/200000)⟩, ⟨578, true, (102427/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨178, true, (67723/500000)⟩, ⟨89, true, (77743/250000)⟩, ⟨156, true, (228819/1000000)⟩, ⟨345, true, (4383/25000)⟩, ⟨137, true, (46599/200000)⟩, ⟨268, true, (141839/1000000)⟩, ⟨48, true, (31129/200000)⟩, ⟨578, true, (102427/1000000)⟩, ⟨36, false, (63549/250000)⟩, ⟨368, true, (195829/1000000)⟩, ⟨157, true, (65087/500000)⟩, ⟨259, true, (196963/1000000)⟩, ⟨57, true, (86523/500000)⟩, ⟨59, true, (3707/31250)⟩, ⟨148, true, (130749/1000000)⟩, ⟨358, true, (10429/62500)⟩, ⟨69, true, (122801/1000000)⟩, ⟨56, true, (200771/1000000)⟩, ⟨15, true, (14977/125000)⟩, ⟨18, true, (27099/125000)⟩, ⟨14, true, (92541/500000)⟩, ⟨568, true, (193959/500000)⟩, ⟨356, true, (387939/1000000)⟩, ⟨135, true, (56949/125000)⟩, ⟨129, true, (35897/100000)⟩, ⟨127, true, (5772/15625)⟩, ⟨34, true, (387551/1000000)⟩, ⟨27, true, (151577/500000)⟩, ⟨67, true, (113089/1000000)⟩, ⟨678, true, (89981/500000)⟩, ⟨78, true, (222247/1000000)⟩, ⟨17, true, (139411/1000000)⟩, ⟨37, false, (144309/250000)⟩, ⟨478, true, (3117/31250)⟩, ⟨567, true, (106487/1000000)⟩, ⟨146, true, (211747/1000000)⟩, ⟨135, false, (825891/1000000)⟩, ⟨235, true, (414747/1000000)⟩, ⟨38, true, (380697/1000000)⟩, ⟨28, true, (40871/125000)⟩, ⟨347, true, (76329/500000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 32, 33, 34, 35, 37, 42, 44, 47, 49, 51, 54, 57, 58, 59, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 20, [77, 67, 63, 78, 13, 71, 49], ⟨256, true, (62347/500000)⟩⟩, ⟨.polynomial 75, [28, 16, 31, 38, 40, 65, 52], ⟨278, true, (40779/200000)⟩⟩, ⟨.polynomial 76, [59, 73, 26, 24, 13, 64, 47], ⟨369, true, (51403/250000)⟩⟩, ⟨.polynomial 22, [40, 61, 67, 73, 72, 69, 45], ⟨237, true, (57187/250000)⟩⟩, ⟨.polynomial 24, [26, 62, 38, 70, 68, 39, 46], ⟨367, true, (188723/1000000)⟩⟩, ⟨.polynomial 25, [82, 63, 23, 45, 81, 65, 41], ⟨47, true, (2058/15625)⟩⟩, ⟨.polynomial 26, [83, 39, 21, 0, 44, 66, 53], ⟨347, true, (153287/1000000)⟩⟩, ⟨.polynomial 29, [30, 79, 25, 16, 83, 28, 58], ⟨168, true, (102473/500000)⟩⟩]
def state67 : List Endpoint := [⟨168, true, (102473/500000)⟩, ⟨347, true, (153287/1000000)⟩, ⟨47, true, (2058/15625)⟩, ⟨367, true, (188723/1000000)⟩, ⟨237, true, (57187/250000)⟩, ⟨369, true, (51403/250000)⟩, ⟨278, true, (40779/200000)⟩, ⟨256, true, (62347/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 72, [86, 80, 13], ⟨28, true, (327839/1000000)⟩⟩, ⟨.polynomial 32, [84, 37, 4], ⟨37, true, (98703/250000)⟩⟩, ⟨.polynomial 33, [85, 82, 19], ⟨38, true, (381829/1000000)⟩⟩, ⟨.polynomial 77, [86, 27, 8], ⟨39, true, (421413/1000000)⟩⟩, ⟨.polynomial 34, [24, 42, 19], ⟨58, true, (12443/25000)⟩⟩, ⟨.polynomial 35, [9, 82, 77], ⟨235, true, (103687/250000)⟩⟩, ⟨.polynomial 36, [13, 82, 16], ⟨125, true, (446513/1000000)⟩⟩, ⟨.polynomial 37, [84, 13, 22], ⟨258, true, (199661/500000)⟩⟩]
def state68 : List Endpoint := [⟨258, true, (199661/500000)⟩, ⟨125, true, (446513/1000000)⟩, ⟨235, true, (103687/250000)⟩, ⟨58, true, (12443/25000)⟩, ⟨39, true, (421413/1000000)⟩, ⟨38, true, (381829/1000000)⟩, ⟨37, true, (98703/250000)⟩, ⟨28, true, (327839/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 67, [80, 20, 26], ⟨135, true, (456169/1000000)⟩⟩, ⟨.polynomial 62, [81, 12, 51], ⟨356, true, (38821/100000)⟩⟩, ⟨.polynomial 68, [52, 25, 47], ⟨568, true, (97219/250000)⟩⟩, ⟨.polynomial 63, [8, 51], ⟨378, true, (83189/500000)⟩⟩, ⟨.polynomial 64, [23], ⟨135, false, (20617/25000)⟩⟩, ⟨.polynomial 64, [4], ⟨345, false, (543831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [77, 21, 39, 100, 95, 46, 79], ⟨169, true, (173489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 28, 95, 101, 43, 93, 37], ⟨146, true, (26533/125000)⟩⟩]
def state69 : List Endpoint := [⟨146, true, (26533/125000)⟩, ⟨169, true, (173489/1000000)⟩, ⟨345, false, (543831/1000000)⟩, ⟨135, false, (20617/25000)⟩, ⟨378, true, (83189/500000)⟩, ⟨568, true, (97219/250000)⟩, ⟨356, true, (38821/100000)⟩, ⟨135, true, (456169/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [78, 29, 96, 102, 55, 49, 24], ⟨167, true, (9001/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [78, 92, 41, 103, 37, 94, 81], ⟨567, true, (53273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [77, 8, 43, 101, 77], ⟨56, false, (184049/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [78, 9, 44, 102, 33, 92, 86], ⟨468, true, (60817/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [79, 92, 40, 18, 34, 93, 87], ⟨478, true, (99859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [79, 38, 101, 104, 106, 16], ⟨56, true, (100473/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [80, 39, 102, 105, 18, 31], ⟨69, true, (61747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [81, 40, 103, 106, 82, 46], ⟨356, false, (534753/1000000)⟩⟩]
def state70 : List Endpoint := [⟨356, false, (534753/1000000)⟩, ⟨69, true, (61747/500000)⟩, ⟨56, true, (100473/500000)⟩, ⟨478, true, (99859/1000000)⟩, ⟨468, true, (60817/500000)⟩, ⟨56, false, (184049/500000)⟩, ⟨567, true, (53273/500000)⟩, ⟨167, true, (9001/50000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨356, false, (534753/1000000)⟩, ⟨69, true, (61747/500000)⟩, ⟨56, true, (100473/500000)⟩, ⟨478, true, (99859/1000000)⟩, ⟨468, true, (60817/500000)⟩, ⟨56, false, (184049/500000)⟩, ⟨567, true, (53273/500000)⟩, ⟨167, true, (9001/50000)⟩, ⟨146, true, (26533/125000)⟩, ⟨169, true, (173489/1000000)⟩, ⟨345, false, (543831/1000000)⟩, ⟨135, false, (20617/25000)⟩, ⟨378, true, (83189/500000)⟩, ⟨568, true, (97219/250000)⟩, ⟨135, true, (456169/1000000)⟩, ⟨258, true, (199661/500000)⟩, ⟨125, true, (446513/1000000)⟩, ⟨235, true, (103687/250000)⟩, ⟨58, true, (12443/25000)⟩, ⟨38, true, (381829/1000000)⟩, ⟨28, true, (327839/1000000)⟩, ⟨168, true, (102473/500000)⟩, ⟨347, true, (153287/1000000)⟩, ⟨47, true, (2058/15625)⟩, ⟨367, true, (188723/1000000)⟩, ⟨369, true, (51403/250000)⟩, ⟨256, true, (62347/500000)⟩, ⟨178, true, (67723/500000)⟩, ⟨89, true, (77743/250000)⟩, ⟨156, true, (228819/1000000)⟩, ⟨345, true, (4383/25000)⟩, ⟨137, true, (46599/200000)⟩, ⟨48, true, (31129/200000)⟩, ⟨578, true, (102427/1000000)⟩, ⟨36, false, (63549/250000)⟩, ⟨59, true, (3707/31250)⟩, ⟨15, true, (14977/125000)⟩, ⟨18, true, (27099/125000)⟩, ⟨34, true, (387551/1000000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (206482887077/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 38, 39, 40, 45, 50, 51, 58, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [0, 6, 24, 62, 49, 34], ⟨37, false, (36037/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [1, 7, 25, 63, 76, 3], ⟨57, true, (173221/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [2, 8, 26, 64, 76, 38, 74], ⟨17, true, (139523/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [3, 9, 27, 65, 22, 48, 73], ⟨78, false, (10637/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [4, 10, 28, 66, 4], ⟨367, false, (335207/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [5, 11, 29, 67, 19, 34], ⟨157, true, (130683/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [47, 60, 65, 68, 75, 32, 71], ⟨267, true, (9707/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [47, 1, 63, 65, 39, 25, 44], ⟨78, true, (223871/1000000)⟩⟩]
def state71 : List Endpoint := [⟨78, true, (223871/1000000)⟩, ⟨267, true, (9707/100000)⟩, ⟨157, true, (130683/1000000)⟩, ⟨367, false, (335207/1000000)⟩, ⟨78, false, (10637/25000)⟩, ⟨17, true, (139523/1000000)⟩, ⟨57, true, (173221/1000000)⟩, ⟨37, false, (36037/62500)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [48, 2, 64, 66, 12, 21, 29], ⟨678, true, (45237/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [48, 36, 42, 3, 11, 81, 79], ⟨67, true, (56669/500000)⟩⟩, ⟨.polynomial 73, [86, 0, 3], ⟨27, true, (18963/62500)⟩⟩, ⟨.polynomial 59, [84, 1, 35], ⟨37, true, (395061/1000000)⟩⟩, ⟨.polynomial 78, [85, 13, 37], ⟨39, true, (211053/500000)⟩⟩, ⟨.polynomial 47, [36, 11, 71], ⟨45, true, (397933/1000000)⟩⟩, ⟨.polynomial 48, [12, 6, 47], ⟨58, true, (499519/1000000)⟩⟩, ⟨.polynomial 50, [81, 8, 22], ⟨127, true, (37009/100000)⟩⟩]
def state72 : List Endpoint := [⟨127, true, (37009/100000)⟩, ⟨58, true, (499519/1000000)⟩, ⟨45, true, (397933/1000000)⟩, ⟨39, true, (211053/500000)⟩, ⟨37, true, (395061/1000000)⟩, ⟨27, true, (18963/62500)⟩, ⟨67, true, (56669/500000)⟩, ⟨678, true, (45237/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 51, [82, 81, 25], ⟨129, true, (359489/1000000)⟩⟩, ⟨.polynomial 69, [79, 48, 11], ⟨135, true, (228339/500000)⟩⟩, ⟨.polynomial 65, [80, 42, 24], ⟨356, true, (388269/1000000)⟩⟩, ⟨.polynomial 52, [77, 75, 13], ⟨145, true, (316683/1000000)⟩⟩, ⟨.polynomial 53, [26, 53, 11], ⟨568, true, (389921/1000000)⟩⟩, ⟨.polynomial 54, [59, 57, 95, 7, 70], ⟨14, true, (37079/200000)⟩⟩, ⟨.polynomial 3, [96, 7, 41, 58, 71], ⟨18, true, (217959/1000000)⟩⟩, ⟨.polynomial 4, [98, 94, 97, 58, 70], ⟨15, true, (29981/250000)⟩⟩]
def state73 : List Endpoint := [⟨15, true, (29981/250000)⟩, ⟨18, true, (217959/1000000)⟩, ⟨14, true, (37079/200000)⟩, ⟨568, true, (389921/1000000)⟩, ⟨145, true, (316683/1000000)⟩, ⟨356, true, (388269/1000000)⟩, ⟨135, true, (228339/500000)⟩, ⟨129, true, (359489/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 5, [99, 94, 97, 9, 72], ⟨56, true, (161/800)⟩⟩, ⟨.polynomial 79, [98, 53, 12, 95, 73], ⟨69, true, (123611/1000000)⟩⟩, ⟨.polynomial 6, [101, 89, 45, 56, 76], ⟨358, true, (33541/200000)⟩⟩, ⟨.polynomial 8, [91, 84, 90, 7, 37], ⟨148, true, (32793/250000)⟩⟩, ⟨.polynomial 10, [103, 83, 4, 89, 39], ⟨59, true, (59417/500000)⟩⟩, ⟨.polynomial 56, [104, 35, 4, 91, 29], ⟨57, true, (86637/500000)⟩⟩, ⟨.polynomial 12, [47, 85, 46, 91, 41], ⟨259, true, (24729/125000)⟩⟩, ⟨.polynomial 70, [13, 37, 93, 60, 31], ⟨157, true, (4087/31250)⟩⟩]
def state74 : List Endpoint := [⟨157, true, (4087/31250)⟩, ⟨259, true, (24729/125000)⟩, ⟨57, true, (86637/500000)⟩, ⟨59, true, (59417/500000)⟩, ⟨148, true, (32793/250000)⟩, ⟨358, true, (33541/200000)⟩, ⟨69, true, (123611/1000000)⟩, ⟨56, true, (161/800)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨157, true, (4087/31250)⟩, ⟨259, true, (24729/125000)⟩, ⟨57, true, (86637/500000)⟩, ⟨59, true, (59417/500000)⟩, ⟨148, true, (32793/250000)⟩, ⟨358, true, (33541/200000)⟩, ⟨69, true, (123611/1000000)⟩, ⟨56, true, (161/800)⟩, ⟨15, true, (29981/250000)⟩, ⟨18, true, (217959/1000000)⟩, ⟨14, true, (37079/200000)⟩, ⟨568, true, (389921/1000000)⟩, ⟨356, true, (388269/1000000)⟩, ⟨135, true, (228339/500000)⟩, ⟨129, true, (359489/1000000)⟩, ⟨127, true, (37009/100000)⟩, ⟨58, true, (499519/1000000)⟩, ⟨37, true, (395061/1000000)⟩, ⟨27, true, (18963/62500)⟩, ⟨678, true, (45237/250000)⟩, ⟨78, true, (223871/1000000)⟩, ⟨367, false, (335207/1000000)⟩, ⟨78, false, (10637/25000)⟩, ⟨17, true, (139523/1000000)⟩, ⟨37, false, (36037/62500)⟩, ⟨478, true, (99859/1000000)⟩, ⟨56, false, (184049/500000)⟩, ⟨567, true, (53273/500000)⟩, ⟨146, true, (26533/125000)⟩, ⟨378, true, (83189/500000)⟩, ⟨258, true, (199661/500000)⟩, ⟨125, true, (446513/1000000)⟩, ⟨235, true, (103687/250000)⟩, ⟨38, true, (381829/1000000)⟩, ⟨28, true, (327839/1000000)⟩, ⟨347, true, (153287/1000000)⟩, ⟨47, true, (2058/15625)⟩, ⟨256, true, (62347/500000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨25, false, (33171575847/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 21, 23, 24, 27, 28, 29, 31, 35, 37, 38, 40, 44, 47, 48, 49, 51, 52, 54, 55, 58, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 60, [71, 11, 68, 12, 26], ⟨368, true, (196609/1000000)⟩⟩, ⟨.polynomial 66, [61, 20, 30, 28, 22], ⟨578, true, (20617/200000)⟩⟩, ⟨.polynomial 14, [35, 57, 18, 63, 43], ⟨48, true, (156349/1000000)⟩⟩, ⟨.polynomial 57, [40, 36, 14, 78, 33, 74, 50], ⟨268, true, (71241/500000)⟩⟩, ⟨.polynomial 16, [66, 6, 58, 77, 39, 12, 48], ⟨137, true, (233277/1000000)⟩⟩, ⟨.polynomial 61, [60, 22, 10, 41, 66, 7, 27], ⟨345, true, (176139/1000000)⟩⟩, ⟨.polynomial 71, [37, 74, 70, 22, 43, 15, 56], ⟨156, true, (229971/1000000)⟩⟩, ⟨.polynomial 74, [60, 41, 21, 23, 8, 16, 49], ⟨89, true, (313171/1000000)⟩⟩]
def state75 : List Endpoint := [⟨89, true, (313171/1000000)⟩, ⟨156, true, (229971/1000000)⟩, ⟨345, true, (176139/1000000)⟩, ⟨137, true, (233277/1000000)⟩, ⟨268, true, (71241/500000)⟩, ⟨48, true, (156349/1000000)⟩, ⟨578, true, (20617/200000)⟩, ⟨368, true, (196609/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 19, [62, 38, 33, 39, 12, 73, 51], ⟨178, true, (68061/500000)⟩⟩, ⟨.polynomial 20, [82, 72, 68, 83, 12, 76, 54], ⟨256, true, (62359/500000)⟩⟩, ⟨.polynomial 75, [28, 15, 30, 42, 44, 70, 57], ⟨278, true, (102567/500000)⟩⟩, ⟨.polynomial 76, [64, 78, 25, 23, 12, 69, 53], ⟨369, true, (51527/250000)⟩⟩, ⟨.polynomial 24, [24, 66, 39, 74, 72, 40, 51], ⟨367, true, (94457/500000)⟩⟩, ⟨.polynomial 29, [26, 81, 21, 12, 85, 24, 60], ⟨168, true, (102929/500000)⟩⟩, ⟨.polynomial 33, [85, 82, 13], ⟨38, true, (382609/1000000)⟩⟩, ⟨.polynomial 77, [86, 21, 3], ⟨39, true, (422719/1000000)⟩⟩]
def state76 : List Endpoint := [⟨39, true, (422719/1000000)⟩, ⟨38, true, (382609/1000000)⟩, ⟨168, true, (102929/500000)⟩, ⟨367, true, (94457/500000)⟩, ⟨369, true, (51527/250000)⟩, ⟨278, true, (102567/500000)⟩, ⟨256, true, (62359/500000)⟩, ⟨178, true, (68061/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 34, [18, 36, 14], ⟨58, true, (50023/100000)⟩⟩, ⟨.polynomial 36, [7, 81, 10], ⟨125, true, (447689/1000000)⟩⟩, ⟨.polynomial 37, [83, 7, 16], ⟨258, true, (401219/1000000)⟩⟩, ⟨.polynomial 67, [79, 14, 19], ⟨135, true, (457061/1000000)⟩⟩, ⟨.polynomial 62, [80, 7, 47], ⟨356, true, (19423/50000)⟩⟩, ⟨.polynomial 68, [48, 19, 40], ⟨568, true, (390579/1000000)⟩⟩, ⟨.polynomial 63, [7, 46], ⟨378, true, (166959/1000000)⟩⟩, ⟨.polynomial 64, [17], ⟨135, false, (823861/1000000)⟩⟩]
def state77 : List Endpoint := [⟨135, false, (823861/1000000)⟩, ⟨378, true, (166959/1000000)⟩, ⟨568, true, (390579/1000000)⟩, ⟨356, true, (19423/50000)⟩, ⟨135, true, (457061/1000000)⟩, ⟨258, true, (401219/1000000)⟩, ⟨125, true, (447689/1000000)⟩, ⟨58, true, (50023/100000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [75, 14, 31, 98, 93, 38, 77], ⟨169, true, (86919/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 21, 93, 99, 35, 91, 29], ⟨146, true, (212647/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [76, 22, 94, 100, 49, 41, 17], ⟨167, true, (90271/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [76, 90, 33, 101, 29, 92, 79], ⟨567, true, (13323/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [75, 7, 35, 99, 75], ⟨56, false, (45981/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 8, 36, 100, 26, 90, 84], ⟨468, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [76, 29, 98, 101, 103, 13], ⟨56, true, (20137/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [77, 30, 99, 102, 15, 23], ⟨69, true, (24817/200000)⟩⟩]
def state78 : List Endpoint := [⟨69, true, (24817/200000)⟩, ⟨56, true, (20137/100000)⟩, ⟨468, true, (60987/500000)⟩, ⟨56, false, (45981/125000)⟩, ⟨567, true, (13323/125000)⟩, ⟨167, true, (90271/500000)⟩, ⟨146, true, (212647/1000000)⟩, ⟨169, true, (86919/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨69, true, (24817/200000)⟩, ⟨56, true, (20137/100000)⟩, ⟨468, true, (60987/500000)⟩, ⟨56, false, (45981/125000)⟩, ⟨567, true, (13323/125000)⟩, ⟨167, true, (90271/500000)⟩, ⟨146, true, (212647/1000000)⟩, ⟨169, true, (86919/500000)⟩, ⟨135, false, (823861/1000000)⟩, ⟨378, true, (166959/1000000)⟩, ⟨568, true, (390579/1000000)⟩, ⟨135, true, (457061/1000000)⟩, ⟨258, true, (401219/1000000)⟩, ⟨125, true, (447689/1000000)⟩, ⟨58, true, (50023/100000)⟩, ⟨38, true, (382609/1000000)⟩, ⟨168, true, (102929/500000)⟩, ⟨367, true, (94457/500000)⟩, ⟨369, true, (51527/250000)⟩, ⟨256, true, (62359/500000)⟩, ⟨178, true, (68061/500000)⟩, ⟨89, true, (313171/1000000)⟩, ⟨156, true, (229971/1000000)⟩, ⟨345, true, (176139/1000000)⟩, ⟨137, true, (233277/1000000)⟩, ⟨48, true, (156349/1000000)⟩, ⟨578, true, (20617/200000)⟩, ⟨368, true, (196609/1000000)⟩, ⟨59, true, (59417/500000)⟩, ⟨358, true, (33541/200000)⟩, ⟨15, true, (29981/250000)⟩, ⟨18, true, (217959/1000000)⟩, ⟨235, true, (103687/250000)⟩, ⟨158, false, (35944106923/50000000000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨34, false, (98002058953/125000000000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 35, 37, 40, 41, 64, 70, 71, 72, 73, 74, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [39, 27, 60, 63, 40, 29], ⟨356, false, (534611/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [0, 5, 18, 53, 66, 2], ⟨57, true, (17339/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [1, 6, 19, 54, 1], ⟨367, false, (335027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [2, 7, 20, 55, 14, 25], ⟨157, true, (16391/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [39, 48, 53, 56, 63, 23, 59], ⟨267, true, (97073/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [39, 1, 51, 53, 30, 19, 36], ⟨78, true, (224959/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [40, 2, 52, 54, 8, 16, 22], ⟨678, true, (11351/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [40, 27, 33, 3, 8, 69, 67], ⟨67, true, (1419/12500)⟩⟩]
def state79 : List Endpoint := [⟨67, true, (1419/12500)⟩, ⟨678, true, (11351/62500)⟩, ⟨78, true, (224959/1000000)⟩, ⟨267, true, (97073/1000000)⟩, ⟨157, true, (16391/125000)⟩, ⟨367, false, (335027/1000000)⟩, ⟨57, true, (17339/100000)⟩, ⟨356, false, (534611/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 78, [71, 8, 26], ⟨39, true, (423193/1000000)⟩⟩, ⟨.polynomial 48, [7, 3, 35], ⟨58, true, (250717/500000)⟩⟩, ⟨.polynomial 50, [66, 5, 15], ⟨127, true, (74123/200000)⟩⟩, ⟨.polynomial 51, [67, 66, 18], ⟨129, true, (179919/500000)⟩⟩, ⟨.polynomial 69, [64, 36, 8], ⟨135, true, (91481/200000)⟩⟩, ⟨.polynomial 65, [65, 30, 17], ⟨356, true, (194249/500000)⟩⟩, ⟨.polynomial 52, [62, 60, 10], ⟨145, true, (39641/125000)⟩⟩, ⟨.polynomial 53, [19, 41, 8], ⟨568, true, (78257/200000)⟩⟩]
def state80 : List Endpoint := [⟨568, true, (78257/200000)⟩, ⟨145, true, (39641/125000)⟩, ⟨356, true, (194249/500000)⟩, ⟨135, true, (91481/200000)⟩, ⟨129, true, (179919/500000)⟩, ⟨127, true, (74123/200000)⟩, ⟨58, true, (250717/500000)⟩, ⟨39, true, (423193/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 3, [80, 6, 31, 46, 56], ⟨18, true, (218747/1000000)⟩⟩, ⟨.polynomial 4, [82, 78, 81, 45, 55], ⟨15, true, (29999/250000)⟩⟩, ⟨.polynomial 5, [83, 78, 81, 8, 57], ⟨56, true, (201573/1000000)⟩⟩, ⟨.polynomial 79, [82, 40, 10, 79, 58], ⟨69, true, (24833/200000)⟩⟩, ⟨.polynomial 6, [85, 73, 35, 43, 61], ⟨358, true, (4207/25000)⟩⟩, ⟨.polynomial 10, [86, 66, 3, 72, 29], ⟨59, true, (118977/1000000)⟩⟩, ⟨.polynomial 56, [87, 26, 3, 74, 21], ⟨57, true, (86713/500000)⟩⟩, ⟨.polynomial 70, [10, 27, 75, 45, 22], ⟨157, true, (32799/250000)⟩⟩]
def state81 : List Endpoint := [⟨157, true, (32799/250000)⟩, ⟨57, true, (86713/500000)⟩, ⟨59, true, (118977/1000000)⟩, ⟨358, true, (4207/25000)⟩, ⟨69, true, (24833/200000)⟩, ⟨56, true, (201573/1000000)⟩, ⟨15, true, (29999/250000)⟩, ⟨18, true, (218747/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨157, true, (32799/250000)⟩, ⟨57, true, (86713/500000)⟩, ⟨59, true, (118977/1000000)⟩, ⟨358, true, (4207/25000)⟩, ⟨69, true, (24833/200000)⟩, ⟨56, true, (201573/1000000)⟩, ⟨18, true, (218747/1000000)⟩, ⟨568, true, (78257/200000)⟩, ⟨145, true, (39641/125000)⟩, ⟨356, true, (194249/500000)⟩, ⟨129, true, (179919/500000)⟩, ⟨127, true, (74123/200000)⟩, ⟨58, true, (250717/500000)⟩, ⟨67, true, (1419/12500)⟩, ⟨678, true, (11351/62500)⟩, ⟨78, true, (224959/1000000)⟩, ⟨367, false, (335027/1000000)⟩, ⟨56, false, (45981/125000)⟩, ⟨567, true, (13323/125000)⟩, ⟨146, true, (212647/1000000)⟩, ⟨378, true, (166959/1000000)⟩, ⟨258, true, (401219/1000000)⟩, ⟨125, true, (447689/1000000)⟩, ⟨38, true, (382609/1000000)⟩, ⟨256, true, (62359/500000)⟩, ⟨235, true, (103687/250000)⟩, ⟨145, false, (34352161759/62500000000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨358, false, (1802093053/3437500000)⟩, ⟨125, false, (202109475051/250000000000)⟩, ⟨39, false, (1119471389853/1375000000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨28, false, (55082897207/110000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (28147838241/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (12170008683/25000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 21, 27, 28, 30, 33, 36, 37, 39, 43, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87, 89, 90, 91] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 80, [49, 36, 10, 8, 29], ⟨149, true, (98577/500000)⟩⟩, ⟨.polynomial 60, [53, 8, 52, 10, 18], ⟨368, true, (98573/500000)⟩⟩, ⟨.polynomial 66, [45, 16, 22, 20, 18], ⟨578, true, (10353/100000)⟩⟩, ⟨.polynomial 14, [26, 41, 15, 47, 31], ⟨48, true, (156827/1000000)⟩⟩, ⟨.polynomial 57, [28, 27, 11, 59, 25, 56, 36], ⟨268, true, (35741/250000)⟩⟩, ⟨.polynomial 71, [27, 56, 52, 17, 29, 11, 39], ⟨156, true, (7211/31250)⟩⟩, ⟨.polynomial 20, [59, 52, 48, 60, 8, 56, 36], ⟨256, true, (62367/500000)⟩⟩, ⟨.polynomial 24, [16, 44, 25, 52, 50, 26, 33], ⟨367, true, (189049/1000000)⟩⟩]
def state82 : List Endpoint := [⟨367, true, (189049/1000000)⟩, ⟨256, true, (62367/500000)⟩, ⟨156, true, (7211/31250)⟩, ⟨268, true, (35741/250000)⟩, ⟨48, true, (156827/1000000)⟩, ⟨578, true, (10353/100000)⟩, ⟨368, true, (98573/500000)⟩, ⟨149, true, (98577/500000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 81, [62, 13, 1], ⟨25, true, (419307/1000000)⟩⟩, ⟨.polynomial 72, [63, 60, 4], ⟨28, true, (82241/250000)⟩⟩, ⟨.polynomial 32, [62, 23, 2], ⟨37, true, (395569/1000000)⟩⟩, ⟨.polynomial 33, [63, 62, 9], ⟨38, true, (191573/500000)⟩⟩, ⟨.polynomial 34, [13, 27, 9], ⟨58, true, (100383/200000)⟩⟩, ⟨.polynomial 36, [6, 60, 7], ⟨125, true, (224243/500000)⟩⟩, ⟨.polynomial 82, [53, 51, 14], ⟨145, true, (79299/250000)⟩⟩, ⟨.polynomial 83, [0], ⟨134, false, (170701/250000)⟩⟩]
def state83 : List Endpoint := [⟨134, false, (170701/250000)⟩, ⟨145, true, (79299/250000)⟩, ⟨125, true, (224243/500000)⟩, ⟨58, true, (100383/200000)⟩, ⟨38, true, (191573/500000)⟩, ⟨37, true, (395569/1000000)⟩, ⟨28, true, (82241/250000)⟩, ⟨25, true, (419307/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨134, false, (170701/250000)⟩, ⟨125, true, (224243/500000)⟩, ⟨58, true, (100383/200000)⟩, ⟨38, true, (191573/500000)⟩, ⟨37, true, (395569/1000000)⟩, ⟨28, true, (82241/250000)⟩, ⟨25, true, (419307/1000000)⟩, ⟨367, true, (189049/1000000)⟩, ⟨256, true, (62367/500000)⟩, ⟨48, true, (156827/1000000)⟩, ⟨368, true, (98573/500000)⟩, ⟨149, true, (98577/500000)⟩, ⟨57, true, (86713/500000)⟩, ⟨358, true, (4207/25000)⟩, ⟨69, true, (24833/200000)⟩, ⟨129, true, (179919/500000)⟩, ⟨127, true, (74123/200000)⟩, ⟨235, true, (103687/250000)⟩, ⟨359, false, (724173/1000000)⟩, ⟨38, false, (151673124789/275000000000)⟩, ⟨35, false, (212327/250000)⟩, ⟨29, false, (60450853487/110000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 17, 19, 20, 26, 27, 41, 43, 47, 48, 49, 51, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [21, 31, 14, 38, 12, 33, 22], ⟨567, true, (10661/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [21, 30, 13, 5, 10, 31, 26], ⟨478, true, (99989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [21, 12, 37, 38, 39, 4], ⟨56, true, (100827/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [22, 13, 38, 39, 23, 16], ⟨356, false, (267257/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [0, 3, 11, 33, 41, 1], ⟨57, true, (34701/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [23, 27, 31, 34, 39, 13, 36], ⟨267, true, (3883/40000)⟩⟩]
def state84 : List Endpoint := [⟨267, true, (3883/40000)⟩, ⟨57, true, (34701/200000)⟩, ⟨356, false, (267257/500000)⟩, ⟨56, true, (100827/500000)⟩, ⟨478, true, (99989/1000000)⟩, ⟨567, true, (10661/100000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-191573/500000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-156827/1000000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-103687/250000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-224243/500000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-179919/500000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((170701/250000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-279/1000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-98577/500000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-99989/1000000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-34701/200000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-3883/40000),[])]
def factor17 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-10661/100000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-62367/500000),[])]
def factor22 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-74123/200000),[])]
def factor26 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5]),(-1,[3])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[6]), (-1,[1])]
def factor36 : Polynomial := [(1,[7]), (-1,[0])]
def factor37 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation38
def factor38 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation39
def factor39 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
def factor40 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-82241/250000),[])]
def factor41 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-419307/1000000),[])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation42
def factor42 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
def factor43 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor44 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (191573/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((191573/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨48, true, (156827/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((156827/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨125, true, (224243/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((224243/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (179919/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((179919/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨134, false, (170701/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((170701/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (98577/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((98577/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨478, true, (99989/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((99989/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (34701/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((34701/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (3883/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((3883/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (10661/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((10661/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (62367/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((62367/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (74123/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((74123/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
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
  · have he := hb (⟨28, true, (82241/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((82241/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (419307/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((419307/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((51671/200000),(180791/500000)), ((14647/62500),(40313/125000)), ((664623/1000000),(87813/125000)), ((41737/62500),(350443/500000)), ((68581/100000),(716611/1000000)), ((646971/1000000),(359127/500000)), ((231111/1000000),(158957/500000)), ((260829/1000000),(174789/500000)), ((321039/500000),(682241/1000000)), ((351491/500000),(729583/1000000)), ((983157/1000000),1), ((390493/1000000),(425803/1000000)), ((186349/500000),(403499/1000000)), ((960353/1000000),1)]

def box0 : Box := [((64211/500000),(41603/100000)), ((25027/200000),(1358/3125)), ((116671/200000),(406043/500000)), ((127807/250000),(212327/250000)), ((450537/1000000),(212327/250000)), ((8556/15625),(435799/500000)), ((2688/15625),(142783/250000)), ((141667/1000000),(41603/100000)), ((383367/1000000),(220/251)), ((540111/1000000),(220/251)), ((770837/1000000),1), ((354401/1000000),(31657/55000)), ((149051/500000),(31657/55000)), ((180589/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(64211/500000)⟩, ⟨1,11,true,(354401/1000000)⟩, ⟨2,2,true,(116671/200000)⟩, ⟨3,3,true,(127807/250000)⟩, ⟨4,1,false,(1358/3125)⟩, ⟨5,4,true,(450537/1000000)⟩, ⟨6,12,true,(149051/500000)⟩, ⟨7,2,false,(406043/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((64211/500000),(41603/100000)), ((25027/200000),(1358/3125)), ((116671/200000),(406043/500000)), ((144403/250000),(389691/500000)), ((100733/200000),(212327/250000)), ((8556/15625),(10391/12500)), ((2688/15625),(142783/250000)), ((141667/1000000),(41603/100000)), ((383367/1000000),(220/251)), ((540111/1000000),(220/251)), ((433357/500000),1), ((354401/1000000),(31657/55000)), ((149051/500000),(142577/250000)), ((753689/1000000),1)]
def cutGroup1 : List Cut := [⟨7,3,true,(144403/250000)⟩, ⟨7,10,true,(433357/500000)⟩, ⟨8,3,false,(389691/500000)⟩, ⟨9,4,true,(486783/1000000)⟩, ⟨9,12,false,(142577/250000)⟩, ⟨10,13,true,(753689/1000000)⟩, ⟨11,4,true,(100733/200000)⟩, ⟨11,5,false,(10391/12500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((64211/500000),(41603/100000)), ((25027/200000),(1358/3125)), ((116671/200000),(406043/500000)), ((144403/250000),(389691/500000)), ((100733/200000),(212327/250000)), ((8556/15625),(10391/12500)), ((2688/15625),(266301/500000)), ((141667/1000000),(41603/100000)), ((425057/1000000),(795179/1000000)), ((653347/1000000),(10391/12500)), ((433357/500000),1), ((354401/1000000),(31657/55000)), ((149051/500000),(142577/250000)), ((20397/25000),1)]
def cutGroup2 : List Cut := [⟨11,13,true,(20397/25000)⟩, ⟨12,6,false,(112363/200000)⟩, ⟨13,8,false,(795179/1000000)⟩, ⟨14,9,false,(10391/12500)⟩, ⟨15,8,true,(40413/100000)⟩, ⟨16,6,false,(266301/500000)⟩, ⟨17,8,true,(425057/1000000)⟩, ⟨18,9,true,(653347/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((64211/500000),(41603/100000)), ((25027/200000),(1358/3125)), ((116671/200000),(406043/500000)), ((144403/250000),(389691/500000)), ((100733/200000),(212327/250000)), ((8556/15625),(10391/12500)), ((21949/125000),(396947/1000000)), ((158717/1000000),(51001/125000)), ((232723/500000),(187507/250000)), ((653347/1000000),(10391/12500)), ((433357/500000),1), ((354401/1000000),(31657/55000)), ((149051/500000),(142577/250000)), ((20397/25000),1)]
def cutGroup3 : List Cut := [⟨19,7,true,(158717/1000000)⟩, ⟨20,7,false,(51001/125000)⟩, ⟨21,6,false,(479047/1000000)⟩, ⟨22,6,true,(21949/125000)⟩, ⟨23,6,false,(396947/1000000)⟩, ⟨24,8,false,(187507/250000)⟩, ⟨25,8,true,(111459/250000)⟩, ⟨26,8,true,(232723/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((6769/50000),(41603/100000)), ((25027/200000),(1358/3125)), ((116671/200000),(781167/1000000)), ((144403/250000),(389691/500000)), ((259139/500000),(781167/1000000)), ((144403/250000),(10391/12500)), ((21949/125000),(396947/1000000)), ((158717/1000000),(51001/125000)), ((232723/500000),(187507/250000)), ((653347/1000000),(10391/12500)), ((433357/500000),1), ((354401/1000000),(556171/1000000)), ((149051/500000),(560991/1000000)), ((20397/25000),1)]
def cutGroup4 : List Cut := [⟨27,5,true,(144403/250000)⟩, ⟨28,4,false,(406043/500000)⟩, ⟨29,0,true,(6769/50000)⟩, ⟨30,2,false,(781167/1000000)⟩, ⟨30,11,false,(556171/1000000)⟩, ⟨31,4,false,(781167/1000000)⟩, ⟨32,4,true,(259139/500000)⟩, ⟨32,12,false,(560991/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((3617/25000),(51001/125000)), ((34593/250000),(396947/1000000)), ((116671/200000),(781167/1000000)), ((144403/250000),(389691/500000)), ((144403/250000),(781167/1000000)), ((598761/1000000),(20187/25000)), ((21949/125000),(396947/1000000)), ((158717/1000000),(51001/125000)), ((123331/250000),(187507/250000)), ((653347/1000000),(10391/12500)), ((433357/500000),1), ((354401/1000000),(556171/1000000)), ((149051/500000),(560991/1000000)), ((20397/25000),1)]
def cutGroup5 : List Cut := [⟨33,5,false,(20187/25000)⟩, ⟨34,1,true,(34593/250000)⟩, ⟨35,1,false,(396947/1000000)⟩, ⟨36,0,false,(51001/125000)⟩, ⟨37,4,true,(144403/250000)⟩, ⟨38,5,true,(598761/1000000)⟩, ⟨39,8,true,(123331/250000)⟩, ⟨0,0,true,(3617/25000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((179409/1000000),(51001/125000)), ((42477/250000),(366419/1000000)), ((633923/1000000),(775359/1000000)), ((619433/1000000),(389691/500000)), ((144403/250000),(781167/1000000)), ((598761/1000000),(20187/25000)), ((21949/125000),(396947/1000000)), ((158717/1000000),(51001/125000)), ((123331/250000),(187507/250000)), ((653347/1000000),(10391/12500)), ((433357/500000),1), ((365389/1000000),(556171/1000000)), ((355427/1000000),(560991/1000000)), ((20397/25000),1)]
def cutGroup6 : List Cut := [⟨40,0,true,(179409/1000000)⟩, ⟨41,1,true,(42477/250000)⟩, ⟨1,11,true,(365389/1000000)⟩, ⟨2,2,true,(633923/1000000)⟩, ⟨4,1,false,(366419/1000000)⟩, ⟨6,12,true,(355427/1000000)⟩, ⟨7,2,false,(775359/1000000)⟩, ⟨7,3,true,(619433/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((179409/1000000),(51001/125000)), ((42477/250000),(366419/1000000)), ((633923/1000000),(775359/1000000)), ((619433/1000000),(365669/500000)), ((301311/500000),(781167/1000000)), ((598761/1000000),(781557/1000000)), ((21949/125000),(396947/1000000)), ((158717/1000000),(51001/125000)), ((123331/250000),(373643/500000)), ((653347/1000000),(10391/12500)), ((115609/125000),1), ((365389/1000000),(262669/500000)), ((355427/1000000),(502167/1000000)), ((7203/8000),1)]
def cutGroup7 : List Cut := [⟨7,10,true,(115609/125000)⟩, ⟨7,11,false,(262669/500000)⟩, ⟨8,3,false,(365669/500000)⟩, ⟨9,4,true,(301311/500000)⟩, ⟨9,12,false,(502167/1000000)⟩, ⟨11,5,false,(781557/1000000)⟩, ⟨11,13,true,(7203/8000)⟩, ⟨13,8,false,(373643/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((179409/1000000),(51001/125000)), ((187027/1000000),(366419/1000000)), ((633923/1000000),(775359/1000000)), ((619433/1000000),(365669/500000)), ((301311/500000),(781167/1000000)), ((598761/1000000),(781557/1000000)), ((105147/500000),(391651/1000000)), ((12969/62500),(180791/500000)), ((542831/1000000),(373643/500000)), ((351491/500000),(781557/1000000)), ((115609/125000),1), ((365389/1000000),(262669/500000)), ((355427/1000000),(502167/1000000)), ((7203/8000),1)]
def cutGroup8 : List Cut := [⟨14,9,false,(781557/1000000)⟩, ⟨15,8,true,(542831/1000000)⟩, ⟨18,9,true,(351491/500000)⟩, ⟨19,7,true,(12969/62500)⟩, ⟨20,7,false,(180791/500000)⟩, ⟨21,6,false,(391651/1000000)⟩, ⟨22,6,true,(105147/500000)⟩, ⟨23,1,true,(187027/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((179409/1000000),(51001/125000)), ((187027/1000000),(366419/1000000)), ((633923/1000000),(745867/1000000)), ((619433/1000000),(365669/500000)), ((301311/500000),(745867/1000000)), ((619433/1000000),(781557/1000000)), ((105147/500000),(40313/125000)), ((12969/62500),(180791/500000)), ((286091/500000),(686899/1000000)), ((351491/500000),(781557/1000000)), ((115609/125000),1), ((365389/1000000),(238647/500000)), ((355427/1000000),(502167/1000000)), ((7203/8000),1)]
def cutGroup9 : List Cut := [⟨23,6,false,(40313/125000)⟩, ⟨24,8,false,(686899/1000000)⟩, ⟨26,4,false,(47863/62500)⟩, ⟨26,8,true,(286091/500000)⟩, ⟨27,5,true,(619433/1000000)⟩, ⟨30,2,false,(745867/1000000)⟩, ⟨30,11,false,(238647/500000)⟩, ⟨31,4,false,(745867/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((179409/1000000),(180791/500000)), ((187027/1000000),(40313/125000)), ((633923/1000000),(745867/1000000)), ((619433/1000000),(351551/500000)), ((619433/1000000),(745867/1000000)), ((646971/1000000),(185947/250000)), ((105147/500000),(40313/125000)), ((12969/62500),(180791/500000)), ((286091/500000),(686899/1000000)), ((351491/500000),(781557/1000000)), ((115609/125000),1), ((365389/1000000),(238647/500000)), ((355427/1000000),(100299/200000)), ((7203/8000),1)]
def cutGroup10 : List Cut := [⟨32,12,false,(100299/200000)⟩, ⟨33,5,false,(47613/62500)⟩, ⟨35,1,false,(40313/125000)⟩, ⟨36,0,false,(180791/500000)⟩, ⟨37,4,true,(619433/1000000)⟩, ⟨38,5,true,(646971/1000000)⟩, ⟨42,3,false,(351551/500000)⟩, ⟨42,5,false,(185947/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((51671/200000),(180791/500000)), ((14647/62500),(40313/125000)), ((664623/1000000),(87813/125000)), ((41737/62500),(351551/500000)), ((619433/1000000),(745867/1000000)), ((646971/1000000),(185947/250000)), ((105147/500000),(40313/125000)), ((12969/62500),(180791/500000)), ((286091/500000),(686899/1000000)), ((351491/500000),(781557/1000000)), ((115609/125000),1), ((390493/1000000),(238647/500000)), ((186349/500000),(100299/200000)), ((916331/1000000),1)]
def cutGroup11 : List Cut := [⟨42,13,true,(916331/1000000)⟩, ⟨40,0,true,(51671/200000)⟩, ⟨41,1,true,(14647/62500)⟩, ⟨1,11,true,(390493/1000000)⟩, ⟨2,2,true,(664623/1000000)⟩, ⟨6,12,true,(186349/500000)⟩, ⟨7,2,false,(87813/125000)⟩, ⟨7,3,true,(41737/62500)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((51671/200000),(180791/500000)), ((14647/62500),(40313/125000)), ((664623/1000000),(87813/125000)), ((41737/62500),(350443/500000)), ((323529/500000),(716611/1000000)), ((646971/1000000),(359127/500000)), ((105147/500000),(40313/125000)), ((12969/62500),(180791/500000)), ((286091/500000),(686899/1000000)), ((351491/500000),(781557/1000000)), ((983157/1000000),1), ((390493/1000000),(425803/1000000)), ((186349/500000),(453177/1000000)), ((916331/1000000),1)]
def cutGroup12 : List Cut := [⟨7,10,true,(983157/1000000)⟩, ⟨7,11,false,(425803/1000000)⟩, ⟨8,3,false,(350443/500000)⟩, ⟨8,5,false,(359127/500000)⟩, ⟨9,4,true,(323529/500000)⟩, ⟨9,12,false,(466867/1000000)⟩, ⟨43,4,false,(716611/1000000)⟩, ⟨11,12,false,(453177/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((51671/200000),(180791/500000)), ((14647/62500),(40313/125000)), ((664623/1000000),(87813/125000)), ((41737/62500),(350443/500000)), ((68581/100000),(716611/1000000)), ((646971/1000000),(359127/500000)), ((231111/1000000),(158957/500000)), ((260829/1000000),(174789/500000)), ((286091/500000),(682241/1000000)), ((351491/500000),(729583/1000000)), ((983157/1000000),1), ((390493/1000000),(425803/1000000)), ((186349/500000),(453177/1000000)), ((960353/1000000),1)]
def cutGroup13 : List Cut := [⟨11,13,true,(960353/1000000)⟩, ⟨44,6,true,(231111/1000000)⟩, ⟨44,7,true,(260829/1000000)⟩, ⟨12,6,false,(158957/500000)⟩, ⟨12,7,false,(174789/500000)⟩, ⟨13,8,false,(682241/1000000)⟩, ⟨14,4,true,(68581/100000)⟩, ⟨14,9,false,(729583/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨14,12,false,(403499/1000000)⟩, ⟨15,8,true,(159629/250000)⟩, ⟨17,8,true,(321039/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor18.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor18 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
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
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  exact coordinate_false p hbox hs hstate84


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpppm.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpppmmpp
