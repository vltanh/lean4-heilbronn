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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyBoundsRmppmm

/-! The scalar contradiction of the AB/EF route Rmppmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmmmmp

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

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,5) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-62683725533/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((169738957/10742187500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((13855894303939/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-124375085747/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-5267397173/275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((4941616554533/69025000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-168338970889/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-564248603/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-59929679/781250000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-884400302839/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1683184665271/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((44458620743/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-3840249458781/30250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb21 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: tb13
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht13 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨389, false, (8127996693/13750000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (470939904959/687500000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨135, false, (424619/500000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨134, false, (204262140347/250000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨128, false, (1094895243797/1375000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨13, false, (256304699209/500000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨24, false, (155507116647/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93820853121/500000000000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨289, true, (5332608766999/24200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨125, true, (8700651963/25000000000)⟩, ⟨249, true, (1921209993739/5500000000000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨239, true, (8383560727/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (51323/250000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (3429549192871/11000000000000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (26831484237/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (347643047/687500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((347643047/687500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (1692805187/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((1692805187/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (8127996693/13750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((8127996693/13750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (470939904959/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((470939904959/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (25769077429/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((25769077429/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (424619/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((424619/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (82329361701/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((82329361701/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (204262140347/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((204262140347/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (243745311553/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((243745311553/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (46618961421/85937500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((46618961421/85937500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (1094895243797/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((1094895243797/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (3162963151/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((3162963151/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (415414871401/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((415414871401/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,8,9) true (10918456369/13750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((10918456369/13750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (100814019173/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((100814019173/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (354734402231/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((354734402231/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (665516673811/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((665516673811/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (155714432519/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((155714432519/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (256304699209/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((256304699209/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (424619/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((424619/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (131329135823/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((131329135823/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (13419319303/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((13419319303/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (7726310447/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((7726310447/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (155507116647/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((155507116647/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1991520581/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1991520581/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (93820853121/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-93820853121/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (1432194813/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-1432194813/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (5332608766999/24200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-5332608766999/24200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (8700651963/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-8700651963/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (1921209993739/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-1921209993739/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (1627728091/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1627728091/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,9) true (8383560727/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-8383560727/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (51323/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-51323/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (3429549192871/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-3429549192871/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (26831484237/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-26831484237/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,6,8,9⟩
def clause : Clause := [[(-1,[26, 289]), (-1,[28, 269]), (1,[29, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [[(-1,[235, 578]), (1,[257, 358]), (-1,[258, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(-1,[125, 579]), (-1,[257, 159]), (1,[259, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(-1,[135, 579]), (-1,[357, 159]), (1,[359, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 1 3 4 5 7
def clause : Clause := [[(1,[345, 17]), (-1,[457, 13]), (-1,[357, 14]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 6 3 4 7 8
def clause : Clause := [[(-1,[347, 68]), (-1,[478, 36]), (1,[378, 46]), (-1,[348, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [[(-1,[135, 68]), (-1,[158, 36]), (1,[138, 56]), (-1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (1,[167, 29]), (-1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(-1,[47, 358]), (-1,[478, 35]), (1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (1,[178, 345]), (-1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (-1,[578, 134]), (1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(-1,[357, 149]), (-1,[579, 134]), (1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 1 9 0 2 4 6
def clause : Clause := [[(1,[24, 169]), (-1,[246, 19]), (-1,[46, 129]), (-1,[26, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := earSupportTerms (9,1,0,3,4) true (3249/1600)
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,2,3,5,8⟩
def clause : Clause := [[(-1,[123, 158]), (-1,[125, 138]), (1,[128, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨8,0,3,4,7⟩
def clause : Clause := [[(-1,[38, 478]), (1,[48, 378]), (-1,[78, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [[(1,[259, 179]), (-1,[129, 579]), (-1,[279, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 8 3 4 1 9
def clause : Clause := [[(1,[134, 289]), (-1,[149, 238]), (-1,[139, 248]), (-1,[349, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.supportPent (3,8,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [[(1,[134, 89]), (-1,[149, 38]), (-1,[139, 48]), (-1,[349, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 9 3 5 1 8
def clause : Clause := [[(1,[135, 289]), (-1,[158, 239]), (-1,[138, 259]), (-1,[358, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(-1,[235, 147]), (1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (1,[134, 57]), (-1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨8,0,3,5,1⟩
def clause : Clause := [[(-1,[38, 158]), (1,[58, 138]), (-1,[18, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨8,3,4,1,7⟩
def clause : Clause := [[(-1,[348, 178]), (-1,[138, 478]), (1,[378, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨9,2,3,4,1⟩
def clause : Clause := [[(-1,[239, 149]), (1,[249, 139]), (-1,[129, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 3 5 2 1 7 9
def clause : Clause := [[(-1,[127, 359]), (-1,[179, 235]), (1,[279, 135]), (-1,[129, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨2,3,1,6,9⟩
def clause : Clause := [[(-1,[123, 269]), (1,[236, 129]), (-1,[239, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 4 3 5 7 9
def clause : Clause := [[(-1,[357, 49]), (-1,[579, 34]), (1,[379, 45]), (-1,[359, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 2 9 0 4 1 6
def clause : Clause := [[(-1,[14, 269]), (1,[146, 29]), (-1,[16, 249]), (-1,[46, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (-1,[36, 18]), (1,[38, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨6,2,3,1,8⟩
def clause : Clause := [[(1,[236, 168]), (-1,[126, 368]), (-1,[268, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(-1,[357, 89]), (-1,[579, 38]), (1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 0 9 3 5 1 8
def clause : Clause := [[(1,[135, 89]), (-1,[158, 39]), (-1,[138, 59]), (-1,[358, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(-1,[58, 269]), (-1,[589, 26]), (1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (1,[356, 29]), (-1,[56, 239]), (-1,[36, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 2 9 0 5 1 6
def clause : Clause := [[(-1,[15, 269]), (1,[156, 29]), (-1,[16, 259]), (-1,[56, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 5 7 0 3 1 8
def clause : Clause := [[(-1,[13, 578]), (1,[138, 57]), (-1,[18, 357]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 5 7 0 3 8 9
def clause : Clause := [[(-1,[38, 579]), (1,[389, 57]), (-1,[89, 357]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(1,[37]), (-1,[78]), (-1,[38]), (1,[378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨0,3,4,1,9⟩
def clause : Clause := [[(-1,[34, 19]), (-1,[13, 49]), (1,[39, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨4,0,3,1,9⟩
def clause : Clause := [[(-1,[34, 149]), (-1,[14, 349]), (1,[49, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(-1,[235, 157]), (-1,[125, 357]), (1,[257, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 0 4 3 5 1 9
def clause : Clause := [[(1,[135, 49]), (-1,[159, 34]), (-1,[139, 45]), (-1,[359, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(-1,[357, 48]), (-1,[578, 34]), (1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 0 4 3 1 7 9
def clause : Clause := [[(1,[137, 49]), (-1,[179, 34]), (-1,[379, 14]), (-1,[139, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 0 8 3 4 1 7
def clause : Clause := [[(1,[134, 78]), (-1,[147, 38]), (-1,[137, 48]), (-1,[347, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 2 1 0 3 8 9
def clause : Clause := [[(-1,[38, 129]), (-1,[389, 12]), (-1,[89, 123]), (1,[39, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 2 9 0 3 1 8
def clause : Clause := [[(-1,[13, 289]), (1,[138, 29]), (1,[18, 239]), (-1,[38, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 2 9 3 4 5 7
def clause : Clause := [[(1,[345, 279]), (-1,[457, 239]), (-1,[357, 249]), (-1,[347, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 2 9 3 4 1 7
def clause : Clause := [[(-1,[134, 279]), (-1,[147, 239]), (1,[137, 249]), (-1,[347, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 2 9 3 5 1 7
def clause : Clause := [[(1,[135, 279]), (-1,[157, 239]), (-1,[137, 259]), (-1,[357, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 3 4 0 1 7 8
def clause : Clause := [[(-1,[17, 348]), (-1,[178, 34]), (1,[78, 134]), (-1,[18, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 3 4 0 6 8 9
def clause : Clause := [[(-1,[68, 349]), (1,[689, 34]), (-1,[89, 346]), (-1,[69, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [[(-1,[14, 359]), (-1,[149, 35]), (-1,[19, 345]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 3 6 0 4 1 8
def clause : Clause := [[(-1,[14, 368]), (-1,[148, 36]), (1,[18, 346]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 3 6 0 5 8 9
def clause : Clause := [[(-1,[58, 369]), (-1,[589, 36]), (1,[89, 356]), (-1,[59, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 3 6 4 1 7 9
def clause : Clause := [[(-1,[147, 369]), (-1,[179, 346]), (-1,[479, 136]), (1,[149, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 3 7 0 6 8 9
def clause : Clause := [[(-1,[68, 379]), (1,[689, 37]), (-1,[89, 367]), (-1,[69, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 4 1 0 3 6 8
def clause : Clause := [[(-1,[36, 148]), (-1,[368, 14]), (-1,[68, 134]), (1,[38, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(-1,[356, 148]), (1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.2
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 1 0 3 4 true (38/125) (66/125) (593/1000) (3249/1600) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,4) true (593/1000) (175825471971/500000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,3,4) true (175825471971/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-175825471971/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [22, 76, 47], ⟨69, false, (291561/1000000)⟩⟩, ⟨.polynomial 1, [73, 71, 45], ⟨34, true, (373641/1000000)⟩⟩, ⟨.polynomial 2, [11, 42, 39], ⟨347, false, (301491/1000000)⟩⟩, ⟨.polynomial 3, [8, 43, 30], ⟨378, false, (282529/1000000)⟩⟩, ⟨.polynomial 4, [5, 41, 38], ⟨157, false, (177849/500000)⟩⟩, ⟨.polynomial 5, [5, 39, 36], ⟨179, false, (319663/1000000)⟩⟩, ⟨.polynomial 6, [79, 72, 77, 73, 27], ⟨18, true, (132981/1000000)⟩⟩, ⟨.polynomial 7, [83, 53, 82, 54, 29], ⟨268, true, (24311/250000)⟩⟩]
def state0 : List Endpoint := [⟨268, true, (24311/250000)⟩, ⟨18, true, (132981/1000000)⟩, ⟨179, false, (319663/1000000)⟩, ⟨157, false, (177849/500000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨347, false, (301491/1000000)⟩, ⟨34, true, (373641/1000000)⟩, ⟨69, false, (291561/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 55, 62, 59, 18], ⟨246, true, (149181/1000000)⟩⟩, ⟨.polynomial 9, [82, 48, 80, 50, 30], ⟨138, true, (259153/1000000)⟩⟩, ⟨.polynomial 10, [69, 53, 67, 55, 14], ⟨234, true, (1001/10000)⟩⟩, ⟨.polynomial 11, [9, 43, 80, 54, 8], ⟨48, true, (143943/1000000)⟩⟩, ⟨.polynomial 12, [67, 43, 66, 46, 12], ⟨247, true, (160041/1000000)⟩⟩, ⟨.polynomial 13, [58, 45, 56, 47, 10], ⟨148, true, (85029/500000)⟩⟩, ⟨.polynomial 14, [59, 45, 56, 48, 14], ⟨347, true, (67801/500000)⟩⟩, ⟨.polynomial 15, [89, 42, 81, 55, 20], ⟨57, true, (168403/1000000)⟩⟩]
def state1 : List Endpoint := [⟨57, true, (168403/1000000)⟩, ⟨347, true, (67801/500000)⟩, ⟨148, true, (85029/500000)⟩, ⟨247, true, (160041/1000000)⟩, ⟨48, true, (143943/1000000)⟩, ⟨234, true, (1001/10000)⟩, ⟨138, true, (259153/1000000)⟩, ⟨246, true, (149181/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [76, 43, 68, 56, 21], ⟨257, true, (1502/15625)⟩⟩, ⟨.polynomial 17, [70, 43, 0, 46, 12], ⟨259, true, (116127/1000000)⟩⟩, ⟨.polynomial 18, [59, 45, 58, 48, 23], ⟨157, true, (156577/1000000)⟩⟩, ⟨.polynomial 19, [60, 45, 59, 48, 14], ⟨359, true, (78807/500000)⟩⟩, ⟨.polynomial 20, [93, 53, 83, 65, 23], ⟨14, true, (21823/125000)⟩⟩, ⟨.polynomial 21, [94, 50, 84, 62, 24], ⟨15, true, (1329/12500)⟩⟩, ⟨.polynomial 22, [59, 95, 62, 1, 7, 0, 31], ⟨17, true, (23221/200000)⟩⟩, ⟨.polynomial 23, [56, 99, 72, 93, 77, 87, 36], ⟨69, true, (101561/1000000)⟩⟩]
def state2 : List Endpoint := [⟨69, true, (101561/1000000)⟩, ⟨17, true, (23221/200000)⟩, ⟨15, true, (1329/12500)⟩, ⟨14, true, (21823/125000)⟩, ⟨359, true, (78807/500000)⟩, ⟨157, true, (156577/1000000)⟩, ⟨259, true, (116127/1000000)⟩, ⟨257, true, (1502/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [9, 85, 56, 96, 67, 86, 20], ⟨46, true, (105861/1000000)⟩⟩, ⟨.polynomial 25, [66, 86, 55, 97, 64, 89, 29], ⟨56, true, (72487/500000)⟩⟩, ⟨.polynomial 26, [67, 73, 55, 84, 6, 77, 29], ⟨256, true, (51247/500000)⟩⟩, ⟨.polynomial 27, [56, 14, 60, 10, 62, 77, 28], ⟨279, true, (62443/500000)⟩⟩, ⟨.polynomial 28, [100, 74, 89, 84, 99, 75, 50], ⟨368, true, (16237/125000)⟩⟩, ⟨.polynomial 29, [93, 1, 91, 78, 6, 76, 51], ⟨167, true, (50631/500000)⟩⟩, ⟨.polynomial 30, [99, 69, 62, 104, 18, 70, 39], ⟨78, true, (9153/50000)⟩⟩, ⟨.polynomial 31, [100, 11, 62, 105, 99, 71, 40], ⟨79, true, (46417/250000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (46417/250000)⟩, ⟨78, true, (9153/50000)⟩, ⟨167, true, (50631/500000)⟩, ⟨368, true, (16237/125000)⟩, ⟨279, true, (62443/500000)⟩, ⟨256, true, (51247/500000)⟩, ⟨56, true, (72487/500000)⟩, ⟨46, true, (105861/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [66, 71, 64, 73, 18, 72, 41], ⟨178, true, (182929/1000000)⟩⟩, ⟨.polynomial 33, [67, 13, 64, 74, 66, 73, 42], ⟨179, true, (36111/200000)⟩⟩, ⟨.polynomial 34, [17, 20, 61, 89, 86, 68, 35], ⟨278, true, (83751/500000)⟩⟩, ⟨.polynomial 35, [18, 68, 61, 90, 17, 69, 36], ⟨279, true, (19859/125000)⟩⟩, ⟨.polynomial 36, [76, 22, 63, 81, 75, 70, 37], ⟨378, true, (155777/1000000)⟩⟩, ⟨.polynomial 37, [77, 70, 63, 82, 17, 71, 38], ⟨379, true, (153641/1000000)⟩⟩, ⟨.polynomial 38, [112, 72, 16, 23, 111, 75, 44], ⟨47, true, (13287/125000)⟩⟩, ⟨.polynomial 39, [28, 20, 94, 79, 98, 76, 47], ⟨257, true, (110227/1000000)⟩⟩]
def state4 : List Endpoint := [⟨257, true, (110227/1000000)⟩, ⟨47, true, (13287/125000)⟩, ⟨379, true, (153641/1000000)⟩, ⟨378, true, (155777/1000000)⟩, ⟨279, true, (19859/125000)⟩, ⟨278, true, (83751/500000)⟩, ⟨179, true, (36111/200000)⟩, ⟨178, true, (182929/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [31, 103, 15, 89, 116, 73, 65], ⟨169, true, (111499/1000000)⟩⟩, ⟨.polynomial 41, [82, 102, 19, 12, 114, 69, 62], ⟨168, true, (163753/1000000)⟩⟩, ⟨.polynomial 42, [118, 103, 34], ⟨28, true, (70811/250000)⟩⟩, ⟨.polynomial 43, [119, 19, 90], ⟨29, true, (287561/1000000)⟩⟩, ⟨.polynomial 44, [116, 19, 88], ⟨34, true, (193251/500000)⟩⟩, ⟨.polynomial 45, [117, 106, 16], ⟨38, true, (39487/125000)⟩⟩, ⟨.polynomial 46, [7, 14, 77], ⟨49, true, (96241/250000)⟩⟩, ⟨.polynomial 47, [31, 16, 74], ⟨58, true, (444463/1000000)⟩⟩]
def state5 : List Endpoint := [⟨58, true, (444463/1000000)⟩, ⟨49, true, (96241/250000)⟩, ⟨38, true, (39487/125000)⟩, ⟨34, true, (193251/500000)⟩, ⟨29, true, (287561/1000000)⟩, ⟨28, true, (70811/250000)⟩, ⟨168, true, (163753/1000000)⟩, ⟨169, true, (111499/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨58, true, (444463/1000000)⟩, ⟨49, true, (96241/250000)⟩, ⟨38, true, (39487/125000)⟩, ⟨34, true, (193251/500000)⟩, ⟨29, true, (287561/1000000)⟩, ⟨28, true, (70811/250000)⟩, ⟨168, true, (163753/1000000)⟩, ⟨169, true, (111499/1000000)⟩, ⟨257, true, (110227/1000000)⟩, ⟨47, true, (13287/125000)⟩, ⟨379, true, (153641/1000000)⟩, ⟨378, true, (155777/1000000)⟩, ⟨279, true, (19859/125000)⟩, ⟨278, true, (83751/500000)⟩, ⟨179, true, (36111/200000)⟩, ⟨178, true, (182929/1000000)⟩, ⟨167, true, (50631/500000)⟩, ⟨256, true, (51247/500000)⟩, ⟨56, true, (72487/500000)⟩, ⟨46, true, (105861/1000000)⟩, ⟨17, true, (23221/200000)⟩, ⟨15, true, (1329/12500)⟩, ⟨14, true, (21823/125000)⟩, ⟨359, true, (78807/500000)⟩, ⟨157, true, (156577/1000000)⟩, ⟨259, true, (116127/1000000)⟩, ⟨57, true, (168403/1000000)⟩, ⟨347, true, (67801/500000)⟩, ⟨148, true, (85029/500000)⟩, ⟨247, true, (160041/1000000)⟩, ⟨48, true, (143943/1000000)⟩, ⟨234, true, (1001/10000)⟩, ⟨138, true, (259153/1000000)⟩, ⟨246, true, (149181/1000000)⟩, ⟨18, true, (132981/1000000)⟩, ⟨179, false, (319663/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨389, false, (8127996693/13750000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨128, false, (1094895243797/1375000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨13, false, (256304699209/500000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨24, false, (155507116647/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨239, true, (8383560727/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (51323/250000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (26831484237/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 44, 47, 48, 49, 50, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 82, 83, 84, 85, 86, 88, 89, 91, 93, 95, 96, 99, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 120, 121, 122, 124, 125] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [29, 12, 63], ⟨249, true, (411913/1000000)⟩⟩, ⟨.polynomial 49, [9, 14, 62], ⟨258, true, (370729/1000000)⟩⟩, ⟨.polynomial 50, [78, 77, 18], ⟨127, true, (143631/500000)⟩⟩, ⟨.polynomial 51, [79, 77, 10], ⟨129, true, (297499/1000000)⟩⟩, ⟨.polynomial 52, [31, 74, 72], ⟨345, true, (160801/500000)⟩⟩, ⟨.polynomial 53, [32, 15, 68], ⟨349, true, (382243/1000000)⟩⟩, ⟨.polynomial 54, [76, 17, 67], ⟨358, true, (341777/1000000)⟩⟩, ⟨.polynomial 55, [75, 72, 31], ⟨145, true, (342577/1000000)⟩⟩]
def state6 : List Endpoint := [⟨145, true, (342577/1000000)⟩, ⟨358, true, (341777/1000000)⟩, ⟨349, true, (382243/1000000)⟩, ⟨345, true, (160801/500000)⟩, ⟨129, true, (297499/1000000)⟩, ⟨127, true, (143631/500000)⟩, ⟨258, true, (370729/1000000)⟩, ⟨249, true, (411913/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [73, 71, 22], ⟨149, true, (73311/200000)⟩⟩, ⟨.polynomial 57, [33, 70, 24], ⟨158, true, (216253/500000)⟩⟩, ⟨.polynomial 58, [2], ⟨134, false, (657423/1000000)⟩⟩, ⟨.polynomial 59, [6], ⟨135, false, (339199/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, true⟩, [71, 45, 31, 102, 16, 13], ⟨69, true, (21299/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [72, 46, 32, 103, 97, 9, 4], ⟨169, true, (84351/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,8, false⟩, [72, 31, 32, 104, 19, 12], ⟨268, true, (102747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [73, 32, 33, 105, 17, 94, 8], ⟨368, true, (167391/1000000)⟩⟩]
def state7 : List Endpoint := [⟨368, true, (167391/1000000)⟩, ⟨268, true, (102747/1000000)⟩, ⟨169, true, (84351/500000)⟩, ⟨69, true, (21299/200000)⟩, ⟨135, false, (339199/500000)⟩, ⟨134, false, (657423/1000000)⟩, ⟨158, true, (216253/500000)⟩, ⟨149, true, (73311/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 1, 99, 106, 36, 13, 31], ⟨167, true, (157337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,5, false⟩, [73, 91, 4, 107, 75, 103], ⟨56, false, (71851/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [74, 92, 5, 108, 21, 49, 12], ⟨346, true, (105409/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 93, 6, 109, 108, 101, 42], ⟨356, true, (48411/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [74, 89, 105, 107, 50, 92, 48], ⟨468, true, (58111/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [75, 90, 106, 108, 21, 14, 11], ⟨568, true, (376867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [75, 6, 105, 109, 43, 93, 12], ⟨156, true, (226167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,8, false⟩, [76, 7, 106, 110, 73, 64], ⟨568, false, (618537/1000000)⟩⟩]
def state8 : List Endpoint := [⟨568, false, (618537/1000000)⟩, ⟨156, true, (226167/1000000)⟩, ⟨568, true, (376867/1000000)⟩, ⟨468, true, (58111/500000)⟩, ⟨356, true, (48411/200000)⟩, ⟨346, true, (105409/500000)⟩, ⟨56, false, (71851/200000)⟩, ⟨167, true, (157337/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 8,9, true⟩, [77, 8, 107, 111, 73, 64], ⟨689, false, (315159/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [77, 93, 51, 34, 113, 14, 13], ⟨137, false, (539303/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [78, 94, 52, 35, 28, 98, 19], ⟨378, true, (81941/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [71, 13, 101, 103, 104, 26], ⟨246, true, (159913/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [71, 96, 98, 55, 116, 50, 49], ⟨17, true, (30457/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [72, 97, 99, 56, 107, 28, 54], ⟨279, true, (45597/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [72, 93, 40, 57, 110, 2, 104], ⟨267, true, (1697/15625)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [72, 92, 4, 101, 120, 31], ⟨57, true, (9737/50000)⟩⟩]
def state9 : List Endpoint := [⟨57, true, (9737/50000)⟩, ⟨267, true, (1697/15625)⟩, ⟨279, true, (45597/250000)⟩, ⟨17, true, (30457/200000)⟩, ⟨246, true, (159913/1000000)⟩, ⟨378, true, (81941/500000)⟩, ⟨137, false, (539303/1000000)⟩, ⟨689, false, (315159/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨57, true, (9737/50000)⟩, ⟨267, true, (1697/15625)⟩, ⟨279, true, (45597/250000)⟩, ⟨17, true, (30457/200000)⟩, ⟨378, true, (81941/500000)⟩, ⟨137, false, (539303/1000000)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨156, true, (226167/1000000)⟩, ⟨568, true, (376867/1000000)⟩, ⟨468, true, (58111/500000)⟩, ⟨356, true, (48411/200000)⟩, ⟨346, true, (105409/500000)⟩, ⟨56, false, (71851/200000)⟩, ⟨167, true, (157337/1000000)⟩, ⟨368, true, (167391/1000000)⟩, ⟨169, true, (84351/500000)⟩, ⟨135, false, (339199/500000)⟩, ⟨134, false, (657423/1000000)⟩, ⟨158, true, (216253/500000)⟩, ⟨149, true, (73311/200000)⟩, ⟨358, true, (341777/1000000)⟩, ⟨349, true, (382243/1000000)⟩, ⟨249, true, (411913/1000000)⟩, ⟨58, true, (444463/1000000)⟩, ⟨168, true, (163753/1000000)⟩, ⟨379, true, (153641/1000000)⟩, ⟨179, true, (36111/200000)⟩, ⟨178, true, (182929/1000000)⟩, ⟨256, true, (51247/500000)⟩, ⟨46, true, (105861/1000000)⟩, ⟨15, true, (1329/12500)⟩, ⟨359, true, (78807/500000)⟩, ⟨148, true, (85029/500000)⟩, ⟨48, true, (143943/1000000)⟩, ⟨234, true, (1001/10000)⟩, ⟨138, true, (259153/1000000)⟩, ⟨18, true, (132981/1000000)⟩, ⟨179, false, (319663/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨128, false, (1094895243797/1375000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨24, false, (155507116647/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (26831484237/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 25, 26, 31, 32, 38, 42, 46, 47, 49, 51, 53, 55, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 111, 112, 113, 115, 116, 117, 119, 120, 121, 122, 123] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [43, 62, 4, 71, 45, 73], ⟨347, false, (17219/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [44, 63, 5, 72, 73, 20], ⟨157, true, (187047/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,6, false⟩, [45, 64, 6, 73, 13, 11], ⟨567, true, (30713/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [45, 1, 69, 72, 37, 27, 40], ⟨78, true, (95121/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [46, 2, 70, 73, 77, 25, 40], ⟨378, true, (41059/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [47, 3, 71, 74, 15, 14, 30], ⟨678, true, (16913/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [47, 33, 70, 72, 83, 29], ⟨247, true, (34311/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [48, 34, 71, 73, 81, 29], ⟨347, true, (15459/100000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (15459/100000)⟩, ⟨247, true, (34311/200000)⟩, ⟨678, true, (16913/100000)⟩, ⟨378, true, (41059/250000)⟩, ⟨78, true, (95121/500000)⟩, ⟨567, true, (30713/250000)⟩, ⟨157, true, (187047/1000000)⟩, ⟨347, false, (17219/62500)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [49, 35, 72, 74, 50, 71], ⟨157, false, (325339/1000000)⟩⟩, ⟨.polynomial 60, [29, 53], ⟨139, true, (123831/500000)⟩⟩, ⟨.polynomial 1, [94, 40, 22], ⟨34, true, (409679/1000000)⟩⟩, ⟨.polynomial 61, [95, 92, 26], ⟨38, true, (353391/1000000)⟩⟩, ⟨.polynomial 62, [12, 8, 74], ⟨58, true, (238991/500000)⟩⟩, ⟨.polynomial 63, [6, 15, 77], ⟨249, true, (446943/1000000)⟩⟩, ⟨.polynomial 64, [43, 90, 22], ⟨125, true, (421661/1000000)⟩⟩, ⟨.polynomial 65, [91, 16, 29], ⟨127, true, (71789/200000)⟩⟩]
def state11 : List Endpoint := [⟨127, true, (71789/200000)⟩, ⟨125, true, (421661/1000000)⟩, ⟨249, true, (446943/1000000)⟩, ⟨58, true, (238991/500000)⟩, ⟨38, true, (353391/1000000)⟩, ⟨34, true, (409679/1000000)⟩, ⟨139, true, (123831/500000)⟩, ⟨157, false, (325339/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [92, 91, 32], ⟨129, true, (177351/500000)⟩⟩, ⟨.polynomial 2, [9, 88, 86], ⟨345, true, (34059/100000)⟩⟩, ⟨.polynomial 67, [10, 44, 82], ⟨349, true, (401231/1000000)⟩⟩, ⟨.polynomial 3, [90, 14, 81], ⟨358, true, (87559/250000)⟩⟩, ⟨.polynomial 4, [89, 86, 18], ⟨145, true, (373047/1000000)⟩⟩, ⟨.polynomial 68, [19, 83, 49], ⟨158, true, (7234/15625)⟩⟩, ⟨.polynomial 69, [19, 84, 16], ⟨568, true, (192491/500000)⟩⟩, ⟨.polynomial 9, [108, 3, 11, 95, 79], ⟨138, true, (20451/62500)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (20451/62500)⟩, ⟨568, true, (192491/500000)⟩, ⟨158, true, (7234/15625)⟩, ⟨145, true, (373047/1000000)⟩, ⟨358, true, (87559/250000)⟩, ⟨349, true, (401231/1000000)⟩, ⟨345, true, (34059/100000)⟩, ⟨129, true, (177351/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [59, 96, 104, 6, 42], ⟨235, true, (27771/125000)⟩⟩, ⟨.polynomial 71, [0, 98, 103, 7, 68], ⟨234, true, (111703/1000000)⟩⟩, ⟨.polynomial 72, [0, 16, 106, 7, 44], ⟨239, true, (53089/250000)⟩⟩, ⟨.polynomial 73, [1, 60, 104, 100, 45], ⟨248, true, (51289/500000)⟩⟩, ⟨.polynomial 12, [105, 92, 14, 94, 69], ⟨247, true, (177997/1000000)⟩⟩, ⟨.polynomial 13, [103, 94, 102, 95, 28], ⟨148, true, (186099/1000000)⟩⟩, ⟨.polynomial 14, [104, 94, 11, 96, 71], ⟨347, true, (79041/500000)⟩⟩, ⟨.polynomial 74, [117, 94, 62, 63, 48], ⟨59, true, (49133/500000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (49133/500000)⟩, ⟨347, true, (79041/500000)⟩, ⟨148, true, (186099/1000000)⟩, ⟨247, true, (177997/1000000)⟩, ⟨248, true, (51289/500000)⟩, ⟨239, true, (53089/250000)⟩, ⟨234, true, (111703/1000000)⟩, ⟨235, true, (27771/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨59, true, (49133/500000)⟩, ⟨347, true, (79041/500000)⟩, ⟨148, true, (186099/1000000)⟩, ⟨247, true, (177997/1000000)⟩, ⟨248, true, (51289/500000)⟩, ⟨239, true, (53089/250000)⟩, ⟨234, true, (111703/1000000)⟩, ⟨235, true, (27771/125000)⟩, ⟨138, true, (20451/62500)⟩, ⟨568, true, (192491/500000)⟩, ⟨158, true, (7234/15625)⟩, ⟨145, true, (373047/1000000)⟩, ⟨358, true, (87559/250000)⟩, ⟨349, true, (401231/1000000)⟩, ⟨345, true, (34059/100000)⟩, ⟨129, true, (177351/500000)⟩, ⟨127, true, (71789/200000)⟩, ⟨125, true, (421661/1000000)⟩, ⟨249, true, (446943/1000000)⟩, ⟨58, true, (238991/500000)⟩, ⟨38, true, (353391/1000000)⟩, ⟨34, true, (409679/1000000)⟩, ⟨157, false, (325339/1000000)⟩, ⟨78, true, (95121/500000)⟩, ⟨347, false, (17219/62500)⟩, ⟨279, true, (45597/250000)⟩, ⟨17, true, (30457/200000)⟩, ⟨137, false, (539303/1000000)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨56, false, (71851/200000)⟩, ⟨135, false, (339199/500000)⟩, ⟨134, false, (657423/1000000)⟩, ⟨149, true, (73311/200000)⟩, ⟨256, true, (51247/500000)⟩, ⟨46, true, (105861/1000000)⟩, ⟨15, true, (1329/12500)⟩, ⟨179, false, (319663/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨128, false, (1094895243797/1375000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨24, false, (155507116647/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (26831484237/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 28, 31, 34, 35, 37, 38, 39, 45, 49, 50, 52, 61, 62, 63, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 15, [84, 60, 19, 69, 42], ⟨57, true, (100697/500000)⟩⟩, ⟨.polynomial 18, [71, 61, 70, 11, 43], ⟨157, true, (38619/200000)⟩⟩, ⟨.polynomial 19, [72, 61, 71, 63, 24], ⟨359, true, (86161/500000)⟩⟩, ⟨.polynomial 75, [86, 14, 39, 75, 34], ⟨14, true, (112623/500000)⟩⟩, ⟨.polynomial 76, [87, 14, 40, 12, 35], ⟨18, true, (120843/500000)⟩⟩, ⟨.polynomial 77, [1, 66, 85, 16, 45], ⟨15, true, (27509/250000)⟩⟩, ⟨.polynomial 78, [84, 39, 21, 78, 53], ⟨139, true, (318753/1000000)⟩⟩, ⟨.polynomial 79, [85, 17, 24, 15, 38], ⟨128, true, (393787/1000000)⟩⟩]
def state14 : List Endpoint := [⟨128, true, (393787/1000000)⟩, ⟨139, true, (318753/1000000)⟩, ⟨15, true, (27509/250000)⟩, ⟨18, true, (120843/500000)⟩, ⟨14, true, (112623/500000)⟩, ⟨359, true, (86161/500000)⟩, ⟨157, true, (38619/200000)⟩, ⟨57, true, (100697/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [28, 71, 31, 79, 46], ⟨48, true, (178947/1000000)⟩⟩, ⟨.polynomial 81, [24, 68, 34, 70, 46], ⟨259, true, (4883/31250)⟩⟩, ⟨.polynomial 82, [24, 91, 21, 92, 80, 45, 42], ⟨56, true, (91523/500000)⟩⟩, ⟨.polynomial 83, [25, 90, 77, 93, 82, 0, 53], ⟨46, true, (61199/500000)⟩⟩, ⟨.polynomial 84, [45, 94, 5, 0, 25, 93, 44], ⟨69, true, (167957/1000000)⟩⟩, ⟨.polynomial 25, [83, 92, 23, 95, 25, 94, 43], ⟨138, true, (171247/500000)⟩⟩, ⟨.polynomial 85, [28, 88, 25, 91, 86, 48, 45], ⟨246, true, (5221/31250)⟩⟩, ⟨.polynomial 86, [25, 92, 1, 49, 27, 89, 46], ⟨268, true, (81613/500000)⟩⟩]
def state15 : List Endpoint := [⟨268, true, (81613/500000)⟩, ⟨246, true, (5221/31250)⟩, ⟨138, true, (171247/500000)⟩, ⟨69, true, (167957/1000000)⟩, ⟨46, true, (61199/500000)⟩, ⟨56, true, (91523/500000)⟩, ⟨259, true, (4883/31250)⟩, ⟨48, true, (178947/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 87, [27, 89, 77, 1, 81, 90, 56], ⟨256, true, (116441/1000000)⟩⟩, ⟨.polynomial 88, [50, 93, 10, 21, 30, 9, 49], ⟨289, true, (2137/6250)⟩⟩, ⟨.polynomial 89, [39, 91, 6, 23, 100, 36, 73], ⟨346, true, (55311/250000)⟩⟩, ⟨.polynomial 28, [101, 1, 98, 24, 39, 92, 74], ⟨368, true, (88379/500000)⟩⟩, ⟨.polynomial 32, [84, 32, 83, 90, 22, 89, 63], ⟨178, true, (199579/1000000)⟩⟩, ⟨.polynomial 33, [85, 18, 83, 91, 54, 90, 64], ⟨179, true, (3126/15625)⟩⟩, ⟨.polynomial 36, [91, 24, 82, 94, 34, 86, 63], ⟨378, true, (170761/1000000)⟩⟩, ⟨.polynomial 37, [92, 56, 82, 95, 20, 87, 64], ⟨379, true, (85599/500000)⟩⟩]
def state16 : List Endpoint := [⟨379, true, (85599/500000)⟩, ⟨378, true, (170761/1000000)⟩, ⟨179, true, (3126/15625)⟩, ⟨178, true, (199579/1000000)⟩, ⟨368, true, (88379/500000)⟩, ⟨346, true, (55311/250000)⟩, ⟨289, true, (2137/6250)⟩, ⟨256, true, (116441/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 38, [108, 88, 18, 25, 107, 91, 55], ⟨47, true, (137453/1000000)⟩⟩, ⟨.polynomial 90, [109, 88, 37, 0, 45, 92, 75], ⟨347, true, (162319/1000000)⟩⟩, ⟨.polynomial 41, [96, 105, 20, 6, 109, 35, 80], ⟨168, true, (51303/250000)⟩⟩, ⟨.polynomial 91, [111, 6, 21, 4, 110, 87, 58], ⟨78, true, (27977/125000)⟩⟩, ⟨.polynomial 92, [35, 6, 45, 4, 106, 87, 59], ⟨279, true, (8407/40000)⟩⟩, ⟨.polynomial 44, [111, 17, 10], ⟨34, true, (218321/500000)⟩⟩, ⟨.polynomial 45, [112, 109, 10], ⟨38, true, (181379/500000)⟩⟩, ⟨.polynomial 47, [30, 3, 91], ⟨58, true, (51821/100000)⟩⟩]
def state17 : List Endpoint := [⟨58, true, (51821/100000)⟩, ⟨38, true, (181379/500000)⟩, ⟨34, true, (218321/500000)⟩, ⟨279, true, (8407/40000)⟩, ⟨78, true, (27977/125000)⟩, ⟨168, true, (51303/250000)⟩, ⟨347, true, (162319/1000000)⟩, ⟨47, true, (137453/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [35, 3, 94], ⟨249, true, (120293/250000)⟩⟩, ⟨.polynomial 93, [107, 17, 6], ⟨128, true, (230719/500000)⟩⟩, ⟨.polynomial 52, [8, 103, 101], ⟨345, true, (348319/1000000)⟩⟩, ⟨.polynomial 53, [9, 11, 97], ⟨349, true, (426517/1000000)⟩⟩, ⟨.polynomial 54, [105, 13, 96], ⟨358, true, (356761/1000000)⟩⟩, ⟨.polynomial 55, [104, 101, 35], ⟨145, true, (75819/200000)⟩⟩, ⟨.polynomial 56, [102, 100, 16], ⟨149, true, (24129/62500)⟩⟩, ⟨.polynomial 57, [37, 99, 18], ⟨158, true, (242837/500000)⟩⟩]
def state18 : List Endpoint := [⟨158, true, (242837/500000)⟩, ⟨149, true, (24129/62500)⟩, ⟨145, true, (75819/200000)⟩, ⟨358, true, (356761/1000000)⟩, ⟨349, true, (426517/1000000)⟩, ⟨345, true, (348319/1000000)⟩, ⟨128, true, (230719/500000)⟩, ⟨249, true, (120293/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨158, true, (242837/500000)⟩, ⟨149, true, (24129/62500)⟩, ⟨145, true, (75819/200000)⟩, ⟨358, true, (356761/1000000)⟩, ⟨349, true, (426517/1000000)⟩, ⟨345, true, (348319/1000000)⟩, ⟨128, true, (230719/500000)⟩, ⟨249, true, (120293/250000)⟩, ⟨58, true, (51821/100000)⟩, ⟨38, true, (181379/500000)⟩, ⟨34, true, (218321/500000)⟩, ⟨347, true, (162319/1000000)⟩, ⟨47, true, (137453/1000000)⟩, ⟨379, true, (85599/500000)⟩, ⟨179, true, (3126/15625)⟩, ⟨178, true, (199579/1000000)⟩, ⟨256, true, (116441/1000000)⟩, ⟨268, true, (81613/500000)⟩, ⟨246, true, (5221/31250)⟩, ⟨69, true, (167957/1000000)⟩, ⟨46, true, (61199/500000)⟩, ⟨56, true, (91523/500000)⟩, ⟨259, true, (4883/31250)⟩, ⟨48, true, (178947/1000000)⟩, ⟨139, true, (318753/1000000)⟩, ⟨15, true, (27509/250000)⟩, ⟨18, true, (120843/500000)⟩, ⟨14, true, (112623/500000)⟩, ⟨359, true, (86161/500000)⟩, ⟨57, true, (100697/500000)⟩, ⟨59, true, (49133/500000)⟩, ⟨148, true, (186099/1000000)⟩, ⟨239, true, (53089/250000)⟩, ⟨234, true, (111703/1000000)⟩, ⟨235, true, (27771/125000)⟩, ⟨129, true, (177351/500000)⟩, ⟨127, true, (71789/200000)⟩, ⟨347, false, (17219/62500)⟩, ⟨17, true, (30457/200000)⟩, ⟨137, false, (539303/1000000)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨179, false, (319663/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨128, false, (1094895243797/1375000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨24, false, (155507116647/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (26831484237/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 18, 19, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 39, 40, 42, 45, 46, 47, 55, 56, 64, 66, 67, 68, 69, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 94, [43, 39], ⟨138, false, (298769/500000)⟩⟩, ⟨.polynomial 58, [3], ⟨134, false, (124181/200000)⟩⟩, ⟨.polynomial 59, [7], ⟨135, false, (651681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [66, 21, 23, 93, 88, 38, 4], ⟨169, true, (188311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [66, 20, 25, 94, 13, 85, 7], ⟨368, true, (183503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 22, 89, 95, 32, 85, 36], ⟨146, true, (51201/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [67, 23, 90, 96, 44, 42, 21], ⟨167, true, (49071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,5, false⟩, [67, 85, 26, 97, 69, 37], ⟨56, false, (35823/100000)⟩⟩]
def state19 : List Endpoint := [⟨56, false, (35823/100000)⟩, ⟨167, true, (49071/250000)⟩, ⟨146, true, (51201/200000)⟩, ⟨368, true, (183503/1000000)⟩, ⟨169, true, (188311/1000000)⟩, ⟨135, false, (651681/1000000)⟩, ⟨134, false, (124181/200000)⟩, ⟨138, false, (298769/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [68, 86, 27, 98, 18, 41, 12], ⟨346, true, (3692/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [69, 87, 28, 99, 98, 43, 37], ⟨356, true, (260797/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [68, 5, 94, 97, 35, 85, 10], ⟨156, true, (47479/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [68, 83, 40, 23, 20, 87, 14], ⟨378, true, (46293/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [60, 84, 86, 23, 44, 19, 34], ⟨279, true, (228943/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,1, true⟩, [60, 78, 1, 87, 101, 38, 39], ⟨17, true, (33941/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [61, 79, 2, 88, 96, 30, 31], ⟨267, true, (116203/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,1, false⟩, [62, 80, 3, 89, 12, 14], ⟨137, false, (25579/50000)⟩⟩]
def state20 : List Endpoint := [⟨137, false, (25579/50000)⟩, ⟨267, true, (116203/1000000)⟩, ⟨17, true, (33941/200000)⟩, ⟨279, true, (228943/1000000)⟩, ⟨378, true, (46293/250000)⟩, ⟨156, true, (47479/200000)⟩, ⟨356, true, (260797/1000000)⟩, ⟨346, true, (3692/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [63, 81, 4, 90, 91, 16], ⟨157, true, (197601/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [63, 0, 86, 89, 40, 25, 43], ⟨78, true, (247963/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [63, 32, 85, 87, 98, 25], ⟨247, true, (184293/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [64, 33, 86, 88, 96, 23], ⟨347, true, (162733/1000000)⟩⟩, ⟨.polynomial 1, [107, 40, 11], ⟨34, true, (225843/500000)⟩⟩, ⟨.polynomial 95, [108, 42, 11], ⟨35, true, (536843/1000000)⟩⟩, ⟨.polynomial 61, [109, 106, 17], ⟨38, true, (369503/1000000)⟩⟩, ⟨.polynomial 63, [4, 10, 90], ⟨249, true, (126559/250000)⟩⟩]
def state21 : List Endpoint := [⟨249, true, (126559/250000)⟩, ⟨38, true, (369503/1000000)⟩, ⟨35, true, (536843/1000000)⟩, ⟨34, true, (225843/500000)⟩, ⟨347, true, (162733/1000000)⟩, ⟨247, true, (184293/1000000)⟩, ⟨78, true, (247963/1000000)⟩, ⟨157, true, (197601/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨249, true, (126559/250000)⟩, ⟨38, true, (369503/1000000)⟩, ⟨35, true, (536843/1000000)⟩, ⟨34, true, (225843/500000)⟩, ⟨347, true, (162733/1000000)⟩, ⟨78, true, (247963/1000000)⟩, ⟨157, true, (197601/1000000)⟩, ⟨137, false, (25579/50000)⟩, ⟨267, true, (116203/1000000)⟩, ⟨17, true, (33941/200000)⟩, ⟨279, true, (228943/1000000)⟩, ⟨378, true, (46293/250000)⟩, ⟨156, true, (47479/200000)⟩, ⟨356, true, (260797/1000000)⟩, ⟨56, false, (35823/100000)⟩, ⟨167, true, (49071/250000)⟩, ⟨146, true, (51201/200000)⟩, ⟨169, true, (188311/1000000)⟩, ⟨135, false, (651681/1000000)⟩, ⟨134, false, (124181/200000)⟩, ⟨138, false, (298769/500000)⟩, ⟨149, true, (24129/62500)⟩, ⟨128, true, (230719/500000)⟩, ⟨379, true, (85599/500000)⟩, ⟨178, true, (199579/1000000)⟩, ⟨256, true, (116441/1000000)⟩, ⟨46, true, (61199/500000)⟩, ⟨139, true, (318753/1000000)⟩, ⟨15, true, (27509/250000)⟩, ⟨359, true, (86161/500000)⟩, ⟨148, true, (186099/1000000)⟩, ⟨234, true, (111703/1000000)⟩, ⟨347, false, (17219/62500)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨179, false, (319663/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨128, false, (1094895243797/1375000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨24, false, (155507116647/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 25, 30, 37, 39, 40, 44, 48, 49, 52, 55, 57, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [25, 71, 12], ⟨125, true, (111709/250000)⟩⟩, ⟨.polynomial 65, [72, 9, 16], ⟨127, true, (405487/1000000)⟩⟩, ⟨.polynomial 66, [73, 72, 19], ⟨129, true, (374311/1000000)⟩⟩, ⟨.polynomial 2, [7, 69, 67], ⟨345, true, (348733/1000000)⟩⟩, ⟨.polynomial 67, [8, 27, 63], ⟨349, true, (426931/1000000)⟩⟩, ⟨.polynomial 3, [71, 16, 62], ⟨358, true, (92793/250000)⟩⟩, ⟨.polynomial 4, [70, 67, 12], ⟨145, true, (383601/1000000)⟩⟩, ⟨.polynomial 68, [13, 64, 31], ⟨158, true, (24509/50000)⟩⟩]
def state22 : List Endpoint := [⟨158, true, (24509/50000)⟩, ⟨145, true, (383601/1000000)⟩, ⟨358, true, (92793/250000)⟩, ⟨349, true, (426931/1000000)⟩, ⟨345, true, (348733/1000000)⟩, ⟨129, true, (374311/1000000)⟩, ⟨127, true, (405487/1000000)⟩, ⟨125, true, (111709/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 9, [88, 2, 9, 75, 60], ⟨138, true, (343767/1000000)⟩⟩, ⟨.polynomial 70, [40, 76, 84, 5, 28], ⟨235, true, (248421/1000000)⟩⟩, ⟨.polynomial 71, [0, 78, 83, 6, 50], ⟨234, true, (118531/1000000)⟩⟩, ⟨.polynomial 72, [0, 38, 86, 6, 30], ⟨239, true, (15793/62500)⟩⟩, ⟨.polynomial 96, [87, 6, 85, 79, 32], ⟨235, true, (50531/200000)⟩⟩, ⟨.polynomial 73, [2, 43, 85, 81, 32], ⟨248, true, (113543/1000000)⟩⟩, ⟨.polynomial 14, [83, 73, 9, 75, 52], ⟨347, true, (162809/1000000)⟩⟩, ⟨.polynomial 18, [82, 72, 81, 7, 55], ⟨157, true, (39699/200000)⟩⟩]
def state23 : List Endpoint := [⟨157, true, (39699/200000)⟩, ⟨347, true, (162809/1000000)⟩, ⟨248, true, (113543/1000000)⟩, ⟨235, true, (50531/200000)⟩, ⟨239, true, (15793/62500)⟩, ⟨234, true, (118531/1000000)⟩, ⟨235, true, (248421/1000000)⟩, ⟨138, true, (343767/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 75, [96, 9, 44, 85, 34], ⟨14, true, (60403/250000)⟩⟩, ⟨.polynomial 76, [97, 9, 45, 8, 35], ⟨18, true, (133951/500000)⟩⟩, ⟨.polynomial 77, [1, 76, 95, 11, 56], ⟨15, true, (114987/1000000)⟩⟩, ⟨.polynomial 78, [94, 40, 16, 88, 64], ⟨139, true, (336121/1000000)⟩⟩, ⟨.polynomial 80, [21, 80, 25, 88, 56], ⟨48, true, (203251/1000000)⟩⟩, ⟨.polynomial 81, [18, 77, 31, 79, 56], ⟨259, true, (35101/200000)⟩⟩, ⟨.polynomial 82, [18, 100, 15, 101, 89, 48, 41], ⟨56, true, (210191/1000000)⟩⟩, ⟨.polynomial 83, [19, 99, 86, 102, 91, 0, 63], ⟨46, true, (64701/500000)⟩⟩]
def state24 : List Endpoint := [⟨46, true, (64701/500000)⟩, ⟨56, true, (210191/1000000)⟩, ⟨259, true, (35101/200000)⟩, ⟨48, true, (203251/1000000)⟩, ⟨139, true, (336121/1000000)⟩, ⟨15, true, (114987/1000000)⟩, ⟨18, true, (133951/500000)⟩, ⟨14, true, (60403/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 84, [45, 103, 4, 0, 19, 102, 43], ⟨69, true, (95911/500000)⟩⟩, ⟨.polynomial 25, [92, 101, 17, 104, 19, 103, 39], ⟨138, true, (88993/250000)⟩⟩, ⟨.polynomial 25, [93, 102, 18, 105, 20, 104, 46], ⟨56, true, (6669/31250)⟩⟩, ⟨.polynomial 97, [48, 28, 7, 6, 22, 9, 46], ⟨89, true, (32749/62500)⟩⟩, ⟨.polynomial 85, [24, 99, 21, 102, 97, 53, 46], ⟨246, true, (93199/500000)⟩⟩, ⟨.polynomial 86, [21, 103, 3, 54, 23, 100, 47], ⟨268, true, (93263/500000)⟩⟩, ⟨.polynomial 87, [23, 100, 88, 1, 92, 101, 68], ⟨256, true, (7621/62500)⟩⟩, ⟨.polynomial 88, [52, 104, 11, 17, 26, 53, 50], ⟨289, true, (109143/250000)⟩⟩]
def state25 : List Endpoint := [⟨289, true, (109143/250000)⟩, ⟨256, true, (7621/62500)⟩, ⟨268, true, (93263/500000)⟩, ⟨246, true, (93199/500000)⟩, ⟨89, true, (32749/62500)⟩, ⟨56, true, (6669/31250)⟩, ⟨138, true, (88993/250000)⟩, ⟨69, true, (95911/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 89, [35, 102, 8, 20, 111, 32, 85], ⟨346, true, (127507/500000)⟩⟩, ⟨.polynomial 28, [112, 1, 109, 21, 34, 103, 86], ⟨368, true, (206183/1000000)⟩⟩, ⟨.polynomial 98, [26, 22, 8, 12, 28, 31, 52], ⟨289, true, (249563/500000)⟩⟩, ⟨.polynomial 32, [96, 29, 95, 102, 65, 101, 76], ⟨178, true, (203573/1000000)⟩⟩, ⟨.polynomial 33, [97, 65, 95, 103, 57, 102, 77], ⟨179, true, (101893/500000)⟩⟩, ⟨.polynomial 37, [103, 58, 93, 106, 66, 98, 76], ⟨379, true, (174547/1000000)⟩⟩, ⟨.polynomial 38, [40, 99, 19, 23, 118, 102, 56], ⟨47, true, (72577/500000)⟩⟩, ⟨.polynomial 90, [41, 99, 33, 0, 40, 103, 87], ⟨347, true, (85657/500000)⟩⟩]
def state26 : List Endpoint := [⟨347, true, (85657/500000)⟩, ⟨47, true, (72577/500000)⟩, ⟨379, true, (174547/1000000)⟩, ⟨179, true, (101893/500000)⟩, ⟨178, true, (203573/1000000)⟩, ⟨289, true, (249563/500000)⟩, ⟨368, true, (206183/1000000)⟩, ⟨346, true, (127507/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨347, true, (85657/500000)⟩, ⟨47, true, (72577/500000)⟩, ⟨379, true, (174547/1000000)⟩, ⟨179, true, (101893/500000)⟩, ⟨178, true, (203573/1000000)⟩, ⟨289, true, (249563/500000)⟩, ⟨368, true, (206183/1000000)⟩, ⟨346, true, (127507/500000)⟩, ⟨256, true, (7621/62500)⟩, ⟨268, true, (93263/500000)⟩, ⟨246, true, (93199/500000)⟩, ⟨89, true, (32749/62500)⟩, ⟨56, true, (6669/31250)⟩, ⟨69, true, (95911/500000)⟩, ⟨46, true, (64701/500000)⟩, ⟨259, true, (35101/200000)⟩, ⟨48, true, (203251/1000000)⟩, ⟨139, true, (336121/1000000)⟩, ⟨15, true, (114987/1000000)⟩, ⟨18, true, (133951/500000)⟩, ⟨14, true, (60403/250000)⟩, ⟨157, true, (39699/200000)⟩, ⟨235, true, (50531/200000)⟩, ⟨239, true, (15793/62500)⟩, ⟨234, true, (118531/1000000)⟩, ⟨358, true, (92793/250000)⟩, ⟨129, true, (374311/1000000)⟩, ⟨127, true, (405487/1000000)⟩, ⟨125, true, (111709/250000)⟩, ⟨34, true, (225843/500000)⟩, ⟨137, false, (25579/50000)⟩, ⟨17, true, (33941/200000)⟩, ⟨378, true, (46293/250000)⟩, ⟨356, true, (260797/1000000)⟩, ⟨146, true, (51201/200000)⟩, ⟨135, false, (651681/1000000)⟩, ⟨134, false, (124181/200000)⟩, ⟨359, true, (86161/500000)⟩, ⟨148, true, (186099/1000000)⟩, ⟨347, false, (17219/62500)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨179, false, (319663/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨128, false, (1094895243797/1375000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨24, false, (155507116647/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 34, 37, 38, 39, 43, 47, 49, 51, 53, 56, 58, 59, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 99, [22, 68, 28, 0, 81, 71, 35], ⟨247, true, (38667/200000)⟩⟩, ⟨.polynomial 100, [30, 22, 21, 74, 87, 72, 37], ⟨57, true, (1779/8000)⟩⟩, ⟨.polynomial 101, [31, 6, 22, 34, 88, 69, 38], ⟨78, true, (16371/62500)⟩⟩, ⟨.polynomial 92, [25, 6, 31, 5, 84, 66, 38], ⟨279, true, (238503/1000000)⟩⟩, ⟨.polynomial 44, [89, 18, 11], ⟨34, true, (59677/125000)⟩⟩, ⟨.polynomial 102, [90, 17, 38], ⟨35, true, (113441/200000)⟩⟩, ⟨.polynomial 45, [91, 88, 12], ⟨38, true, (392183/1000000)⟩⟩, ⟨.polynomial 47, [5, 4, 71], ⟨58, true, (577311/1000000)⟩⟩]
def state27 : List Endpoint := [⟨58, true, (577311/1000000)⟩, ⟨38, true, (392183/1000000)⟩, ⟨35, true, (113441/200000)⟩, ⟨34, true, (59677/125000)⟩, ⟨279, true, (238503/1000000)⟩, ⟨78, true, (16371/62500)⟩, ⟨57, true, (1779/8000)⟩, ⟨247, true, (38667/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 103, [18, 86, 42], ⟨124, true, (535403/1000000)⟩⟩, ⟨.polynomial 48, [8, 5, 75], ⟨249, true, (262419/500000)⟩⟩, ⟨.polynomial 52, [10, 83, 81], ⟨345, true, (178657/500000)⟩⟩, ⟨.polynomial 53, [11, 13, 77], ⟨349, true, (438861/1000000)⟩⟩, ⟨.polynomial 55, [83, 80, 33], ⟨145, true, (76899/200000)⟩⟩, ⟨.polynomial 56, [81, 79, 16], ⟨149, true, (194893/500000)⟩⟩, ⟨.polynomial 57, [35, 78, 18], ⟨158, true, (123767/250000)⟩⟩, ⟨.polynomial 94, [58, 45], ⟨138, false, (565147/1000000)⟩⟩]
def state28 : List Endpoint := [⟨138, false, (565147/1000000)⟩, ⟨158, true, (123767/250000)⟩, ⟨149, true, (194893/500000)⟩, ⟨145, true, (76899/200000)⟩, ⟨349, true, (438861/1000000)⟩, ⟨345, true, (178657/500000)⟩, ⟨249, true, (262419/500000)⟩, ⟨124, true, (535403/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 58, [3], ⟨134, false, (123101/200000)⟩⟩, ⟨.polynomial 59, [6], ⟨135, false, (321343/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [80, 28, 32, 105, 101, 44, 4], ⟨169, true, (97947/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 28, 101, 106, 39, 10, 57], ⟨146, true, (265909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [81, 29, 102, 107, 51, 47, 24], ⟨167, true, (216423/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [81, 98, 34, 108, 15, 43, 58], ⟨356, true, (17593/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [80, 28, 104, 107, 40, 96, 7], ⟨156, true, (121131/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [80, 94, 21, 24, 16, 98, 48], ⟨378, true, (195479/1000000)⟩⟩]
def state29 : List Endpoint := [⟨378, true, (195479/1000000)⟩, ⟨156, true, (121131/500000)⟩, ⟨356, true, (17593/62500)⟩, ⟨167, true, (216423/1000000)⟩, ⟨146, true, (265909/1000000)⟩, ⟨169, true, (97947/500000)⟩, ⟨135, false, (321343/500000)⟩, ⟨134, false, (123101/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [72, 95, 97, 24, 47, 14, 39], ⟨279, true, (32109/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [72, 89, 1, 98, 19, 17], ⟨57, true, (227179/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [73, 90, 2, 99, 106, 34, 35], ⟨267, true, (30909/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,1, false⟩, [74, 91, 3, 100, 9, 11], ⟨137, false, (249863/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [75, 92, 4, 101, 102, 13], ⟨157, true, (39893/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [75, 0, 97, 100, 45, 21, 48], ⟨78, true, (278569/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [75, 33, 96, 98, 21, 20], ⟨247, true, (48749/250000)⟩⟩, ⟨.polynomial 95, [116, 43, 9], ⟨35, true, (73487/125000)⟩⟩]
def state30 : List Endpoint := [⟨35, true, (73487/125000)⟩, ⟨247, true, (48749/250000)⟩, ⟨78, true, (278569/1000000)⟩, ⟨157, true, (39893/200000)⟩, ⟨137, false, (249863/500000)⟩, ⟨267, true, (30909/250000)⟩, ⟨57, true, (227179/1000000)⟩, ⟨279, true, (32109/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨35, true, (73487/125000)⟩, ⟨247, true, (48749/250000)⟩, ⟨78, true, (278569/1000000)⟩, ⟨157, true, (39893/200000)⟩, ⟨137, false, (249863/500000)⟩, ⟨267, true, (30909/250000)⟩, ⟨57, true, (227179/1000000)⟩, ⟨279, true, (32109/125000)⟩, ⟨378, true, (195479/1000000)⟩, ⟨156, true, (121131/500000)⟩, ⟨356, true, (17593/62500)⟩, ⟨167, true, (216423/1000000)⟩, ⟨146, true, (265909/1000000)⟩, ⟨169, true, (97947/500000)⟩, ⟨135, false, (321343/500000)⟩, ⟨134, false, (123101/200000)⟩, ⟨138, false, (565147/1000000)⟩, ⟨149, true, (194893/500000)⟩, ⟨349, true, (438861/1000000)⟩, ⟨345, true, (178657/500000)⟩, ⟨38, true, (392183/1000000)⟩, ⟨34, true, (59677/125000)⟩, ⟨347, true, (85657/500000)⟩, ⟨179, true, (101893/500000)⟩, ⟨178, true, (203573/1000000)⟩, ⟨289, true, (249563/500000)⟩, ⟨256, true, (7621/62500)⟩, ⟨89, true, (32749/62500)⟩, ⟨46, true, (64701/500000)⟩, ⟨139, true, (336121/1000000)⟩, ⟨15, true, (114987/1000000)⟩, ⟨234, true, (118531/1000000)⟩, ⟨359, true, (86161/500000)⟩, ⟨347, false, (17219/62500)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨179, false, (319663/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨128, false, (1094895243797/1375000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 25, 27, 32, 35, 36, 37, 40, 43, 46, 49, 50, 56, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 62, [6, 2, 57], ⟨58, true, (149687/250000)⟩⟩, ⟨.polynomial 63, [2, 8, 60], ⟨249, true, (136217/250000)⟩⟩, ⟨.polynomial 64, [28, 73, 11], ⟨125, true, (228599/500000)⟩⟩, ⟨.polynomial 65, [74, 8, 14], ⟨127, true, (433059/1000000)⟩⟩, ⟨.polynomial 66, [75, 74, 17], ⟨129, true, (190947/500000)⟩⟩, ⟨.polynomial 3, [71, 13, 62], ⟨358, true, (381479/1000000)⟩⟩, ⟨.polynomial 4, [70, 67, 9], ⟨145, true, (77093/200000)⟩⟩, ⟨.polynomial 68, [10, 64, 31], ⟨158, true, (248019/500000)⟩⟩]
def state31 : List Endpoint := [⟨158, true, (248019/500000)⟩, ⟨145, true, (77093/200000)⟩, ⟨358, true, (381479/1000000)⟩, ⟨129, true, (190947/500000)⟩, ⟨127, true, (433059/1000000)⟩, ⟨125, true, (228599/500000)⟩, ⟨249, true, (136217/250000)⟩, ⟨58, true, (149687/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 9, [87, 2, 28, 75, 61], ⟨138, true, (360769/1000000)⟩⟩, ⟨.polynomial 70, [40, 76, 83, 28, 24], ⟨235, true, (130073/500000)⟩⟩, ⟨.polynomial 71, [0, 78, 82, 29, 51], ⟨234, true, (122561/1000000)⟩⟩, ⟨.polynomial 72, [0, 40, 85, 29, 26], ⟨239, true, (265859/1000000)⟩⟩, ⟨.polynomial 96, [86, 6, 84, 79, 28], ⟨235, true, (8507/31250)⟩⟩, ⟨.polynomial 74, [13, 71, 43, 45, 27], ⟨59, true, (57951/500000)⟩⟩, ⟨.polynomial 15, [14, 71, 13, 80, 55], ⟨57, true, (235541/1000000)⟩⟩, ⟨.polynomial 18, [82, 72, 81, 7, 56], ⟨157, true, (99829/500000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (99829/500000)⟩, ⟨57, true, (235541/1000000)⟩, ⟨59, true, (57951/500000)⟩, ⟨235, true, (8507/31250)⟩, ⟨239, true, (265859/1000000)⟩, ⟨234, true, (122561/1000000)⟩, ⟨235, true, (130073/500000)⟩, ⟨138, true, (360769/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 75, [95, 9, 46, 85, 30], ⟨14, true, (124667/500000)⟩⟩, ⟨.polynomial 76, [96, 9, 47, 8, 31], ⟨18, true, (55977/200000)⟩⟩, ⟨.polynomial 77, [1, 76, 94, 11, 57], ⟨15, true, (467/4000)⟩⟩, ⟨.polynomial 80, [39, 79, 21, 87, 56], ⟨48, true, (220791/1000000)⟩⟩, ⟨.polynomial 104, [40, 12, 2, 14, 69], ⟨138, true, (373593/1000000)⟩⟩, ⟨.polynomial 105, [89, 45, 0, 81, 58], ⟨148, true, (37997/200000)⟩⟩, ⟨.polynomial 106, [10, 39, 17, 40, 67], ⟨139, true, (343003/1000000)⟩⟩, ⟨.polynomial 81, [18, 79, 30, 81, 59], ⟨259, true, (185837/1000000)⟩⟩]
def state33 : List Endpoint := [⟨259, true, (185837/1000000)⟩, ⟨139, true, (343003/1000000)⟩, ⟨148, true, (37997/200000)⟩, ⟨138, true, (373593/1000000)⟩, ⟨48, true, (220791/1000000)⟩, ⟨15, true, (467/4000)⟩, ⟨18, true, (55977/200000)⟩, ⟨14, true, (124667/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 82, [43, 101, 17, 102, 91, 52, 39], ⟨56, true, (43883/200000)⟩⟩, ⟨.polynomial 83, [44, 100, 88, 103, 93, 0, 66], ⟨46, true, (16617/125000)⟩⟩, ⟨.polynomial 84, [43, 104, 3, 0, 44, 103, 41], ⟨69, true, (99643/500000)⟩⟩, ⟨.polynomial 25, [94, 102, 19, 105, 21, 104, 43], ⟨56, true, (2283/10000)⟩⟩, ⟨.polynomial 107, [25, 103, 99, 27, 54, 10, 83], ⟨156, true, (24653/100000)⟩⟩, ⟨.polynomial 108, [100, 56, 99, 11, 24, 104, 84], ⟨169, true, (102721/500000)⟩⟩, ⟨.polynomial 97, [47, 50, 7, 10, 48, 12, 45], ⟨89, true, (285481/500000)⟩⟩, ⟨.polynomial 85, [50, 102, 24, 104, 100, 57, 45], ⟨246, true, (194437/1000000)⟩⟩]
def state34 : List Endpoint := [⟨246, true, (194437/1000000)⟩, ⟨89, true, (285481/500000)⟩, ⟨169, true, (102721/500000)⟩, ⟨156, true, (24653/100000)⟩, ⟨56, true, (2283/10000)⟩, ⟨69, true, (99643/500000)⟩, ⟨46, true, (16617/125000)⟩, ⟨56, true, (43883/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 86, [24, 105, 11, 58, 26, 103, 46], ⟨268, true, (98931/500000)⟩⟩, ⟨.polynomial 87, [26, 103, 91, 1, 95, 104, 72], ⟨256, true, (61879/500000)⟩⟩, ⟨.polynomial 89, [55, 104, 8, 22, 112, 32, 88], ⟨346, true, (54617/200000)⟩⟩, ⟨.polynomial 28, [113, 60, 110, 23, 55, 105, 89], ⟨368, true, (112673/500000)⟩⟩, ⟨.polynomial 98, [28, 24, 15, 12, 30, 31, 50], ⟨289, true, (539903/1000000)⟩⟩, ⟨.polynomial 109, [33, 69, 60, 24, 32, 103, 51], ⟨279, true, (51539/200000)⟩⟩, ⟨.polynomial 32, [99, 32, 98, 105, 16, 104, 80], ⟨178, true, (206281/1000000)⟩⟩, ⟨.polynomial 33, [100, 71, 98, 106, 56, 105, 81], ⟨179, true, (12781/62500)⟩⟩]
def state35 : List Endpoint := [⟨179, true, (12781/62500)⟩, ⟨178, true, (206281/1000000)⟩, ⟨279, true, (51539/200000)⟩, ⟨289, true, (539903/1000000)⟩, ⟨368, true, (112673/500000)⟩, ⟨346, true, (54617/200000)⟩, ⟨256, true, (61879/500000)⟩, ⟨268, true, (98931/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 110, [57, 113, 35, 5, 38, 105, 86], ⟨369, true, (115073/500000)⟩⟩, ⟨.polynomial 37, [107, 58, 97, 110, 73, 102, 81], ⟨379, true, (87593/500000)⟩⟩, ⟨.polynomial 38, [42, 103, 23, 64, 121, 106, 56], ⟨47, true, (31313/200000)⟩⟩, ⟨.polynomial 90, [43, 103, 37, 0, 63, 107, 92], ⟨347, true, (187069/1000000)⟩⟩, ⟨.polynomial 99, [31, 105, 41, 0, 118, 108, 58], ⟨247, true, (212843/1000000)⟩⟩, ⟨.polynomial 101, [66, 6, 28, 53, 124, 105, 60], ⟨78, true, (281343/1000000)⟩⟩, ⟨.polynomial 44, [124, 20, 11], ⟨34, true, (499021/1000000)⟩⟩, ⟨.polynomial 102, [125, 19, 57], ⟨35, true, (150697/250000)⟩⟩]
def state36 : List Endpoint := [⟨35, true, (150697/250000)⟩, ⟨34, true, (499021/1000000)⟩, ⟨78, true, (281343/1000000)⟩, ⟨247, true, (212843/1000000)⟩, ⟨347, true, (187069/1000000)⟩, ⟨47, true, (31313/200000)⟩, ⟨379, true, (87593/500000)⟩, ⟨369, true, (115073/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨35, true, (150697/250000)⟩, ⟨34, true, (499021/1000000)⟩, ⟨78, true, (281343/1000000)⟩, ⟨247, true, (212843/1000000)⟩, ⟨347, true, (187069/1000000)⟩, ⟨47, true, (31313/200000)⟩, ⟨379, true, (87593/500000)⟩, ⟨369, true, (115073/500000)⟩, ⟨179, true, (12781/62500)⟩, ⟨178, true, (206281/1000000)⟩, ⟨279, true, (51539/200000)⟩, ⟨289, true, (539903/1000000)⟩, ⟨368, true, (112673/500000)⟩, ⟨256, true, (61879/500000)⟩, ⟨268, true, (98931/500000)⟩, ⟨246, true, (194437/1000000)⟩, ⟨89, true, (285481/500000)⟩, ⟨169, true, (102721/500000)⟩, ⟨156, true, (24653/100000)⟩, ⟨56, true, (2283/10000)⟩, ⟨69, true, (99643/500000)⟩, ⟨259, true, (185837/1000000)⟩, ⟨139, true, (343003/1000000)⟩, ⟨148, true, (37997/200000)⟩, ⟨48, true, (220791/1000000)⟩, ⟨15, true, (467/4000)⟩, ⟨18, true, (55977/200000)⟩, ⟨14, true, (124667/500000)⟩, ⟨157, true, (99829/500000)⟩, ⟨57, true, (235541/1000000)⟩, ⟨59, true, (57951/500000)⟩, ⟨235, true, (8507/31250)⟩, ⟨239, true, (265859/1000000)⟩, ⟨358, true, (381479/1000000)⟩, ⟨137, false, (249863/500000)⟩, ⟨146, true, (265909/1000000)⟩, ⟨359, true, (86161/500000)⟩, ⟨347, false, (17219/62500)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨179, false, (319663/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨128, false, (1094895243797/1375000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 42, 52, 60, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 45, [81, 78, 12], ⟨38, true, (205673/500000)⟩⟩, ⟨.polynomial 111, [82, 21, 8], ⟨39, true, (8163/15625)⟩⟩, ⟨.polynomial 47, [31, 4, 63], ⟨58, true, (152471/250000)⟩⟩, ⟨.polynomial 103, [18, 78, 38], ⟨124, true, (276673/500000)⟩⟩, ⟨.polynomial 48, [7, 14, 67], ⟨249, true, (281769/500000)⟩⟩, ⟨.polynomial 112, [18, 80, 23], ⟨125, true, (57911/125000)⟩⟩, ⟨.polynomial 51, [81, 80, 23], ⟨129, true, (195721/500000)⟩⟩, ⟨.polynomial 52, [11, 77, 75], ⟨345, true, (373069/1000000)⟩⟩]
def state37 : List Endpoint := [⟨345, true, (373069/1000000)⟩, ⟨129, true, (195721/500000)⟩, ⟨125, true, (57911/125000)⟩, ⟨249, true, (281769/500000)⟩, ⟨124, true, (276673/500000)⟩, ⟨58, true, (152471/250000)⟩, ⟨39, true, (8163/15625)⟩, ⟨38, true, (205673/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 53, [12, 14, 71], ⟨349, true, (91051/200000)⟩⟩, ⟨.polynomial 55, [77, 74, 37], ⟨145, true, (192829/500000)⟩⟩, ⟨.polynomial 56, [75, 73, 18], ⟨149, true, (12203/31250)⟩⟩, ⟨.polynomial 57, [39, 72, 20], ⟨158, true, (498939/1000000)⟩⟩, ⟨.polynomial 94, [53, 46], ⟨138, false, (69043/125000)⟩⟩, ⟨.polynomial 58, [3], ⟨134, false, (307171/500000)⟩⟩, ⟨.polynomial 59, [6], ⟨135, false, (626931/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 29, 93, 98, 42, 11, 38], ⟨146, true, (4294/15625)⟩⟩]
def state38 : List Endpoint := [⟨146, true, (4294/15625)⟩, ⟨135, false, (626931/1000000)⟩, ⟨134, false, (307171/500000)⟩, ⟨138, false, (69043/125000)⟩, ⟨158, true, (498939/1000000)⟩, ⟨149, true, (12203/31250)⟩, ⟨145, true, (192829/500000)⟩, ⟨349, true, (91051/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 90, 36, 99, 16, 47, 52], ⟨356, true, (297839/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [72, 85, 46, 22, 16, 89, 50], ⟨378, true, (205351/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [65, 35, 92, 93, 95, 50], ⟨236, true, (2919/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [65, 87, 89, 23, 51, 14, 40], ⟨279, true, (136579/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [65, 81, 2, 90, 20, 17], ⟨57, true, (240707/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [66, 82, 3, 91, 20, 74], ⟨78, false, (25293/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [67, 83, 4, 92, 20, 52, 38], ⟨79, true, (143461/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,1, false⟩, [68, 84, 5, 93, 8, 10], ⟨137, false, (97537/200000)⟩⟩]
def state39 : List Endpoint := [⟨137, false, (97537/200000)⟩, ⟨79, true, (143461/500000)⟩, ⟨78, false, (25293/62500)⟩, ⟨57, true, (240707/1000000)⟩, ⟨279, true, (136579/500000)⟩, ⟨236, true, (2919/31250)⟩, ⟨378, true, (205351/1000000)⟩, ⟨356, true, (297839/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [69, 85, 6, 94, 95, 12], ⟨157, true, (100117/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [69, 0, 90, 93, 49, 22, 51], ⟨78, true, (37217/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,5, false⟩, [69, 34, 89, 91, 81, 51, 56], ⟨57, false, (377929/1000000)⟩⟩, ⟨.polynomial 95, [108, 46, 10], ⟨35, true, (619139/1000000)⟩⟩, ⟨.polynomial 113, [33, 5, 91], ⟨49, true, (536487/1000000)⟩⟩, ⟨.polynomial 62, [8, 3, 90], ⟨58, true, (631443/1000000)⟩⟩, ⟨.polynomial 114, [11, 105, 99], ⟨123, true, (17463/62500)⟩⟩, ⟨.polynomial 115, [46, 106, 15], ⟨124, true, (562253/1000000)⟩⟩]
def state40 : List Endpoint := [⟨124, true, (562253/1000000)⟩, ⟨123, true, (17463/62500)⟩, ⟨58, true, (631443/1000000)⟩, ⟨49, true, (536487/1000000)⟩, ⟨35, true, (619139/1000000)⟩, ⟨57, false, (377929/1000000)⟩, ⟨78, true, (37217/125000)⟩, ⟨157, true, (100117/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨124, true, (562253/1000000)⟩, ⟨123, true, (17463/62500)⟩, ⟨58, true, (631443/1000000)⟩, ⟨49, true, (536487/1000000)⟩, ⟨35, true, (619139/1000000)⟩, ⟨57, false, (377929/1000000)⟩, ⟨78, true, (37217/125000)⟩, ⟨157, true, (100117/500000)⟩, ⟨137, false, (97537/200000)⟩, ⟨78, false, (25293/62500)⟩, ⟨279, true, (136579/500000)⟩, ⟨378, true, (205351/1000000)⟩, ⟨356, true, (297839/1000000)⟩, ⟨135, false, (626931/1000000)⟩, ⟨134, false, (307171/500000)⟩, ⟨138, false, (69043/125000)⟩, ⟨149, true, (12203/31250)⟩, ⟨349, true, (91051/200000)⟩, ⟨345, true, (373069/1000000)⟩, ⟨129, true, (195721/500000)⟩, ⟨125, true, (57911/125000)⟩, ⟨38, true, (205673/500000)⟩, ⟨34, true, (499021/1000000)⟩, ⟨247, true, (212843/1000000)⟩, ⟨347, true, (187069/1000000)⟩, ⟨47, true, (31313/200000)⟩, ⟨178, true, (206281/1000000)⟩, ⟨289, true, (539903/1000000)⟩, ⟨256, true, (61879/500000)⟩, ⟨89, true, (285481/500000)⟩, ⟨56, true, (2283/10000)⟩, ⟨139, true, (343003/1000000)⟩, ⟨15, true, (467/4000)⟩, ⟨235, true, (8507/31250)⟩, ⟨239, true, (265859/1000000)⟩, ⟨359, true, (86161/500000)⟩, ⟨347, false, (17219/62500)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨179, false, (319663/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨128, false, (1094895243797/1375000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 17, 18, 19, 21, 23, 24, 25, 26, 31, 33, 35, 36, 37, 41, 43, 45, 48, 51, 54, 57, 63, 64, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 63, [23, 10, 61], ⟨249, true, (579001/1000000)⟩⟩, ⟨.polynomial 3, [69, 12, 60], ⟨358, true, (391351/1000000)⟩⟩, ⟨.polynomial 4, [68, 65, 9], ⟨145, true, (193117/500000)⟩⟩, ⟨.polynomial 68, [10, 62, 29], ⟨158, true, (99903/200000)⟩⟩, ⟨.polynomial 116, [5, 76, 38, 77, 49], ⟨236, true, (46739/500000)⟩⟩, ⟨.polynomial 9, [84, 3, 26, 74, 60], ⟨138, true, (93879/250000)⟩⟩, ⟨.polynomial 71, [39, 76, 80, 24, 49], ⟨234, true, (64043/500000)⟩⟩, ⟨.polynomial 72, [0, 38, 8, 24, 21], ⟨239, true, (278567/1000000)⟩⟩]
def state41 : List Endpoint := [⟨239, true, (278567/1000000)⟩, ⟨234, true, (64043/500000)⟩, ⟨138, true, (93879/250000)⟩, ⟨236, true, (46739/500000)⟩, ⟨158, true, (99903/200000)⟩, ⟨145, true, (193117/500000)⟩, ⟨358, true, (391351/1000000)⟩, ⟨249, true, (579001/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 96, [9, 6, 82, 77, 23], ⟨235, true, (283809/1000000)⟩⟩, ⟨.polynomial 74, [13, 69, 41, 44, 22], ⟨59, true, (61967/500000)⟩⟩, ⟨.polynomial 15, [14, 69, 12, 78, 53], ⟨57, true, (31029/125000)⟩⟩, ⟨.polynomial 117, [15, 69, 1, 79, 16], ⟨359, true, (182853/1000000)⟩⟩, ⟨.polynomial 18, [81, 71, 80, 8, 55], ⟨157, true, (50087/250000)⟩⟩, ⟨.polynomial 75, [92, 10, 45, 84, 26], ⟨14, true, (25723/100000)⟩⟩, ⟨.polynomial 76, [93, 10, 46, 8, 27], ⟨18, true, (292227/1000000)⟩⟩, ⟨.polynomial 77, [1, 75, 91, 12, 57], ⟨15, true, (14793/125000)⟩⟩]
def state42 : List Endpoint := [⟨15, true, (14793/125000)⟩, ⟨18, true, (292227/1000000)⟩, ⟨14, true, (25723/100000)⟩, ⟨157, true, (50087/250000)⟩, ⟨359, true, (182853/1000000)⟩, ⟨57, true, (31029/125000)⟩, ⟨59, true, (61967/500000)⟩, ⟨235, true, (283809/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 118, [41, 75, 5, 78, 25], ⟨457, true, (3721/40000)⟩⟩, ⟨.polynomial 80, [38, 79, 23, 87, 57], ⟨48, true, (3647/15625)⟩⟩, ⟨.polynomial 104, [39, 14, 3, 16, 69], ⟨138, true, (396567/1000000)⟩⟩, ⟨.polynomial 105, [89, 45, 0, 81, 59], ⟨148, true, (198439/1000000)⟩⟩, ⟨.polynomial 106, [12, 36, 39, 37, 67], ⟨139, true, (90733/250000)⟩⟩, ⟨.polynomial 81, [40, 79, 31, 81, 60], ⟨259, true, (24169/125000)⟩⟩, ⟨.polynomial 119, [90, 25, 80, 44, 10, 47, 75], ⟨379, true, (187719/1000000)⟩⟩, ⟨.polynomial 83, [41, 98, 88, 101, 93, 53, 66], ⟨46, true, (137827/1000000)⟩⟩]
def state43 : List Endpoint := [⟨46, true, (137827/1000000)⟩, ⟨379, true, (187719/1000000)⟩, ⟨259, true, (24169/125000)⟩, ⟨139, true, (90733/250000)⟩, ⟨148, true, (198439/1000000)⟩, ⟨138, true, (396567/1000000)⟩, ⟨48, true, (3647/15625)⟩, ⟨457, true, (3721/40000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 84, [40, 102, 3, 0, 41, 101, 38], ⟨69, true, (104727/500000)⟩⟩, ⟨.polynomial 25, [94, 100, 21, 103, 23, 102, 40], ⟨56, true, (235839/1000000)⟩⟩, ⟨.polynomial 107, [46, 101, 99, 28, 54, 11, 83], ⟨156, true, (128523/500000)⟩⟩, ⟨.polynomial 108, [100, 56, 99, 12, 46, 102, 84], ⟨169, true, (108687/500000)⟩⟩, ⟨.polynomial 120, [46, 13, 25, 49, 97, 10, 79], ⟨134, true, (479713/1000000)⟩⟩, ⟨.polynomial 97, [45, 50, 8, 11, 46, 14, 43], ⟨89, true, (615907/1000000)⟩⟩, ⟨.polynomial 97, [44, 80, 46, 51, 9, 12, 47], ⟨18, false, (532647/1000000)⟩⟩, ⟨.polynomial 85, [49, 104, 28, 26, 2, 59, 44], ⟨246, true, (207627/1000000)⟩⟩]
def state44 : List Endpoint := [⟨246, true, (207627/1000000)⟩, ⟨18, false, (532647/1000000)⟩, ⟨89, true, (615907/1000000)⟩, ⟨134, true, (479713/1000000)⟩, ⟨169, true, (108687/500000)⟩, ⟨156, true, (128523/500000)⟩, ⟨56, true, (235839/1000000)⟩, ⟨69, true, (104727/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 86, [28, 27, 13, 60, 30, 105, 45], ⟨268, true, (3294/15625)⟩⟩, ⟨.polynomial 87, [30, 105, 93, 1, 97, 106, 75], ⟨256, true, (5053/40000)⟩⟩, ⟨.polynomial 89, [56, 106, 10, 26, 112, 33, 90], ⟨346, true, (290329/1000000)⟩⟩, ⟨.polynomial 28, [113, 62, 110, 27, 56, 107, 91], ⟨368, true, (119747/500000)⟩⟩, ⟨.polynomial 121, [22, 108, 113, 35, 12, 55, 92], ⟨146, true, (13791/50000)⟩⟩, ⟨.polynomial 98, [33, 29, 18, 15, 35, 56, 50], ⟨289, true, (9197/15625)⟩⟩, ⟨.polynomial 32, [101, 36, 100, 107, 18, 106, 82], ⟨178, true, (209777/1000000)⟩⟩, ⟨.polynomial 33, [102, 27, 100, 108, 55, 107, 83], ⟨179, true, (206641/1000000)⟩⟩]
def state45 : List Endpoint := [⟨179, true, (206641/1000000)⟩, ⟨178, true, (209777/1000000)⟩, ⟨289, true, (9197/15625)⟩, ⟨146, true, (13791/50000)⟩, ⟨368, true, (119747/500000)⟩, ⟨346, true, (290329/1000000)⟩, ⟨256, true, (5053/40000)⟩, ⟨268, true, (3294/15625)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 110, [56, 35, 59, 5, 39, 107, 88], ⟨369, true, (245533/1000000)⟩⟩, ⟨.polynomial 38, [45, 104, 25, 65, 120, 24, 54], ⟨47, true, (33711/200000)⟩⟩, ⟨.polynomial 90, [46, 104, 40, 0, 63, 25, 93], ⟨347, true, (50157/250000)⟩⟩, ⟨.polynomial 99, [34, 106, 63, 0, 44, 26, 56], ⟨247, true, (231819/1000000)⟩⟩, ⟨.polynomial 39, [37, 31, 44, 112, 45, 27, 58], ⟨257, true, (84597/500000)⟩⟩, ⟨.polynomial 101, [67, 6, 31, 56, 124, 107, 59], ⟨78, true, (37327/125000)⟩⟩, ⟨.polynomial 44, [124, 22, 11], ⟨34, true, (130289/250000)⟩⟩, ⟨.polynomial 102, [125, 21, 59], ⟨35, true, (313339/500000)⟩⟩]
def state46 : List Endpoint := [⟨35, true, (313339/500000)⟩, ⟨34, true, (130289/250000)⟩, ⟨78, true, (37327/125000)⟩, ⟨257, true, (84597/500000)⟩, ⟨247, true, (231819/1000000)⟩, ⟨347, true, (50157/250000)⟩, ⟨47, true, (33711/200000)⟩, ⟨369, true, (245533/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨35, true, (313339/500000)⟩, ⟨34, true, (130289/250000)⟩, ⟨78, true, (37327/125000)⟩, ⟨257, true, (84597/500000)⟩, ⟨247, true, (231819/1000000)⟩, ⟨347, true, (50157/250000)⟩, ⟨47, true, (33711/200000)⟩, ⟨369, true, (245533/1000000)⟩, ⟨179, true, (206641/1000000)⟩, ⟨178, true, (209777/1000000)⟩, ⟨289, true, (9197/15625)⟩, ⟨146, true, (13791/50000)⟩, ⟨368, true, (119747/500000)⟩, ⟨256, true, (5053/40000)⟩, ⟨268, true, (3294/15625)⟩, ⟨246, true, (207627/1000000)⟩, ⟨18, false, (532647/1000000)⟩, ⟨89, true, (615907/1000000)⟩, ⟨134, true, (479713/1000000)⟩, ⟨169, true, (108687/500000)⟩, ⟨156, true, (128523/500000)⟩, ⟨56, true, (235839/1000000)⟩, ⟨69, true, (104727/500000)⟩, ⟨379, true, (187719/1000000)⟩, ⟨259, true, (24169/125000)⟩, ⟨139, true, (90733/250000)⟩, ⟨148, true, (198439/1000000)⟩, ⟨138, true, (396567/1000000)⟩, ⟨48, true, (3647/15625)⟩, ⟨457, true, (3721/40000)⟩, ⟨15, true, (14793/125000)⟩, ⟨18, true, (292227/1000000)⟩, ⟨14, true, (25723/100000)⟩, ⟨157, true, (50087/250000)⟩, ⟨359, true, (182853/1000000)⟩, ⟨57, true, (31029/125000)⟩, ⟨59, true, (61967/500000)⟩, ⟨235, true, (283809/1000000)⟩, ⟨239, true, (278567/1000000)⟩, ⟨234, true, (64043/500000)⟩, ⟨236, true, (46739/500000)⟩, ⟨358, true, (391351/1000000)⟩, ⟨137, false, (97537/200000)⟩, ⟨347, false, (17219/62500)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨179, false, (319663/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨128, false, (1094895243797/1375000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 46, 56, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 120, 121, 122, 123, 124, 126, 127, 128, 129] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 45, [82, 80, 12], ⟨38, true, (212747/500000)⟩⟩, ⟨.polynomial 111, [83, 23, 8], ⟨39, true, (547987/1000000)⟩⟩, ⟨.polynomial 47, [37, 4, 68], ⟨58, true, (79981/125000)⟩⟩, ⟨.polynomial 122, [43, 81, 76], ⟨123, true, (139739/500000)⟩⟩, ⟨.polynomial 103, [19, 82, 15], ⟨124, true, (576447/1000000)⟩⟩, ⟨.polynomial 112, [18, 83, 25], ⟨125, true, (476371/1000000)⟩⟩, ⟨.polynomial 51, [84, 83, 25], ⟨129, true, (201687/500000)⟩⟩, ⟨.polynomial 52, [12, 81, 36], ⟨345, true, (386653/1000000)⟩⟩]
def state47 : List Endpoint := [⟨345, true, (386653/1000000)⟩, ⟨129, true, (201687/500000)⟩, ⟨125, true, (476371/1000000)⟩, ⟨124, true, (576447/1000000)⟩, ⟨123, true, (139739/500000)⟩, ⟨58, true, (79981/125000)⟩, ⟨39, true, (547987/1000000)⟩, ⟨38, true, (212747/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 53, [13, 31, 76], ⟨349, true, (481347/1000000)⟩⟩, ⟨.polynomial 55, [38, 79, 42], ⟨145, true, (386373/1000000)⟩⟩, ⟨.polynomial 56, [80, 78, 18], ⟨149, true, (392641/1000000)⟩⟩, ⟨.polynomial 57, [44, 77, 20], ⟨158, true, (161/320)⟩⟩, ⟨.polynomial 94, [59, 54], ⟨138, false, (6749/12500)⟩⟩, ⟨.polynomial 58, [3], ⟨134, false, (613627/1000000)⟩⟩, ⟨.polynomial 58, [32], ⟨145, false, (520287/1000000)⟩⟩, ⟨.polynomial 59, [7], ⟨135, false, (613347/1000000)⟩⟩]
def state48 : List Endpoint := [⟨135, false, (613347/1000000)⟩, ⟨145, false, (520287/1000000)⟩, ⟨134, false, (613627/1000000)⟩, ⟨138, false, (6749/12500)⟩, ⟨158, true, (161/320)⟩, ⟨149, true, (392641/1000000)⟩, ⟨145, true, (386373/1000000)⟩, ⟨349, true, (481347/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 30, 96, 100, 48, 11, 42], ⟨146, true, (287021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [80, 94, 39, 101, 17, 54, 51], ⟨356, true, (313561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,8, false⟩, [80, 0, 39, 100, 34, 5, 6], ⟨168, false, (423011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [80, 31, 99, 101, 102, 50], ⟨16, true, (4691/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [80, 49, 55, 26, 19, 96, 61], ⟨378, true, (107519/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [77, 50, 24, 25, 14, 10, 88], ⟨179, true, (104159/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [74, 41, 99, 100, 18, 60], ⟨236, true, (95669/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [73, 89, 2, 97, 23, 20], ⟨57, true, (251397/1000000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (251397/1000000)⟩, ⟨236, true, (95669/1000000)⟩, ⟨179, true, (104159/500000)⟩, ⟨378, true, (107519/500000)⟩, ⟨16, true, (4691/50000)⟩, ⟨168, false, (423011/1000000)⟩, ⟨356, true, (313561/1000000)⟩, ⟨146, true, (287021/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [74, 90, 3, 98, 23, 82], ⟨78, false, (10047/25000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,9, true⟩, [75, 91, 4, 99, 63, 49, 35], ⟨279, true, (144361/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,1, false⟩, [76, 92, 5, 100, 10, 13], ⟨137, false, (477027/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 4,5, false⟩, [77, 93, 6, 101, 19, 99], ⟨457, true, (11901/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [78, 94, 7, 102, 103, 16], ⟨157, true, (40213/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [14, 0, 99, 1, 57, 26, 60], ⟨78, true, (316821/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [15, 1, 100, 2, 69, 67, 26], ⟨237, true, (22953/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,5, false⟩, [80, 9, 99, 101, 91, 61, 67], ⟨57, false, (188079/500000)⟩⟩]
def state50 : List Endpoint := [⟨57, false, (188079/500000)⟩, ⟨237, true, (22953/125000)⟩, ⟨78, true, (316821/1000000)⟩, ⟨157, true, (40213/200000)⟩, ⟨457, true, (11901/125000)⟩, ⟨137, false, (477027/1000000)⟩, ⟨279, true, (144361/500000)⟩, ⟨78, false, (10047/25000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨57, false, (188079/500000)⟩, ⟨237, true, (22953/125000)⟩, ⟨78, true, (316821/1000000)⟩, ⟨157, true, (40213/200000)⟩, ⟨457, true, (11901/125000)⟩, ⟨137, false, (477027/1000000)⟩, ⟨279, true, (144361/500000)⟩, ⟨78, false, (10047/25000)⟩, ⟨57, true, (251397/1000000)⟩, ⟨236, true, (95669/1000000)⟩, ⟨179, true, (104159/500000)⟩, ⟨378, true, (107519/500000)⟩, ⟨16, true, (4691/50000)⟩, ⟨168, false, (423011/1000000)⟩, ⟨356, true, (313561/1000000)⟩, ⟨146, true, (287021/1000000)⟩, ⟨135, false, (613347/1000000)⟩, ⟨134, false, (613627/1000000)⟩, ⟨138, false, (6749/12500)⟩, ⟨349, true, (481347/1000000)⟩, ⟨129, true, (201687/500000)⟩, ⟨125, true, (476371/1000000)⟩, ⟨39, true, (547987/1000000)⟩, ⟨38, true, (212747/500000)⟩, ⟨34, true, (130289/250000)⟩, ⟨247, true, (231819/1000000)⟩, ⟨347, true, (50157/250000)⟩, ⟨47, true, (33711/200000)⟩, ⟨178, true, (209777/1000000)⟩, ⟨289, true, (9197/15625)⟩, ⟨368, true, (119747/500000)⟩, ⟨268, true, (3294/15625)⟩, ⟨246, true, (207627/1000000)⟩, ⟨89, true, (615907/1000000)⟩, ⟨134, true, (479713/1000000)⟩, ⟨56, true, (235839/1000000)⟩, ⟨139, true, (90733/250000)⟩, ⟨138, true, (396567/1000000)⟩, ⟨18, true, (292227/1000000)⟩, ⟨359, true, (182853/1000000)⟩, ⟨59, true, (61967/500000)⟩, ⟨234, true, (64043/500000)⟩, ⟨347, false, (17219/62500)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨179, false, (319663/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨128, false, (1094895243797/1375000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 23, 25, 26, 30, 31, 33, 36, 37, 38, 41, 42, 44, 46, 47, 49, 50, 53, 57, 59, 63, 66, 68, 71, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 95, [80, 35, 14], ⟨35, true, (803/1250)⟩⟩, ⟨.polynomial 123, [81, 13, 72], ⟨13, true, (13991/50000)⟩⟩, ⟨.polynomial 62, [10, 4, 66], ⟨58, true, (330609/500000)⟩⟩, ⟨.polynomial 114, [12, 79, 74], ⟨123, true, (281669/1000000)⟩⟩, ⟨.polynomial 115, [36, 80, 19], ⟨124, true, (9182/15625)⟩⟩, ⟨.polynomial 63, [30, 11, 71], ⟨249, true, (613541/1000000)⟩⟩, ⟨.polynomial 2, [32, 78, 10], ⟨345, true, (97209/250000)⟩⟩, ⟨.polynomial 3, [79, 18, 71], ⟨358, true, (200519/500000)⟩⟩]
def state51 : List Endpoint := [⟨358, true, (200519/500000)⟩, ⟨345, true, (97209/250000)⟩, ⟨249, true, (613541/1000000)⟩, ⟨124, true, (9182/15625)⟩, ⟨123, true, (281669/1000000)⟩, ⟨58, true, (330609/500000)⟩, ⟨13, true, (13991/50000)⟩, ⟨35, true, (803/1250)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 4, [12, 76, 11], ⟨145, true, (389273/1000000)⟩⟩, ⟨.polynomial 5, [77, 75, 19], ⟨149, true, (197159/500000)⟩⟩, ⟨.polynomial 68, [13, 74, 38], ⟨158, true, (251921/500000)⟩⟩, ⟨.polynomial 124, [9, 89, 91, 49, 71], ⟨16, true, (46977/500000)⟩⟩, ⟨.polynomial 125, [9, 91, 52, 50, 68], ⟨15, true, (123049/1000000)⟩⟩, ⟨.polynomial 70, [54, 86, 9, 6, 30], ⟨235, true, (35613/125000)⟩⟩, ⟨.polynomial 71, [0, 88, 91, 7, 63], ⟨234, true, (133733/1000000)⟩⟩, ⟨.polynomial 72, [0, 51, 11, 34, 32], ⟨239, true, (150023/500000)⟩⟩]
def state52 : List Endpoint := [⟨239, true, (150023/500000)⟩, ⟨234, true, (133733/1000000)⟩, ⟨235, true, (35613/125000)⟩, ⟨15, true, (123049/1000000)⟩, ⟨16, true, (46977/500000)⟩, ⟨158, true, (251921/500000)⟩, ⟨149, true, (197159/500000)⟩, ⟨145, true, (389273/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 96, [12, 8, 93, 89, 34], ⟨235, true, (297033/1000000)⟩⟩, ⟨.polynomial 74, [16, 82, 4, 56, 33], ⟨59, true, (16761/125000)⟩⟩, ⟨.polynomial 15, [17, 82, 15, 90, 67], ⟨57, true, (258759/1000000)⟩⟩, ⟨.polynomial 117, [18, 82, 1, 91, 19], ⟨359, true, (23997/125000)⟩⟩, ⟨.polynomial 126, [12, 89, 0, 90, 70], ⟨589, true, (113131/1000000)⟩⟩, ⟨.polynomial 18, [94, 85, 93, 10, 70], ⟨157, true, (201207/1000000)⟩⟩, ⟨.polynomial 75, [20, 13, 9, 56, 38], ⟨14, true, (34229/125000)⟩⟩, ⟨.polynomial 76, [21, 12, 10, 60, 39], ⟨18, true, (15471/50000)⟩⟩]
def state53 : List Endpoint := [⟨18, true, (15471/50000)⟩, ⟨14, true, (34229/125000)⟩, ⟨157, true, (201207/1000000)⟩, ⟨589, true, (113131/1000000)⟩, ⟨359, true, (23997/125000)⟩, ⟨57, true, (258759/1000000)⟩, ⟨59, true, (16761/125000)⟩, ⟨235, true, (297033/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 127, [100, 54, 55, 95, 37], ⟨236, true, (99001/1000000)⟩⟩, ⟨.polynomial 118, [52, 89, 6, 92, 32], ⟨457, true, (19777/200000)⟩⟩, ⟨.polynomial 80, [49, 93, 28, 100, 72], ⟨48, true, (244347/1000000)⟩⟩, ⟨.polynomial 104, [50, 16, 3, 19, 84], ⟨138, true, (52459/125000)⟩⟩, ⟨.polynomial 105, [102, 56, 0, 95, 74], ⟨148, true, (41439/200000)⟩⟩, ⟨.polynomial 106, [13, 19, 49, 48, 82], ⟨139, true, (395169/1000000)⟩⟩, ⟨.polynomial 81, [50, 93, 36, 95, 75], ⟨259, true, (25169/125000)⟩⟩, ⟨.polynomial 83, [24, 109, 101, 111, 105, 66, 80], ⟨46, true, (142453/1000000)⟩⟩]
def state54 : List Endpoint := [⟨46, true, (142453/1000000)⟩, ⟨259, true, (25169/125000)⟩, ⟨139, true, (395169/1000000)⟩, ⟨148, true, (41439/200000)⟩, ⟨138, true, (52459/125000)⟩, ⟨48, true, (244347/1000000)⟩, ⟨457, true, (19777/200000)⟩, ⟨236, true, (99001/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 84, [22, 112, 2, 0, 51, 20, 49], ⟨69, true, (563/2500)⟩⟩, ⟨.polynomial 25, [106, 111, 22, 113, 25, 21, 51], ⟨56, true, (244389/1000000)⟩⟩, ⟨.polynomial 108, [110, 67, 109, 10, 54, 112, 96], ⟨169, true, (230207/1000000)⟩⟩, ⟨.polynomial 120, [28, 11, 26, 58, 108, 8, 52], ⟨58, true, (669009/1000000)⟩⟩, ⟨.polynomial 97, [26, 59, 6, 9, 55, 12, 92], ⟨134, true, (260227/500000)⟩⟩, ⟨.polynomial 97, [27, 60, 7, 10, 56, 13, 54], ⟨89, true, (336749/500000)⟩⟩, ⟨.polynomial 128, [110, 0, 101, 61, 18, 40, 95], ⟨379, true, (202139/1000000)⟩⟩, ⟨.polynomial 129, [55, 95, 11, 21, 31, 118, 28], ⟨39, false, (780941/1000000)⟩⟩]
def state55 : List Endpoint := [⟨39, false, (780941/1000000)⟩, ⟨379, true, (202139/1000000)⟩, ⟨89, true, (336749/500000)⟩, ⟨134, true, (260227/500000)⟩, ⟨58, true, (669009/1000000)⟩, ⟨169, true, (230207/1000000)⟩, ⟨56, true, (244389/1000000)⟩, ⟨69, true, (563/2500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 130, [4, 115, 19, 121, 22, 71, 96], ⟨256, true, (127201/1000000)⟩⟩, ⟨.polynomial 85, [34, 117, 32, 16, 4, 0, 57], ⟨246, true, (229727/1000000)⟩⟩, ⟨.polynomial 86, [31, 17, 14, 1, 34, 118, 58], ⟨268, true, (14323/62500)⟩⟩, ⟨.polynomial 87, [34, 118, 108, 1, 112, 119, 91], ⟨256, true, (32737/250000)⟩⟩, ⟨.polynomial 89, [68, 119, 12, 28, 124, 38, 105], ⟨346, true, (38809/125000)⟩⟩, ⟨.polynomial 131, [44, 120, 11, 29, 125, 14, 106], ⟨356, true, (158929/500000)⟩⟩, ⟨.polynomial 28, [126, 75, 124, 30, 69, 121, 107], ⟨368, true, (63979/250000)⟩⟩, ⟨.polynomial 121, [24, 122, 35, 41, 15, 67, 108], ⟨146, true, (73589/250000)⟩⟩]
def state56 : List Endpoint := [⟨146, true, (73589/250000)⟩, ⟨368, true, (63979/250000)⟩, ⟨356, true, (158929/500000)⟩, ⟨346, true, (38809/125000)⟩, ⟨256, true, (32737/250000)⟩, ⟨268, true, (14323/62500)⟩, ⟨246, true, (229727/1000000)⟩, ⟨256, true, (127201/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨146, true, (73589/250000)⟩, ⟨368, true, (63979/250000)⟩, ⟨356, true, (158929/500000)⟩, ⟨346, true, (38809/125000)⟩, ⟨256, true, (32737/250000)⟩, ⟨268, true, (14323/62500)⟩, ⟨246, true, (229727/1000000)⟩, ⟨39, false, (780941/1000000)⟩, ⟨379, true, (202139/1000000)⟩, ⟨89, true, (336749/500000)⟩, ⟨134, true, (260227/500000)⟩, ⟨169, true, (230207/1000000)⟩, ⟨56, true, (244389/1000000)⟩, ⟨69, true, (563/2500)⟩, ⟨46, true, (142453/1000000)⟩, ⟨259, true, (25169/125000)⟩, ⟨139, true, (395169/1000000)⟩, ⟨148, true, (41439/200000)⟩, ⟨138, true, (52459/125000)⟩, ⟨48, true, (244347/1000000)⟩, ⟨457, true, (19777/200000)⟩, ⟨236, true, (99001/1000000)⟩, ⟨18, true, (15471/50000)⟩, ⟨14, true, (34229/125000)⟩, ⟨157, true, (201207/1000000)⟩, ⟨359, true, (23997/125000)⟩, ⟨59, true, (16761/125000)⟩, ⟨235, true, (297033/1000000)⟩, ⟨239, true, (150023/500000)⟩, ⟨234, true, (133733/1000000)⟩, ⟨15, true, (123049/1000000)⟩, ⟨16, true, (46977/500000)⟩, ⟨149, true, (197159/500000)⟩, ⟨358, true, (200519/500000)⟩, ⟨345, true, (97209/250000)⟩, ⟨124, true, (9182/15625)⟩, ⟨123, true, (281669/1000000)⟩, ⟨13, true, (13991/50000)⟩, ⟨35, true, (803/1250)⟩, ⟨57, false, (188079/500000)⟩, ⟨237, true, (22953/125000)⟩, ⟨137, false, (477027/1000000)⟩, ⟨378, true, (107519/500000)⟩, ⟨135, false, (613347/1000000)⟩, ⟨134, false, (613627/1000000)⟩, ⟨138, false, (6749/12500)⟩, ⟨129, true, (201687/500000)⟩, ⟨125, true, (476371/1000000)⟩, ⟨39, true, (547987/1000000)⟩, ⟨38, true, (212747/500000)⟩, ⟨34, true, (130289/250000)⟩, ⟨347, true, (50157/250000)⟩, ⟨347, false, (17219/62500)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨128, false, (1094895243797/1375000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 35, 36, 38, 40, 41, 43, 44, 46, 47, 48, 49, 53, 59, 64, 65, 66, 68, 69, 70, 71, 72, 74, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 132, [30, 84, 31, 15, 12, 46, 70], ⟨156, true, (27/100)⟩⟩, ⟨.polynomial 133, [63, 44, 36, 26, 47, 35, 33], ⟨235, false, (273051/500000)⟩⟩, ⟨.polynomial 133, [37, 27, 34, 29, 48, 36, 45], ⟨249, true, (126123/200000)⟩⟩, ⟨.polynomial 32, [80, 36, 79, 85, 20, 84, 62], ⟨178, true, (42659/200000)⟩⟩, ⟨.polynomial 33, [81, 29, 79, 86, 36, 85, 63], ⟨179, true, (20911/100000)⟩⟩, ⟨.polynomial 110, [37, 26, 51, 8, 2, 85, 68], ⟨369, true, (268311/1000000)⟩⟩, ⟨.polynomial 38, [44, 83, 36, 57, 43, 26, 49], ⟨47, true, (11423/62500)⟩⟩, ⟨.polynomial 90, [45, 83, 40, 0, 56, 27, 73], ⟨347, true, (108563/500000)⟩⟩]
def state57 : List Endpoint := [⟨347, true, (108563/500000)⟩, ⟨47, true, (11423/62500)⟩, ⟨369, true, (268311/1000000)⟩, ⟨179, true, (20911/100000)⟩, ⟨178, true, (42659/200000)⟩, ⟨249, true, (126123/200000)⟩, ⟨235, false, (273051/500000)⟩, ⟨156, true, (27/100)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 99, [35, 85, 55, 0, 44, 28, 51], ⟨247, true, (51817/200000)⟩⟩, ⟨.polynomial 134, [46, 82, 31, 90, 58, 33, 54], ⟨57, true, (13003/50000)⟩⟩, ⟨.polynomial 135, [59, 82, 19, 91, 58, 83, 49], ⟨389, true, (407193/1000000)⟩⟩, ⟨.polynomial 39, [40, 35, 46, 92, 47, 31, 55], ⟨257, true, (178303/1000000)⟩⟩, ⟨.polynomial 136, [47, 84, 44, 0, 58, 32, 74], ⟨157, true, (208471/1000000)⟩⟩, ⟨.polynomial 137, [62, 24, 2, 44, 22, 93, 20], ⟨168, true, (254621/1000000)⟩⟩, ⟨.polynomial 101, [64, 10, 37, 56, 51, 90, 58], ⟨78, true, (159761/500000)⟩⟩, ⟨.polynomial 138, [65, 10, 38, 23, 52, 90, 59], ⟨79, true, (310211/1000000)⟩⟩]
def state58 : List Endpoint := [⟨79, true, (310211/1000000)⟩, ⟨78, true, (159761/500000)⟩, ⟨168, true, (254621/1000000)⟩, ⟨157, true, (208471/1000000)⟩, ⟨257, true, (178303/1000000)⟩, ⟨389, true, (407193/1000000)⟩, ⟨57, true, (13003/50000)⟩, ⟨247, true, (51817/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 44, [105, 30, 19], ⟨34, true, (21837/40000)⟩⟩, ⟨.polynomial 102, [106, 29, 19], ⟨35, true, (655247/1000000)⟩⟩, ⟨.polynomial 139, [107, 49, 98], ⟨13, true, (139977/500000)⟩⟩, ⟨.polynomial 45, [108, 106, 20], ⟨38, true, (110479/250000)⟩⟩, ⟨.polynomial 111, [109, 33, 14], ⟨39, true, (586511/1000000)⟩⟩, ⟨.polynomial 140, [1, 6, 76], ⟨37, true, (478909/1000000)⟩⟩, ⟨.polynomial 47, [12, 7, 95], ⟨58, true, (336291/500000)⟩⟩, ⟨.polynomial 122, [44, 108, 103], ⟨123, true, (285001/1000000)⟩⟩]
def state59 : List Endpoint := [⟨123, true, (285001/1000000)⟩, ⟨58, true, (336291/500000)⟩, ⟨37, true, (478909/1000000)⟩, ⟨39, true, (586511/1000000)⟩, ⟨38, true, (110479/250000)⟩, ⟨13, true, (139977/500000)⟩, ⟨35, true, (655247/1000000)⟩, ⟨34, true, (21837/40000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 103, [30, 109, 24], ⟨124, true, (617083/1000000)⟩⟩, ⟨.polynomial 112, [29, 110, 24], ⟨125, true, (123487/250000)⟩⟩, ⟨.polynomial 51, [111, 110, 37], ⟨129, true, (416207/1000000)⟩⟩, ⟨.polynomial 52, [19, 108, 47], ⟨345, true, (409011/1000000)⟩⟩, ⟨.polynomial 53, [20, 36, 103], ⟨349, true, (102453/200000)⟩⟩, ⟨.polynomial 55, [49, 106, 16], ⟨145, true, (100089/250000)⟩⟩, ⟨.polynomial 56, [107, 105, 25], ⟨149, true, (39511/100000)⟩⟩, ⟨.polynomial 57, [18, 104, 27], ⟨158, true, (257383/500000)⟩⟩]
def state60 : List Endpoint := [⟨158, true, (257383/500000)⟩, ⟨149, true, (39511/100000)⟩, ⟨145, true, (100089/250000)⟩, ⟨349, true, (102453/200000)⟩, ⟨345, true, (409011/1000000)⟩, ⟨129, true, (416207/1000000)⟩, ⟨125, true, (123487/250000)⟩, ⟨124, true, (617083/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨158, true, (257383/500000)⟩, ⟨149, true, (39511/100000)⟩, ⟨145, true, (100089/250000)⟩, ⟨349, true, (102453/200000)⟩, ⟨345, true, (409011/1000000)⟩, ⟨129, true, (416207/1000000)⟩, ⟨125, true, (123487/250000)⟩, ⟨124, true, (617083/1000000)⟩, ⟨123, true, (285001/1000000)⟩, ⟨58, true, (336291/500000)⟩, ⟨37, true, (478909/1000000)⟩, ⟨39, true, (586511/1000000)⟩, ⟨38, true, (110479/250000)⟩, ⟨13, true, (139977/500000)⟩, ⟨35, true, (655247/1000000)⟩, ⟨34, true, (21837/40000)⟩, ⟨79, true, (310211/1000000)⟩, ⟨168, true, (254621/1000000)⟩, ⟨157, true, (208471/1000000)⟩, ⟨257, true, (178303/1000000)⟩, ⟨57, true, (13003/50000)⟩, ⟨247, true, (51817/200000)⟩, ⟨347, true, (108563/500000)⟩, ⟨47, true, (11423/62500)⟩, ⟨178, true, (42659/200000)⟩, ⟨235, false, (273051/500000)⟩, ⟨156, true, (27/100)⟩, ⟨368, true, (63979/250000)⟩, ⟨268, true, (14323/62500)⟩, ⟨246, true, (229727/1000000)⟩, ⟨39, false, (780941/1000000)⟩, ⟨379, true, (202139/1000000)⟩, ⟨89, true, (336749/500000)⟩, ⟨134, true, (260227/500000)⟩, ⟨169, true, (230207/1000000)⟩, ⟨56, true, (244389/1000000)⟩, ⟨69, true, (563/2500)⟩, ⟨46, true, (142453/1000000)⟩, ⟨139, true, (395169/1000000)⟩, ⟨148, true, (41439/200000)⟩, ⟨138, true, (52459/125000)⟩, ⟨48, true, (244347/1000000)⟩, ⟨457, true, (19777/200000)⟩, ⟨18, true, (15471/50000)⟩, ⟨14, true, (34229/125000)⟩, ⟨359, true, (23997/125000)⟩, ⟨59, true, (16761/125000)⟩, ⟨235, true, (297033/1000000)⟩, ⟨239, true, (150023/500000)⟩, ⟨234, true, (133733/1000000)⟩, ⟨15, true, (123049/1000000)⟩, ⟨358, true, (200519/500000)⟩, ⟨237, true, (22953/125000)⟩, ⟨137, false, (477027/1000000)⟩, ⟨347, false, (17219/62500)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨128, false, (1094895243797/1375000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 28, 30, 31, 33, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 57, 58, 59, 60, 61, 62, 65, 72, 73, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 94, [57, 53], ⟨138, false, (26469/50000)⟩⟩, ⟨.polynomial 58, [3], ⟨134, false, (149911/250000)⟩⟩, ⟨.polynomial 58, [35], ⟨145, false, (239773/500000)⟩⟩, ⟨.polynomial 59, [7], ⟨135, false, (590989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 32, 91, 94, 48, 11, 43], ⟨146, true, (306661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 89, 41, 95, 19, 52, 50], ⟨356, true, (165867/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [76, 90, 42, 96, 16, 58, 37], ⟨367, true, (244733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [76, 34, 94, 96, 20, 50], ⟨16, true, (121/1250)⟩⟩]
def state61 : List Endpoint := [⟨16, true, (121/1250)⟩, ⟨367, true, (244733/1000000)⟩, ⟨356, true, (165867/500000)⟩, ⟨146, true, (306661/1000000)⟩, ⟨135, false, (590989/1000000)⟩, ⟨145, false, (239773/500000)⟩, ⟨134, false, (149911/250000)⟩, ⟨138, false, (26469/50000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [76, 50, 28, 31, 20, 91, 59], ⟨378, true, (114719/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,5, false⟩, [76, 84, 25, 32, 77, 55], ⟨57, false, (37229/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [74, 52, 29, 31, 15, 11, 84], ⟨179, true, (217387/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,5, true⟩, [73, 28, 39, 96, 36, 7, 62], ⟨356, false, (57597/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [73, 46, 96, 97, 20, 60], ⟨236, true, (50149/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [73, 86, 4, 94, 27, 22], ⟨57, true, (52713/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,1, true⟩, [74, 87, 5, 95, 27, 64, 57], ⟨17, true, (191187/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [75, 88, 6, 96, 27, 81], ⟨78, false, (19931/50000)⟩⟩]
def state62 : List Endpoint := [⟨78, false, (19931/50000)⟩, ⟨17, true, (191187/1000000)⟩, ⟨57, true, (52713/200000)⟩, ⟨236, true, (50149/500000)⟩, ⟨356, false, (57597/125000)⟩, ⟨179, true, (217387/1000000)⟩, ⟨57, false, (37229/100000)⟩, ⟨378, true, (114719/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨78, false, (19931/50000)⟩, ⟨17, true, (191187/1000000)⟩, ⟨57, true, (52713/200000)⟩, ⟨236, true, (50149/500000)⟩, ⟨356, false, (57597/125000)⟩, ⟨179, true, (217387/1000000)⟩, ⟨57, false, (37229/100000)⟩, ⟨378, true, (114719/500000)⟩, ⟨16, true, (121/1250)⟩, ⟨367, true, (244733/1000000)⟩, ⟨356, true, (165867/500000)⟩, ⟨146, true, (306661/1000000)⟩, ⟨135, false, (590989/1000000)⟩, ⟨145, false, (239773/500000)⟩, ⟨134, false, (149911/250000)⟩, ⟨138, false, (26469/50000)⟩, ⟨158, true, (257383/500000)⟩, ⟨349, true, (102453/200000)⟩, ⟨345, true, (409011/1000000)⟩, ⟨129, true, (416207/1000000)⟩, ⟨125, true, (123487/250000)⟩, ⟨58, true, (336291/500000)⟩, ⟨39, true, (586511/1000000)⟩, ⟨38, true, (110479/250000)⟩, ⟨34, true, (21837/40000)⟩, ⟨157, true, (208471/1000000)⟩, ⟨347, true, (108563/500000)⟩, ⟨47, true, (11423/62500)⟩, ⟨178, true, (42659/200000)⟩, ⟨156, true, (27/100)⟩, ⟨246, true, (229727/1000000)⟩, ⟨39, false, (780941/1000000)⟩, ⟨89, true, (336749/500000)⟩, ⟨134, true, (260227/500000)⟩, ⟨56, true, (244389/1000000)⟩, ⟨46, true, (142453/1000000)⟩, ⟨139, true, (395169/1000000)⟩, ⟨148, true, (41439/200000)⟩, ⟨138, true, (52459/125000)⟩, ⟨48, true, (244347/1000000)⟩, ⟨18, true, (15471/50000)⟩, ⟨359, true, (23997/125000)⟩, ⟨59, true, (16761/125000)⟩, ⟨234, true, (133733/1000000)⟩, ⟨347, false, (17219/62500)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 25, 27, 28, 31, 34, 38, 39, 40, 42, 45, 46, 48, 49, 51, 53, 54, 55, 56, 57, 59, 61, 62, 65, 70, 71, 72, 73, 74, 75, 76, 79, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [50, 58, 7, 66, 22, 42, 32], ⟨79, true, (4137/12500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 4,5, false⟩, [51, 59, 8, 67, 19, 65], ⟨457, true, (49823/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [15, 27, 64, 0, 37, 36, 10], ⟨67, true, (36317/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [16, 28, 65, 1, 42, 24, 43], ⟨78, true, (340917/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [53, 9, 64, 66, 17, 63], ⟨157, false, (286049/1000000)⟩⟩, ⟨.polynomial 95, [79, 39, 15], ⟨35, true, (669123/1000000)⟩⟩, ⟨.polynomial 123, [80, 14, 71], ⟨13, true, (707/2500)⟩⟩, ⟨.polynomial 141, [81, 4, 16], ⟨37, true, (483001/1000000)⟩⟩]
def state63 : List Endpoint := [⟨37, true, (483001/1000000)⟩, ⟨13, true, (707/2500)⟩, ⟨35, true, (669123/1000000)⟩, ⟨157, false, (286049/1000000)⟩, ⟨78, true, (340917/1000000)⟩, ⟨67, true, (36317/250000)⟩, ⟨457, true, (49823/500000)⟩, ⟨79, true, (4137/12500)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 113, [35, 7, 68], ⟨49, true, (75841/125000)⟩⟩, ⟨.polynomial 62, [11, 5, 67], ⟨58, true, (348741/500000)⟩⟩, ⟨.polynomial 114, [13, 80, 75], ⟨123, true, (143149/500000)⟩⟩, ⟨.polynomial 115, [41, 81, 22], ⟨124, true, (157347/250000)⟩⟩, ⟨.polynomial 2, [38, 78, 10], ⟨345, true, (102443/250000)⟩⟩, ⟨.polynomial 3, [79, 20, 71], ⟨358, true, (207719/500000)⟩⟩, ⟨.polynomial 4, [12, 76, 39], ⟨145, true, (401117/1000000)⟩⟩, ⟨.polynomial 5, [77, 75, 20], ⟨149, true, (403387/1000000)⟩⟩]
def state64 : List Endpoint := [⟨149, true, (403387/1000000)⟩, ⟨145, true, (401117/1000000)⟩, ⟨358, true, (207719/500000)⟩, ⟨345, true, (102443/250000)⟩, ⟨124, true, (157347/250000)⟩, ⟨123, true, (143149/500000)⟩, ⟨58, true, (348741/500000)⟩, ⟨49, true, (75841/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 142, [40, 89, 9, 7, 47], ⟨14, true, (11389/40000)⟩⟩, ⟨.polynomial 125, [7, 90, 59, 57, 69], ⟨15, true, (133937/1000000)⟩⟩, ⟨.polynomial 70, [61, 85, 7, 5, 32], ⟨235, true, (154673/500000)⟩⟩, ⟨.polynomial 71, [0, 87, 90, 6, 69], ⟨234, true, (7137/50000)⟩⟩, ⟨.polynomial 72, [0, 56, 9, 37, 34], ⟨239, true, (67729/200000)⟩⟩, ⟨.polynomial 96, [10, 7, 92, 88, 36], ⟨235, true, (314241/1000000)⟩⟩, ⟨.polynomial 143, [46, 7, 5, 9, 36], ⟨45, true, (69969/125000)⟩⟩, ⟨.polynomial 144, [47, 85, 6, 49, 37], ⟨47, true, (37553/200000)⟩⟩]
def state65 : List Endpoint := [⟨47, true, (37553/200000)⟩, ⟨45, true, (69969/125000)⟩, ⟨235, true, (314241/1000000)⟩, ⟨239, true, (67729/200000)⟩, ⟨234, true, (7137/50000)⟩, ⟨235, true, (154673/500000)⟩, ⟨15, true, (133937/1000000)⟩, ⟨14, true, (11389/40000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 145, [48, 8, 7, 41, 38], ⟨49, true, (122097/200000)⟩⟩, ⟨.polynomial 11, [49, 86, 1, 93, 69], ⟨48, true, (123833/500000)⟩⟩, ⟨.polynomial 146, [0, 89, 1, 90, 81], ⟨489, true, (59959/500000)⟩⟩, ⟨.polynomial 73, [7, 64, 15, 95, 41], ⟨248, true, (73467/500000)⟩⟩, ⟨.polynomial 74, [22, 87, 10, 69, 40], ⟨59, true, (148803/1000000)⟩⟩, ⟨.polynomial 15, [23, 87, 19, 95, 79], ⟨57, true, (135631/500000)⟩⟩, ⟨.polynomial 117, [24, 87, 1, 96, 36], ⟨359, true, (102161/500000)⟩⟩, ⟨.polynomial 147, [21, 94, 2, 95, 86], ⟨589, true, (5913/50000)⟩⟩]
def state66 : List Endpoint := [⟨589, true, (5913/50000)⟩, ⟨359, true, (102161/500000)⟩, ⟨57, true, (135631/500000)⟩, ⟨59, true, (148803/1000000)⟩, ⟨248, true, (73467/500000)⟩, ⟨489, true, (59959/500000)⟩, ⟨48, true, (123833/500000)⟩, ⟨49, true, (122097/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨589, true, (5913/50000)⟩, ⟨359, true, (102161/500000)⟩, ⟨57, true, (135631/500000)⟩, ⟨59, true, (148803/1000000)⟩, ⟨248, true, (73467/500000)⟩, ⟨489, true, (59959/500000)⟩, ⟨47, true, (37553/200000)⟩, ⟨45, true, (69969/125000)⟩, ⟨235, true, (314241/1000000)⟩, ⟨239, true, (67729/200000)⟩, ⟨15, true, (133937/1000000)⟩, ⟨149, true, (403387/1000000)⟩, ⟨145, true, (401117/1000000)⟩, ⟨358, true, (207719/500000)⟩, ⟨345, true, (102443/250000)⟩, ⟨123, true, (143149/500000)⟩, ⟨37, true, (483001/1000000)⟩, ⟨13, true, (707/2500)⟩, ⟨35, true, (669123/1000000)⟩, ⟨157, false, (286049/1000000)⟩, ⟨78, true, (340917/1000000)⟩, ⟨78, false, (19931/50000)⟩, ⟨17, true, (191187/1000000)⟩, ⟨356, false, (57597/125000)⟩, ⟨179, true, (217387/1000000)⟩, ⟨378, true, (114719/500000)⟩, ⟨135, false, (590989/1000000)⟩, ⟨134, false, (149911/250000)⟩, ⟨138, false, (26469/50000)⟩, ⟨158, true, (257383/500000)⟩, ⟨349, true, (102453/200000)⟩, ⟨129, true, (416207/1000000)⟩, ⟨125, true, (123487/250000)⟩, ⟨38, true, (110479/250000)⟩, ⟨34, true, (21837/40000)⟩, ⟨157, true, (208471/1000000)⟩, ⟨178, true, (42659/200000)⟩, ⟨156, true, (27/100)⟩, ⟨134, true, (260227/500000)⟩, ⟨56, true, (244389/1000000)⟩, ⟨46, true, (142453/1000000)⟩, ⟨138, true, (52459/125000)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨378, false, (282529/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 16, 17, 18, 19, 21, 24, 25, 26, 27, 28, 32, 33, 36, 37, 39, 44, 46, 47, 48, 49, 51, 52, 55, 56, 57, 60, 61, 65, 66, 67, 70, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 148, [8, 35, 32, 61, 26], ⟨257, true, (188577/1000000)⟩⟩, ⟨.polynomial 17, [33, 54, 0, 56, 20], ⟨259, true, (221901/1000000)⟩⟩, ⟨.polynomial 75, [19, 14, 12, 40, 28], ⟨14, true, (309893/1000000)⟩⟩, ⟨.polynomial 76, [20, 32, 13, 44, 29], ⟨18, true, (85359/250000)⟩⟩, ⟨.polynomial 149, [71, 41, 43, 64, 27], ⟨16, true, (5191/50000)⟩⟩, ⟨.polynomial 150, [21, 62, 11, 30, 26], ⟨347, true, (5519/25000)⟩⟩, ⟨.polynomial 118, [12, 60, 8, 63, 27], ⟨457, true, (107093/1000000)⟩⟩, ⟨.polynomial 80, [40, 64, 27, 69, 51], ⟨48, true, (64421/250000)⟩⟩]
def state67 : List Endpoint := [⟨48, true, (64421/250000)⟩, ⟨457, true, (107093/1000000)⟩, ⟨347, true, (5519/25000)⟩, ⟨16, true, (5191/50000)⟩, ⟨18, true, (85359/250000)⟩, ⟨14, true, (309893/1000000)⟩, ⟨259, true, (221901/1000000)⟩, ⟨257, true, (188577/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 104, [41, 37, 4, 21, 57], ⟨138, true, (457933/1000000)⟩⟩, ⟨.polynomial 105, [71, 45, 0, 66, 53], ⟨148, true, (220947/1000000)⟩⟩, ⟨.polynomial 106, [19, 21, 41, 40, 57], ⟨139, true, (221193/500000)⟩⟩, ⟨.polynomial 151, [66, 45, 0, 18, 12, 8, 61], ⟨135, true, (509839/1000000)⟩⟩, ⟨.polynomial 151, [67, 46, 1, 19, 13, 9, 38], ⟨49, true, (612051/1000000)⟩⟩, ⟨.polynomial 152, [74, 5, 67, 47, 26, 19, 64], ⟨378, true, (114753/500000)⟩⟩, ⟨.polynomial 119, [75, 1, 67, 48, 15, 20, 65], ⟨379, true, (219463/1000000)⟩⟩, ⟨.polynomial 153, [39, 49, 0, 12, 4, 21, 65], ⟨137, true, (47527/125000)⟩⟩]
def state68 : List Endpoint := [⟨137, true, (47527/125000)⟩, ⟨379, true, (219463/1000000)⟩, ⟨378, true, (114753/500000)⟩, ⟨49, true, (612051/1000000)⟩, ⟨135, true, (509839/1000000)⟩, ⟨139, true, (221193/500000)⟩, ⟨148, true, (220947/1000000)⟩, ⟨138, true, (457933/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 82, [30, 11, 28, 83, 4, 56, 43], ⟨56, true, (10171/40000)⟩⟩, ⟨.polynomial 83, [31, 82, 76, 84, 79, 0, 63], ⟨46, true, (150269/1000000)⟩⟩, ⟨.polynomial 84, [29, 85, 7, 0, 48, 13, 45], ⟨69, true, (131057/500000)⟩⟩, ⟨.polynomial 84, [46, 64, 30, 86, 49, 14, 8], ⟨46, false, (23773/125000)⟩⟩, ⟨.polynomial 154, [82, 1, 25, 87, 50, 85, 0], ⟨389, true, (437311/1000000)⟩⟩, ⟨.polynomial 120, [35, 17, 33, 54, 9, 13, 48], ⟨58, true, (93503/125000)⟩⟩, ⟨.polynomial 155, [80, 55, 6, 14, 16, 18, 49], ⟨78, true, (357627/1000000)⟩⟩, ⟨.polynomial 97, [34, 56, 12, 15, 53, 19, 71], ⟨134, true, (588317/1000000)⟩⟩]
def state69 : List Endpoint := [⟨134, true, (588317/1000000)⟩, ⟨78, true, (357627/1000000)⟩, ⟨58, true, (93503/125000)⟩, ⟨389, true, (437311/1000000)⟩, ⟨46, false, (23773/125000)⟩, ⟨69, true, (131057/500000)⟩, ⟨46, true, (150269/1000000)⟩, ⟨56, true, (10171/40000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨134, true, (588317/1000000)⟩, ⟨78, true, (357627/1000000)⟩, ⟨58, true, (93503/125000)⟩, ⟨389, true, (437311/1000000)⟩, ⟨69, true, (131057/500000)⟩, ⟨378, true, (114753/500000)⟩, ⟨139, true, (221193/500000)⟩, ⟨148, true, (220947/1000000)⟩, ⟨138, true, (457933/1000000)⟩, ⟨48, true, (64421/250000)⟩, ⟨457, true, (107093/1000000)⟩, ⟨347, true, (5519/25000)⟩, ⟨18, true, (85359/250000)⟩, ⟨14, true, (309893/1000000)⟩, ⟨259, true, (221901/1000000)⟩, ⟨589, true, (5913/50000)⟩, ⟨359, true, (102161/500000)⟩, ⟨59, true, (148803/1000000)⟩, ⟨248, true, (73467/500000)⟩, ⟨149, true, (403387/1000000)⟩, ⟨145, true, (401117/1000000)⟩, ⟨358, true, (207719/500000)⟩, ⟨345, true, (102443/250000)⟩, ⟨123, true, (143149/500000)⟩, ⟨13, true, (707/2500)⟩, ⟨35, true, (669123/1000000)⟩, ⟨78, false, (19931/50000)⟩, ⟨17, true, (191187/1000000)⟩, ⟨135, false, (590989/1000000)⟩, ⟨134, false, (149911/250000)⟩, ⟨138, false, (26469/50000)⟩, ⟨158, true, (257383/500000)⟩, ⟨349, true, (102453/200000)⟩, ⟨129, true, (416207/1000000)⟩, ⟨38, true, (110479/250000)⟩, ⟨157, true, (208471/1000000)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 5, 10, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 27, 28, 35, 36, 37, 38, 39, 41, 42, 45, 46, 50, 51, 52, 53, 54, 55, 57, 59, 66, 67, 71, 72, 73, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 97, [19, 34, 6, 9, 32, 12, 29], ⟨89, true, (77907/100000)⟩⟩, ⟨.polynomial 97, [30, 40, 7, 10, 33, 13, 35], ⟨149, false, (423741/1000000)⟩⟩, ⟨.polynomial 97, [31, 41, 8, 11, 34, 14, 21], ⟨38, false, (232107/500000)⟩⟩, ⟨.polynomial 97, [32, 42, 22, 37, 9, 12, 35], ⟨18, false, (71799/200000)⟩⟩, ⟨.polynomial 128, [52, 3, 46, 38, 20, 5, 44], ⟨379, true, (115697/500000)⟩⟩, ⟨.polynomial 129, [33, 44, 13, 22, 26, 58, 36], ⟨39, false, (704221/1000000)⟩⟩, ⟨.polynomial 156, [40, 39, 9, 61, 5, 29, 0], ⟨128, true, (635659/1000000)⟩⟩, ⟨.polynomial 88, [26, 58, 13, 25, 39, 0, 36], ⟨289, true, (356997/500000)⟩⟩]
def state70 : List Endpoint := [⟨289, true, (356997/500000)⟩, ⟨128, true, (635659/1000000)⟩, ⟨39, false, (704221/1000000)⟩, ⟨379, true, (115697/500000)⟩, ⟨18, false, (71799/200000)⟩, ⟨38, false, (232107/500000)⟩, ⟨149, false, (423741/1000000)⟩, ⟨89, true, (77907/100000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 157, [32, 0, 42, 41, 38, 49, 4], ⟨239, true, (23161/62500)⟩⟩, ⟨.polynomial 28, [63, 1, 61, 0, 43, 59, 50], ⟨368, true, (297267/1000000)⟩⟩, ⟨.polynomial 158, [38, 48, 30, 1, 10, 24, 43], ⟨345, false, (452003/1000000)⟩⟩, ⟨.polynomial 158, [33, 44, 31, 2, 11, 25, 49], ⟨135, true, (14219/25000)⟩⟩, ⟨.polynomial 158, [34, 45, 32, 3, 12, 26, 40], ⟨249, true, (760999/1000000)⟩⟩, ⟨.polynomial 159, [23, 4, 61, 0, 24, 27, 2], ⟨279, true, (176377/500000)⟩⟩, ⟨.polynomial 160, [14, 0, 60, 5, 25, 47, 52], ⟨137, true, (52779/125000)⟩⟩, ⟨.polynomial 161, [50, 6, 0, 29, 63, 48, 43], ⟨279, true, (354753/1000000)⟩⟩]
def state71 : List Endpoint := [⟨279, true, (354753/1000000)⟩, ⟨137, true, (52779/125000)⟩, ⟨279, true, (176377/500000)⟩, ⟨249, true, (760999/1000000)⟩, ⟨135, true, (14219/25000)⟩, ⟨345, false, (452003/1000000)⟩, ⟨368, true, (297267/1000000)⟩, ⟨239, true, (23161/62500)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 98, [47, 7, 24, 30, 37, 49, 44], ⟨289, true, (787297/1000000)⟩⟩, ⟨.polynomial 162, [63, 0, 62, 50, 24, 1, 55], ⟨178, true, (240669/1000000)⟩⟩, ⟨.polynomial 163, [44, 47, 45, 67, 30, 29, 0], ⟨34, false, (15153/25000)⟩⟩, ⟨.polynomial 164, [55, 0, 71, 51, 23, 68, 18], ⟨346, false, (397951/1000000)⟩⟩, ⟨.polynomial 165, [33, 36, 39, 45, 73, 42, 48], ⟨49, true, (31417/50000)⟩⟩, ⟨.polynomial 33, [67, 37, 65, 9, 40, 69, 10], ⟨179, true, (242059/1000000)⟩⟩, ⟨.polynomial 166, [18, 2, 29, 76, 31, 69, 12], ⟨14, false, (330847/1000000)⟩⟩, ⟨.polynomial 166, [36, 13, 30, 77, 32, 70, 19], ⟨346, true, (1903/5000)⟩⟩]
def state72 : List Endpoint := [⟨346, true, (1903/5000)⟩, ⟨14, false, (330847/1000000)⟩, ⟨179, true, (242059/1000000)⟩, ⟨49, true, (31417/50000)⟩, ⟨346, false, (397951/1000000)⟩, ⟨34, false, (15153/25000)⟩, ⟨178, true, (240669/1000000)⟩, ⟨289, true, (787297/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨346, true, (1903/5000)⟩, ⟨14, false, (330847/1000000)⟩, ⟨179, true, (242059/1000000)⟩, ⟨49, true, (31417/50000)⟩, ⟨368, true, (297267/1000000)⟩, ⟨379, true, (115697/500000)⟩, ⟨38, false, (232107/500000)⟩, ⟨149, false, (423741/1000000)⟩, ⟨89, true, (77907/100000)⟩, ⟨134, true, (588317/1000000)⟩, ⟨58, true, (93503/125000)⟩, ⟨69, true, (131057/500000)⟩, ⟨378, true, (114753/500000)⟩, ⟨148, true, (220947/1000000)⟩, ⟨14, true, (309893/1000000)⟩, ⟨589, true, (5913/50000)⟩, ⟨59, true, (148803/1000000)⟩, ⟨149, true, (403387/1000000)⟩, ⟨145, true, (401117/1000000)⟩, ⟨358, true, (207719/500000)⟩, ⟨78, false, (19931/50000)⟩, ⟨134, false, (149911/250000)⟩, ⟨38, true, (110479/250000)⟩, ⟨689, false, (315159/500000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨578, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 14, 19, 21, 22, 23, 24, 26, 28, 29, 31, 37, 39, 41, 43, 44, 45, 50, 53, 58, 60, 61, 63, 67, 68, 70, 71, 72, 76, 77, 78] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 167, [17, 33, 32, 0, 3, 29, 1], ⟨369, true, (397/1000)⟩⟩, ⟨.polynomial 168, [11, 0, 16, 34, 17, 5, 26], ⟨356, true, (88707/200000)⟩⟩, ⟨.polynomial 169, [30, 1, 4, 2, 29, 31, 9], ⟨367, true, (324957/1000000)⟩⟩, ⟨.polynomial 170, [34, 8, 11, 0, 14, 15, 26], ⟨37, true, (66403/125000)⟩⟩, ⟨.polynomial 171, [37, 17, 8, 18, 35, 13, 10], ⟨146, true, (360571/1000000)⟩⟩, ⟨.polynomial 172, [25, 26, 1, 18, 27, 33, 19], ⟨378, false, (6499/25000)⟩⟩, ⟨.polynomial 173, [4, 19, 10, 24, 25, 1, 30], ⟨134, true, (296693/500000)⟩⟩, ⟨.polynomial 173, [31, 28, 5, 20, 26, 2, 11], ⟨145, false, (207069/500000)⟩⟩]
def state73 : List Endpoint := [⟨145, false, (207069/500000)⟩, ⟨134, true, (296693/500000)⟩, ⟨378, false, (6499/25000)⟩, ⟨146, true, (360571/1000000)⟩, ⟨37, true, (66403/125000)⟩, ⟨367, true, (324957/1000000)⟩, ⟨356, true, (88707/200000)⟩, ⟨369, true, (397/1000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨145, false, (207069/500000)⟩, ⟨134, true, (296693/500000)⟩, ⟨378, false, (6499/25000)⟩, ⟨148, true, (220947/1000000)⟩, ⟨358, true, (207719/500000)⟩, ⟨578, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 21, 27, 34, 36, 38] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 36, [2, 0, 5, 1, 4, 6, 3], ⟨357, false, (31317/500000)⟩⟩]
def state74 : List Endpoint := [⟨357, false, (31317/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS hFQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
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
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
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
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  exact false_of_endpoints (index := areaIndex (3,5,7))
    (l := 8) (u := 0) (low := (93/1000)) (high := (31317/500000))
    hstate74 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRmppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmmmmp
