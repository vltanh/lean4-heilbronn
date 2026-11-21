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

/-! The scalar contradiction of the AB/EF route Rmppmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmmpm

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (2,5,7) false, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (4,7,9) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb21 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: tb13
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht13 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb22 := (Bracket.fact (2,5,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb23 := (Bracket.fact (9,2,7) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (470939904959/687500000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨135, false, (424619/500000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (697681/1000000)⟩, ⟨235, false, (697681/1000000)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨49, false, (354734402231/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨137, true, (4109481077/31250000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨349, true, (267430528869/1100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93820853121/500000000000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨345, true, (75381/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8700651963/25000000000)⟩, ⟨249, true, (1921209993739/5500000000000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨237, true, (1748010057/15625000000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (3429549192871/11000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (697681/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((697681/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (697681/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((697681/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,3,9) true (4321471695991/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((4321471695991/5500000000000))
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
    cap_seed hs (0,3,5) true (424619/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((424619/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (189947345621/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((189947345621/250000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,7) false (4109481077/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 1 7 true
              [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5])] ((-4109481077/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1991520581/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1991520581/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (267430528869/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-267430528869/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (3,4,5) true (75381/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-75381/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,3,7) true (1748010057/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-1748010057/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (3429549192871/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-3429549192871/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,5,8,9⟩
def clause : Clause := [[(1,[35, 89]), (-1,[38, 59]), (-1,[39, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,3,1,6,9⟩
def clause : Clause := [[(-1,[123, 269]), (1,[236, 129]), (-1,[239, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,7,9⟩
def clause : Clause := [[(-1,[34, 379]), (-1,[37, 349]), (1,[39, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (-1,[37, 359]), (1,[39, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(-1,[36, 689]), (-1,[68, 369]), (1,[69, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 3 2 5 7 9
def clause : Clause := [[(-1,[257, 39]), (-1,[579, 23]), (1,[279, 35]), (-1,[259, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 6 2 3 7 9
def clause : Clause := [[(1,[237, 69]), (-1,[379, 26]), (-1,[279, 36]), (-1,[239, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 6 3 4 7 9
def clause : Clause := [[(1,[347, 69]), (-1,[479, 36]), (-1,[379, 46]), (-1,[349, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 6 3 5 7 9
def clause : Clause := [[(1,[357, 69]), (-1,[579, 36]), (-1,[379, 56]), (-1,[359, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 6 3 7 8 9
def clause : Clause := [[(1,[378, 69]), (-1,[789, 36]), (-1,[389, 67]), (-1,[379, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 9 2 3 5 7
def clause : Clause := [[(1,[235, 79]), (-1,[357, 29]), (-1,[257, 39]), (-1,[237, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 9 3 4 1 7
def clause : Clause := [[(-1,[134, 79]), (-1,[147, 39]), (1,[137, 49]), (-1,[347, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(-1,[37, 259]), (-1,[379, 25]), (1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 9 0 4 1 6
def clause : Clause := [[(-1,[14, 269]), (1,[146, 29]), (-1,[16, 249]), (-1,[46, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (1,[167, 29]), (-1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 9 0 4 5 7
def clause : Clause := [[(-1,[45, 379]), (1,[457, 39]), (-1,[57, 349]), (-1,[47, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (-1,[147, 39]), (-1,[17, 349]), (1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (-1,[127, 349]), (1,[247, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 1 0 3 7 9
def clause : Clause := [[(1,[37, 149]), (-1,[379, 14]), (-1,[79, 134]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(1,[367, 149]), (-1,[679, 134]), (-1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 4 7 0 3 8 9
def clause : Clause := [[(-1,[38, 479]), (-1,[389, 47]), (1,[89, 347]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 5 1 0 3 6 8
def clause : Clause := [[(-1,[36, 158]), (-1,[368, 15]), (-1,[68, 135]), (1,[38, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 5 6 3 4 7 9
def clause : Clause := [[(-1,[347, 569]), (1,[479, 356]), (-1,[379, 456]), (-1,[349, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 5 7 2 3 1 9
def clause : Clause := [[(-1,[123, 579]), (-1,[139, 257]), (-1,[129, 357]), (1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 5 8 0 3 7 9
def clause : Clause := [[(-1,[37, 589]), (-1,[379, 58]), (-1,[79, 358]), (1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 1 9 2 3 5 7
def clause : Clause := [[(1,[235, 179]), (-1,[357, 129]), (-1,[257, 139]), (-1,[237, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 8 4 1 7 9
def clause : Clause := [[(-1,[147, 689]), (-1,[179, 468]), (-1,[479, 168]), (1,[149, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 7 8 0 3 1 9
def clause : Clause := [[(-1,[13, 789]), (1,[139, 78]), (-1,[19, 378]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C87

namespace C88
def terms : SignedPoly := earSupportTerms (3,0,1,7,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C88

namespace C89
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C89

namespace C90
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨0,3,4,1,9⟩
def clause : Clause := [[(-1,[34, 19]), (-1,[13, 49]), (1,[39, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [[(1,[34, 67]), (-1,[36, 47]), (-1,[37, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨0,3,4,7,8⟩
def clause : Clause := [[(1,[34, 78]), (-1,[37, 48]), (-1,[38, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨0,3,1,6,7⟩
def clause : Clause := [[(-1,[13, 67]), (-1,[36, 17]), (1,[37, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(-1,[36, 79]), (1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨3,0,1,8,9⟩
def clause : Clause := [[(-1,[13, 389]), (-1,[38, 139]), (1,[39, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨4,0,1,7,8⟩
def clause : Clause := [[(-1,[14, 478]), (1,[47, 148]), (-1,[48, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨1,0,3,7,8⟩
def clause : Clause := [[(-1,[13, 178]), (-1,[17, 138]), (1,[18, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨1,4,7,8,9⟩
def clause : Clause := [[(-1,[147, 189]), (-1,[148, 179]), (1,[149, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(-1,[27, 579]), (1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(1,[37, 479]), (-1,[47, 379]), (-1,[79, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (-1,[57, 379]), (1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(-1,[37, 178]), (-1,[17, 378]), (1,[78, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(1,[47, 179]), (-1,[17, 479]), (-1,[79, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,0,4,6,9⟩
def clause : Clause := [[(-1,[47, 679]), (-1,[67, 479]), (1,[79, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(1,[57, 679]), (-1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,0,1,6,9⟩
def clause : Clause := [[(-1,[17, 679]), (-1,[67, 179]), (1,[79, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [[(-1,[347, 567]), (-1,[357, 467]), (1,[367, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(-1,[347, 167]), (1,[137, 467]), (-1,[367, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,3,4,6,9⟩
def clause : Clause := [[(-1,[347, 679]), (1,[367, 479]), (-1,[379, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,3,1,6,8⟩
def clause : Clause := [[(1,[137, 678]), (-1,[367, 178]), (-1,[378, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨7,3,6,8,9⟩
def clause : Clause := [[(1,[367, 789]), (-1,[378, 679]), (-1,[379, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,4,1,8,9⟩
def clause : Clause := [[(-1,[147, 789]), (-1,[478, 179]), (1,[479, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨8,0,4,1,7⟩
def clause : Clause := [[(-1,[48, 178]), (-1,[18, 478]), (1,[78, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨9,0,2,3,6⟩
def clause : Clause := [[(1,[29, 369]), (-1,[39, 269]), (-1,[69, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [[(-1,[29, 379]), (-1,[39, 279]), (1,[79, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨9,0,2,6,7⟩
def clause : Clause := [[(1,[29, 679]), (-1,[69, 279]), (-1,[79, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (-1,[69, 379]), (1,[79, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨9,0,5,6,7⟩
def clause : Clause := [[(-1,[59, 679]), (-1,[69, 579]), (1,[79, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨9,2,5,6,7⟩
def clause : Clause := [[(1,[259, 679]), (-1,[269, 579]), (-1,[279, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 0 3 4 5 1 7
def clause : Clause := [[(1,[145, 37]), (-1,[157, 34]), (-1,[147, 35]), (-1,[457, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 0 3 4 1 7 9
def clause : Clause := [[(-1,[147, 39]), (-1,[179, 34]), (-1,[479, 13]), (1,[149, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 0 3 1 7 8 9
def clause : Clause := [[(-1,[178, 39]), (-1,[789, 13]), (1,[189, 37]), (-1,[179, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(-1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (1,[179, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 0 1 3 5 6 7
def clause : Clause := [[(1,[356, 17]), (-1,[567, 13]), (-1,[367, 15]), (-1,[357, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 0 6 2 5 7 9
def clause : Clause := [[(-1,[257, 69]), (-1,[579, 26]), (1,[279, 56]), (-1,[259, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(1,[134, 67]), (-1,[147, 36]), (-1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 0 6 3 4 7 8
def clause : Clause := [[(-1,[347, 68]), (-1,[478, 36]), (1,[378, 46]), (-1,[348, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 0 6 3 1 7 8
def clause : Clause := [[(-1,[137, 68]), (-1,[178, 36]), (-1,[378, 16]), (1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 0 6 4 5 1 7
def clause : Clause := [[(1,[145, 67]), (-1,[157, 46]), (-1,[147, 56]), (-1,[457, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 0 8 2 3 5 6
def clause : Clause := [[(-1,[235, 68]), (1,[356, 28]), (-1,[256, 38]), (-1,[236, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 0 8 2 3 5 7
def clause : Clause := [[(-1,[235, 78]), (-1,[357, 28]), (-1,[257, 38]), (1,[237, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (1,[367, 28]), (-1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 0 8 2 3 7 9
def clause : Clause := [[(1,[237, 89]), (-1,[379, 28]), (-1,[279, 38]), (-1,[239, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 0 8 3 4 5 7
def clause : Clause := [[(-1,[345, 78]), (-1,[457, 38]), (-1,[357, 48]), (1,[347, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 0 9 3 4 5 7
def clause : Clause := [[(-1,[345, 79]), (1,[457, 39]), (-1,[357, 49]), (1,[347, 59])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C87.terms (by
      have h := p.upper_area.2
      norm_num [C87.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 3 0 1 7 4 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,7) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,7,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,7,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C89.terms (by
      have hS := p.triangle_spread (i := 2) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C89.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 84, 53], ⟨69, false, (291561/1000000)⟩⟩, ⟨.polynomial 1, [80, 75, 50], ⟨34, true, (373641/1000000)⟩⟩, ⟨.polynomial 2, [19, 81, 75], ⟨356, false, (331619/500000)⟩⟩, ⟨.polynomial 3, [18, 68, 44], ⟨37, false, (599723/1000000)⟩⟩, ⟨.polynomial 4, [67, 56, 45], ⟨239, true, (18617/62500)⟩⟩, ⟨.polynomial 5, [48, 46, 29], ⟨139, true, (317503/1000000)⟩⟩, ⟨.polynomial 5, [8, 47, 30], ⟨137, false, (63/125)⟩⟩, ⟨.polynomial 6, [88, 75, 87, 78, 22], ⟨15, true, (57583/500000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (57583/500000)⟩, ⟨137, false, (63/125)⟩, ⟨139, true, (317503/1000000)⟩, ⟨239, true, (18617/62500)⟩, ⟨37, false, (599723/1000000)⟩, ⟨356, false, (331619/500000)⟩, ⟨34, true, (373641/1000000)⟩, ⟨69, false, (291561/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [89, 74, 87, 80, 24], ⟨56, true, (165191/1000000)⟩⟩, ⟨.polynomial 8, [86, 80, 85, 81, 26], ⟨89, true, (142669/500000)⟩⟩, ⟨.polynomial 9, [89, 0, 86, 76, 9], ⟨38, true, (156191/500000)⟩⟩, ⟨.polynomial 9, [90, 1, 87, 77, 27], ⟨69, true, (160849/1000000)⟩⟩, ⟨.polynomial 10, [76, 65, 7, 69, 19], ⟨236, true, (6181/62500)⟩⟩, ⟨.polynomial 11, [94, 61, 2, 64, 31], ⟨358, true, (146931/1000000)⟩⟩, ⟨.polynomial 12, [12, 55, 92, 61, 29], ⟨347, true, (130553/1000000)⟩⟩, ⟨.polynomial 13, [4, 62, 91, 63, 33], ⟨389, true, (184903/1000000)⟩⟩]
def state1 : List Endpoint := [⟨389, true, (184903/1000000)⟩, ⟨347, true, (130553/1000000)⟩, ⟨358, true, (146931/1000000)⟩, ⟨236, true, (6181/62500)⟩, ⟨69, true, (160849/1000000)⟩, ⟨38, true, (156191/500000)⟩, ⟨89, true, (142669/500000)⟩, ⟨56, true, (165191/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [96, 2, 5, 62, 33], ⟨138, true, (47161/200000)⟩⟩, ⟨.polynomial 15, [98, 58, 95, 62, 32], ⟨357, true, (57583/500000)⟩⟩, ⟨.polynomial 16, [16, 56, 93, 66, 24], ⟨48, true, (62253/500000)⟩⟩, ⟨.polynomial 17, [69, 57, 67, 59, 25], ⟨148, true, (140657/1000000)⟩⟩, ⟨.polynomial 18, [105, 2, 101, 79, 30], ⟨57, true, (138563/1000000)⟩⟩, ⟨.polynomial 19, [101, 56, 89, 71, 23], ⟨14, true, (21823/125000)⟩⟩, ⟨.polynomial 20, [102, 45, 90, 5, 24], ⟨18, true, (28919/200000)⟩⟩, ⟨.polynomial 21, [102, 44, 89, 65, 22], ⟨368, true, (88993/500000)⟩⟩]
def state2 : List Endpoint := [⟨368, true, (88993/500000)⟩, ⟨18, true, (28919/200000)⟩, ⟨14, true, (21823/125000)⟩, ⟨57, true, (138563/1000000)⟩, ⟨148, true, (140657/1000000)⟩, ⟨48, true, (62253/500000)⟩, ⟨357, true, (57583/500000)⟩, ⟨138, true, (47161/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [100, 61, 95, 71, 37], ⟨359, true, (122841/1000000)⟩⟩, ⟨.polynomial 23, [101, 55, 93, 0, 27], ⟨59, true, (22019/200000)⟩⟩, ⟨.polynomial 24, [87, 56, 81, 63, 26], ⟨259, true, (115557/1000000)⟩⟩, ⟨.polynomial 25, [86, 103, 53, 113, 0, 105, 44], ⟨279, true, (31037/250000)⟩⟩, ⟨.polynomial 26, [78, 7, 64, 109, 13, 20, 21], ⟨45, true, (28389/100000)⟩⟩, ⟨.polynomial 27, [70, 113, 1, 108, 24, 96, 28], ⟨237, true, (164277/1000000)⟩⟩, ⟨.polynomial 28, [80, 96, 10, 109, 78, 100, 33], ⟨46, true, (11743/125000)⟩⟩, ⟨.polynomial 29, [63, 110, 72, 0, 78, 98, 30], ⟨347, true, (68589/500000)⟩⟩]
def state3 : List Endpoint := [⟨347, true, (68589/500000)⟩, ⟨46, true, (11743/125000)⟩, ⟨237, true, (164277/1000000)⟩, ⟨45, true, (28389/100000)⟩, ⟨279, true, (31037/250000)⟩, ⟨259, true, (115557/1000000)⟩, ⟨59, true, (22019/200000)⟩, ⟨359, true, (122841/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [58, 111, 73, 23, 7, 99, 31], ⟨357, true, (60769/500000)⟩⟩, ⟨.polynomial 31, [53, 112, 17, 100, 74, 99, 32], ⟨378, true, (118307/1000000)⟩⟩, ⟨.polynomial 32, [1, 116, 93, 110, 4, 8, 44], ⟨79, true, (33407/200000)⟩⟩, ⟨.polynomial 33, [85, 0, 71, 111, 3, 103, 48], ⟨137, true, (43371/200000)⟩⟩, ⟨.polynomial 34, [114, 9, 77, 121, 112, 95, 46], ⟨79, true, (17591/100000)⟩⟩, ⟨.polynomial 35, [73, 95, 70, 97, 17, 96, 45], ⟨178, true, (10347/100000)⟩⟩, ⟨.polynomial 36, [119, 91, 13, 122, 12, 25, 53], ⟨256, true, (5527/50000)⟩⟩, ⟨.polynomial 37, [14, 122, 13, 9, 115, 98, 56], ⟨279, true, (137653/1000000)⟩⟩]
def state4 : List Endpoint := [⟨279, true, (137653/1000000)⟩, ⟨256, true, (5527/50000)⟩, ⟨178, true, (10347/100000)⟩, ⟨79, true, (17591/100000)⟩, ⟨137, true, (43371/200000)⟩, ⟨79, true, (33407/200000)⟩, ⟨378, true, (118307/1000000)⟩, ⟨357, true, (60769/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [38, 93, 9, 35, 119, 101, 59], ⟨346, true, (199383/1000000)⟩⟩, ⟨.polynomial 39, [19, 94, 111, 102, 10, 96, 60], ⟨146, true, (156907/1000000)⟩⟩, ⟨.polynomial 40, [112, 2, 109, 97, 111, 95, 61], ⟨167, true, (99249/1000000)⟩⟩, ⟨.polynomial 41, [21, 10, 79, 124, 112, 94, 48], ⟨47, true, (23499/200000)⟩⟩, ⟨.polynomial 42, [129, 85, 103, 120, 127, 19, 53], ⟨57, true, (178823/1000000)⟩⟩, ⟨.polynomial 43, [16, 86, 0, 92, 1, 20, 60], ⟨457, true, (53651/500000)⟩⟩, ⟨.polynomial 44, [24, 87, 82, 122, 115, 93, 48], ⟨47, true, (74919/500000)⟩⟩, ⟨.polynomial 45, [109, 88, 83, 42, 103, 94, 49], ⟨247, true, (208657/1000000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (208657/1000000)⟩, ⟨47, true, (74919/500000)⟩, ⟨457, true, (53651/500000)⟩, ⟨57, true, (178823/1000000)⟩, ⟨47, true, (23499/200000)⟩, ⟨167, true, (99249/1000000)⟩, ⟨146, true, (156907/1000000)⟩, ⟨346, true, (199383/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨247, true, (208657/1000000)⟩, ⟨47, true, (74919/500000)⟩, ⟨457, true, (53651/500000)⟩, ⟨57, true, (178823/1000000)⟩, ⟨167, true, (99249/1000000)⟩, ⟨146, true, (156907/1000000)⟩, ⟨346, true, (199383/1000000)⟩, ⟨279, true, (137653/1000000)⟩, ⟨256, true, (5527/50000)⟩, ⟨178, true, (10347/100000)⟩, ⟨79, true, (17591/100000)⟩, ⟨137, true, (43371/200000)⟩, ⟨378, true, (118307/1000000)⟩, ⟨357, true, (60769/500000)⟩, ⟨46, true, (11743/125000)⟩, ⟨259, true, (115557/1000000)⟩, ⟨59, true, (22019/200000)⟩, ⟨359, true, (122841/1000000)⟩, ⟨368, true, (88993/500000)⟩, ⟨18, true, (28919/200000)⟩, ⟨14, true, (21823/125000)⟩, ⟨148, true, (140657/1000000)⟩, ⟨48, true, (62253/500000)⟩, ⟨389, true, (184903/1000000)⟩, ⟨358, true, (146931/1000000)⟩, ⟨236, true, (6181/62500)⟩, ⟨69, true, (160849/1000000)⟩, ⟨38, true, (156191/500000)⟩, ⟨56, true, (165191/1000000)⟩, ⟨15, true, (57583/500000)⟩, ⟨139, true, (317503/1000000)⟩, ⟨239, true, (18617/62500)⟩, ⟨37, false, (599723/1000000)⟩, ⟨356, false, (331619/500000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨135, false, (424619/500000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (697681/1000000)⟩, ⟨235, false, (697681/1000000)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨349, true, (267430528869/1100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨345, true, (75381/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (3429549192871/11000000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 21, 22, 23, 24, 25, 26, 28, 29, 32, 34, 35, 36, 37, 39, 40, 42, 43, 44, 45, 47, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 94, 95, 96, 98, 99, 101, 102, 103, 105, 107, 110, 112, 114, 115, 116, 118, 120, 124, 127, 128, 129, 132, 134] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [5, 70, 4, 74, 66, 71, 37], ⟨467, true, (46861/500000)⟩⟩, ⟨.polynomial 47, [94, 67, 14, 21, 4, 77, 33], ⟨145, true, (55931/200000)⟩⟩, ⟨.polynomial 48, [72, 22, 12, 78, 92, 68, 37], ⟨37, true, (319181/1000000)⟩⟩, ⟨.polynomial 49, [73, 86, 10, 79, 34, 69, 38], ⟨237, true, (275341/1000000)⟩⟩, ⟨.polynomial 50, [86, 69, 60, 87, 19, 70, 40], ⟨279, true, (157163/1000000)⟩⟩, ⟨.polynomial 51, [61, 81, 75, 3, 22, 71, 40], ⟨357, true, (31663/200000)⟩⟩, ⟨.polynomial 52, [60, 82, 76, 11, 77, 72, 41], ⟨367, true, (8223/50000)⟩⟩, ⟨.polynomial 53, [100, 70, 31, 8, 34, 9, 52], ⟨347, true, (37221/250000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (37221/250000)⟩, ⟨367, true, (8223/50000)⟩, ⟨357, true, (31663/200000)⟩, ⟨279, true, (157163/1000000)⟩, ⟨237, true, (275341/1000000)⟩, ⟨37, true, (319181/1000000)⟩, ⟨145, true, (55931/200000)⟩, ⟨467, true, (46861/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [100, 70, 95, 0, 98, 74, 45], ⟨47, true, (15121/100000)⟩⟩, ⟨.polynomial 55, [36, 71, 32, 0, 99, 72, 53], ⟨347, true, (6123/40000)⟩⟩, ⟨.polynomial 56, [101, 71, 28, 39, 95, 83, 58], ⟨156, true, (518/3125)⟩⟩, ⟨.polynomial 57, [1, 68, 81, 80, 85, 70, 44], ⟨479, true, (23669/250000)⟩⟩, ⟨.polynomial 58, [96, 68, 42, 94, 92, 6, 54], ⟨157, true, (71411/500000)⟩⟩, ⟨.polynomial 59, [10, 68, 83, 102, 23, 37, 60], ⟨578, true, (107577/1000000)⟩⟩, ⟨.polynomial 60, [8, 94, 96, 44, 10, 74, 57], ⟨179, true, (71167/500000)⟩⟩, ⟨.polynomial 61, [32, 101, 31, 8, 105, 74, 64], ⟨679, true, (27693/250000)⟩⟩]
def state7 : List Endpoint := [⟨679, true, (27693/250000)⟩, ⟨179, true, (71167/500000)⟩, ⟨578, true, (107577/1000000)⟩, ⟨157, true, (71411/500000)⟩, ⟨479, true, (23669/250000)⟩, ⟨156, true, (518/3125)⟩, ⟨347, true, (6123/40000)⟩, ⟨47, true, (15121/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [89, 101, 45, 34, 108, 74, 65], ⟨168, true, (42907/250000)⟩⟩, ⟨.polynomial 63, [83, 70, 2, 81, 5, 0, 52], ⟨678, true, (13703/125000)⟩⟩, ⟨.polynomial 64, [110, 70, 105, 30, 108, 27, 55], ⟨78, true, (157619/1000000)⟩⟩, ⟨.polynomial 65, [43, 29, 108, 89, 46, 75, 68], ⟨789, true, (49393/500000)⟩⟩, ⟨.polynomial 66, [97, 5, 18, 90, 96, 76, 59], ⟨479, true, (106081/1000000)⟩⟩, ⟨.polynomial 67, [112, 35, 27], ⟨34, true, (386327/1000000)⟩⟩, ⟨.polynomial 68, [71, 25, 16], ⟨37, false, (5121/10000)⟩⟩, ⟨.polynomial 69, [114, 108, 41], ⟨38, true, (181993/500000)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (181993/500000)⟩, ⟨37, false, (5121/10000)⟩, ⟨34, true, (386327/1000000)⟩, ⟨479, true, (106081/1000000)⟩, ⟨789, true, (49393/500000)⟩, ⟨78, true, (157619/1000000)⟩, ⟨678, true, (13703/125000)⟩, ⟨168, true, (42907/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨38, true, (181993/500000)⟩, ⟨37, false, (5121/10000)⟩, ⟨34, true, (386327/1000000)⟩, ⟨479, true, (106081/1000000)⟩, ⟨789, true, (49393/500000)⟩, ⟨78, true, (157619/1000000)⟩, ⟨678, true, (13703/125000)⟩, ⟨168, true, (42907/250000)⟩, ⟨679, true, (27693/250000)⟩, ⟨179, true, (71167/500000)⟩, ⟨578, true, (107577/1000000)⟩, ⟨157, true, (71411/500000)⟩, ⟨156, true, (518/3125)⟩, ⟨47, true, (15121/100000)⟩, ⟨367, true, (8223/50000)⟩, ⟨357, true, (31663/200000)⟩, ⟨279, true, (157163/1000000)⟩, ⟨237, true, (275341/1000000)⟩, ⟨467, true, (46861/500000)⟩, ⟨247, true, (208657/1000000)⟩, ⟨457, true, (53651/500000)⟩, ⟨57, true, (178823/1000000)⟩, ⟨256, true, (5527/50000)⟩, ⟨178, true, (10347/100000)⟩, ⟨79, true, (17591/100000)⟩, ⟨137, true, (43371/200000)⟩, ⟨46, true, (11743/125000)⟩, ⟨59, true, (22019/200000)⟩, ⟨359, true, (122841/1000000)⟩, ⟨18, true, (28919/200000)⟩, ⟨148, true, (140657/1000000)⟩, ⟨48, true, (62253/500000)⟩, ⟨389, true, (184903/1000000)⟩, ⟨358, true, (146931/1000000)⟩, ⟨236, true, (6181/62500)⟩, ⟨69, true, (160849/1000000)⟩, ⟨56, true, (165191/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨135, false, (424619/500000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (697681/1000000)⟩, ⟨235, false, (697681/1000000)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (267430528869/1100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨345, true, (75381/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 20, 23, 24, 26, 27, 32, 33, 34, 35, 38, 40, 41, 43, 45, 46, 47, 48, 49, 50, 52, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 79, 80, 83, 84, 90, 91, 92, 94, 96, 98, 99, 100, 101, 102, 103, 105, 106, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 70, [21, 5, 10], ⟨58, true, (444019/1000000)⟩⟩, ⟨.polynomial 71, [6, 25, 5], ⟨89, true, (86463/200000)⟩⟩, ⟨.polynomial 72, [19, 73, 17], ⟨235, true, (8229/15625)⟩⟩, ⟨.polynomial 73, [37, 73, 66], ⟨123, true, (8903/31250)⟩⟩, ⟨.polynomial 74, [21, 20, 66], ⟨239, true, (8211/15625)⟩⟩, ⟨.polynomial 75, [24, 76, 25], ⟨245, true, (408959/1000000)⟩⟩, ⟨.polynomial 76, [28, 76, 18], ⟨125, true, (3693/10000)⟩⟩, ⟨.polynomial 77, [22, 32, 18], ⟨135, true, (64749/125000)⟩⟩]
def state9 : List Endpoint := [⟨135, true, (64749/125000)⟩, ⟨125, true, (3693/10000)⟩, ⟨245, true, (408959/1000000)⟩, ⟨239, true, (8211/15625)⟩, ⟨123, true, (8903/31250)⟩, ⟨235, true, (8229/15625)⟩, ⟨89, true, (86463/200000)⟩, ⟨58, true, (444019/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 78, [23, 22, 65], ⟨356, true, (16631/40000)⟩⟩, ⟨.polynomial 79, [34, 71, 18], ⟨139, true, (452189/1000000)⟩⟩, ⟨.polynomial 80, [24, 72, 18], ⟨369, true, (46029/125000)⟩⟩, ⟨.polynomial 81, [29, 14, 19], ⟨469, true, (12423/40000)⟩⟩, ⟨.polynomial 82, [69, 22, 18], ⟨568, true, (310201/1000000)⟩⟩, ⟨.polynomial 83, [36, 22, 17], ⟨189, true, (34459/100000)⟩⟩, ⟨.polynomial 84, [20, 22, 18], ⟨689, true, (159591/500000)⟩⟩, ⟨.polynomial 85, [15, 16], ⟨378, true, (181779/1000000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (181779/1000000)⟩, ⟨689, true, (159591/500000)⟩, ⟨189, true, (34459/100000)⟩, ⟨568, true, (310201/1000000)⟩, ⟨469, true, (12423/40000)⟩, ⟨369, true, (46029/125000)⟩, ⟨139, true, (452189/1000000)⟩, ⟨356, true, (16631/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 86, [13, 60], ⟨234, true, (171433/1000000)⟩⟩, ⟨.polynomial 87, [9], ⟨345, false, (60251/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [72, 86, 53, 98, 39, 89, 74], ⟨567, true, (109713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [71, 10, 55, 96, 19, 52], ⟨368, true, (48573/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [72, 11, 56, 97, 51, 85, 81], ⟨468, true, (13553/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [22, 35, 94, 98, 48, 49, 77], ⟨569, true, (103909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [73, 2, 94, 99, 101, 21], ⟨56, true, (186911/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [74, 3, 95, 100, 99, 21], ⟨69, true, (184989/1000000)⟩⟩]
def state11 : List Endpoint := [⟨69, true, (184989/1000000)⟩, ⟨56, true, (186911/1000000)⟩, ⟨569, true, (103909/1000000)⟩, ⟨468, true, (13553/125000)⟩, ⟨368, true, (48573/250000)⟩, ⟨567, true, (109713/1000000)⟩, ⟨345, false, (60251/125000)⟩, ⟨234, true, (171433/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [75, 4, 96, 101, 77, 89], ⟨346, false, (98987/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [76, 5, 97, 102, 77, 58], ⟨356, false, (546143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,9, true⟩, [77, 6, 98, 103, 76, 58], ⟨369, false, (99451/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,8, false⟩, [78, 7, 99, 104, 75, 68], ⟨568, false, (618537/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [79, 8, 100, 105, 102, 18, 14], ⟨169, true, (48329/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [79, 18, 5, 106, 79], ⟨36, false, (116251/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [76, 45, 101, 47, 23, 22], ⟨157, true, (152847/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [77, 46, 102, 48, 99, 20, 9], ⟨679, true, (133993/1000000)⟩⟩]
def state12 : List Endpoint := [⟨679, true, (133993/1000000)⟩, ⟨157, true, (152847/1000000)⟩, ⟨36, false, (116251/500000)⟩, ⟨169, true, (48329/250000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨369, false, (99451/200000)⟩, ⟨356, false, (546143/1000000)⟩, ⟨346, false, (98987/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [77, 94, 48, 49, 26, 99, 92], ⟨457, true, (4629/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [76, 4, 101, 103, 29, 28], ⟨236, true, (34733/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [77, 5, 102, 104, 17, 100, 98], ⟨346, true, (116451/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [77, 4, 60, 50, 100, 96, 65], ⟨478, true, (25471/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [10, 17, 50, 51, 38, 85, 62], ⟨47, false, (14629/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 18, 51, 52, 116, 14], ⟨57, true, (48399/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [12, 19, 52, 53, 38, 86, 110], ⟨78, false, (155313/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [13, 20, 53, 54, 115, 66, 15], ⟨79, true, (15569/62500)⟩⟩]
def state13 : List Endpoint := [⟨79, true, (15569/62500)⟩, ⟨78, false, (155313/500000)⟩, ⟨57, true, (48399/250000)⟩, ⟨47, false, (14629/62500)⟩, ⟨478, true, (25471/250000)⟩, ⟨346, true, (116451/500000)⟩, ⟨236, true, (34733/250000)⟩, ⟨457, true, (4629/31250)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨79, true, (15569/62500)⟩, ⟨78, false, (155313/500000)⟩, ⟨57, true, (48399/250000)⟩, ⟨47, false, (14629/62500)⟩, ⟨478, true, (25471/250000)⟩, ⟨346, true, (116451/500000)⟩, ⟨236, true, (34733/250000)⟩, ⟨457, true, (4629/31250)⟩, ⟨679, true, (133993/1000000)⟩, ⟨36, false, (116251/500000)⟩, ⟨169, true, (48329/250000)⟩, ⟨568, false, (618537/1000000)⟩, ⟨369, false, (99451/200000)⟩, ⟨356, false, (546143/1000000)⟩, ⟨346, false, (98987/200000)⟩, ⟨69, true, (184989/1000000)⟩, ⟨468, true, (13553/125000)⟩, ⟨368, true, (48573/250000)⟩, ⟨567, true, (109713/1000000)⟩, ⟨345, false, (60251/125000)⟩, ⟨378, true, (181779/1000000)⟩, ⟨689, true, (159591/500000)⟩, ⟨189, true, (34459/100000)⟩, ⟨568, true, (310201/1000000)⟩, ⟨469, true, (12423/40000)⟩, ⟨369, true, (46029/125000)⟩, ⟨139, true, (452189/1000000)⟩, ⟨239, true, (8211/15625)⟩, ⟨235, true, (8229/15625)⟩, ⟨89, true, (86463/200000)⟩, ⟨34, true, (386327/1000000)⟩, ⟨168, true, (42907/250000)⟩, ⟨47, true, (15121/100000)⟩, ⟨367, true, (8223/50000)⟩, ⟨357, true, (31663/200000)⟩, ⟨46, true, (11743/125000)⟩, ⟨59, true, (22019/200000)⟩, ⟨18, true, (28919/200000)⟩, ⟨148, true, (140657/1000000)⟩, ⟨48, true, (62253/500000)⟩, ⟨389, true, (184903/1000000)⟩, ⟨358, true, (146931/1000000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨239, false, (697681/1000000)⟩, ⟨235, false, (697681/1000000)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (267430528869/1100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 35, 37, 38, 42, 47, 53, 54, 55, 66, 67, 69, 70, 71, 72, 73, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 120, 121] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [13, 18, 33, 34, 26, 58, 10], ⟨179, true, (38847/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [13, 9, 63, 34, 10, 54], ⟨37, false, (470531/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,1, true⟩, [14, 10, 64, 35, 78, 75, 74], ⟨17, true, (1789/12500)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,6, true⟩, [15, 11, 65, 36, 78, 45], ⟨67, false, (66703/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,1, false⟩, [16, 12, 66, 37, 67, 49], ⟨137, false, (357627/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [17, 13, 67, 38, 69, 29], ⟨479, true, (123597/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [18, 14, 68, 39, 47, 29, 62], ⟨578, true, (74077/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 8,9, false⟩, [19, 15, 69, 40, 47, 28], ⟨789, true, (1369/12500)⟩⟩]
def state14 : List Endpoint := [⟨789, true, (1369/12500)⟩, ⟨578, true, (74077/500000)⟩, ⟨479, true, (123597/1000000)⟩, ⟨137, false, (357627/1000000)⟩, ⟨67, false, (66703/500000)⟩, ⟨17, true, (1789/12500)⟩, ⟨37, false, (470531/1000000)⟩, ⟨179, true, (38847/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [51, 7, 2, 67, 38, 84, 82], ⟨37, true, (49569/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [52, 8, 3, 68, 44, 82, 24], ⟨67, true, (2757/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [53, 9, 4, 69, 49, 47, 39], ⟨78, true, (186027/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [54, 10, 5, 70, 77, 37], ⟨137, true, (32401/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [55, 11, 6, 71, 17, 75, 37], ⟨367, true, (98679/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [56, 12, 7, 72, 56], ⟨479, false, (54607/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [57, 13, 8, 73, 52, 36], ⟨178, true, (23481/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [58, 14, 9, 74, 31, 46, 36], ⟨678, true, (81317/500000)⟩⟩]
def state15 : List Endpoint := [⟨678, true, (81317/500000)⟩, ⟨178, true, (23481/200000)⟩, ⟨479, false, (54607/250000)⟩, ⟨367, true, (98679/500000)⟩, ⟨137, true, (32401/125000)⟩, ⟨78, true, (186027/1000000)⟩, ⟨67, true, (2757/25000)⟩, ⟨37, true, (49569/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 3,4, true⟩, [27, 0, 9, 34, 35, 30, 81], ⟨347, false, (96813/250000)⟩⟩, ⟨.polynomial 88, [15, 0], ⟨34, false, (84033/125000)⟩⟩, ⟨.polynomial 89, [8, 26], ⟨39, true, (751123/1000000)⟩⟩, ⟨.polynomial 89, [72, 9], ⟨679, false, (168593/1000000)⟩⟩, ⟨.polynomial 90, [97, 10, 88], ⟨27, true, (7407/25000)⟩⟩, ⟨.polynomial 1, [96, 56, 26], ⟨34, true, (209923/500000)⟩⟩, ⟨.polynomial 91, [13, 24, 56], ⟨35, true, (748463/1000000)⟩⟩, ⟨.polynomial 92, [98, 13, 10], ⟨37, true, (200319/500000)⟩⟩]
def state16 : List Endpoint := [⟨37, true, (200319/500000)⟩, ⟨35, true, (748463/1000000)⟩, ⟨34, true, (209923/500000)⟩, ⟨27, true, (7407/25000)⟩, ⟨679, false, (168593/1000000)⟩, ⟨39, true, (751123/1000000)⟩, ⟨34, false, (84033/125000)⟩, ⟨347, false, (96813/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 92, [22, 99, 14], ⟨367, false, (267251/1000000)⟩⟩, ⟨.polynomial 93, [100, 96, 42], ⟨38, true, (95073/250000)⟩⟩, ⟨.polynomial 3, [79, 26, 88], ⟨37, false, (443619/1000000)⟩⟩, ⟨.polynomial 3, [80, 3, 89], ⟨79, false, (58417/200000)⟩⟩, ⟨.polynomial 94, [60, 30, 35], ⟨45, true, (246467/500000)⟩⟩, ⟨.polynomial 95, [61, 29, 23], ⟨49, true, (523911/1000000)⟩⟩, ⟨.polynomial 96, [32, 19, 23], ⟨58, true, (527777/1000000)⟩⟩, ⟨.polynomial 97, [20, 31, 23], ⟨89, true, (544651/1000000)⟩⟩]
def state17 : List Endpoint := [⟨89, true, (544651/1000000)⟩, ⟨58, true, (527777/1000000)⟩, ⟨49, true, (523911/1000000)⟩, ⟨45, true, (246467/500000)⟩, ⟨79, false, (58417/200000)⟩, ⟨37, false, (443619/1000000)⟩, ⟨38, true, (95073/250000)⟩, ⟨367, false, (267251/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨89, true, (544651/1000000)⟩, ⟨58, true, (527777/1000000)⟩, ⟨49, true, (523911/1000000)⟩, ⟨45, true, (246467/500000)⟩, ⟨79, false, (58417/200000)⟩, ⟨37, false, (443619/1000000)⟩, ⟨38, true, (95073/250000)⟩, ⟨367, false, (267251/1000000)⟩, ⟨37, true, (200319/500000)⟩, ⟨35, true, (748463/1000000)⟩, ⟨34, true, (209923/500000)⟩, ⟨27, true, (7407/25000)⟩, ⟨679, false, (168593/1000000)⟩, ⟨39, true, (751123/1000000)⟩, ⟨34, false, (84033/125000)⟩, ⟨178, true, (23481/200000)⟩, ⟨479, false, (54607/250000)⟩, ⟨137, true, (32401/125000)⟩, ⟨67, true, (2757/25000)⟩, ⟨789, true, (1369/12500)⟩, ⟨137, false, (357627/1000000)⟩, ⟨67, false, (66703/500000)⟩, ⟨17, true, (1789/12500)⟩, ⟨179, true, (38847/200000)⟩, ⟨79, true, (15569/62500)⟩, ⟨78, false, (155313/500000)⟩, ⟨47, false, (14629/62500)⟩, ⟨478, true, (25471/250000)⟩, ⟨236, true, (34733/250000)⟩, ⟨679, true, (133993/1000000)⟩, ⟨369, false, (99451/200000)⟩, ⟨356, false, (546143/1000000)⟩, ⟨567, true, (109713/1000000)⟩, ⟨345, false, (60251/125000)⟩, ⟨378, true, (181779/1000000)⟩, ⟨239, true, (8211/15625)⟩, ⟨235, true, (8229/15625)⟩, ⟨47, true, (15121/100000)⟩, ⟨357, true, (31663/200000)⟩, ⟨59, true, (22019/200000)⟩, ⟨69, false, (291561/1000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨239, false, (697681/1000000)⟩, ⟨235, false, (697681/1000000)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (267430528869/1100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 22, 24, 27, 28, 29, 31, 32, 33, 35, 36, 38, 40, 44, 45, 50, 51, 52, 59, 60, 64, 66, 68, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109, 110] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 98, [28, 66, 60], ⟨123, true, (81233/250000)⟩⟩, ⟨.polynomial 5, [18, 60, 24], ⟨139, true, (546443/1000000)⟩⟩, ⟨.polynomial 99, [17, 25, 21], ⟨189, true, (10529/25000)⟩⟩, ⟨.polynomial 100, [13, 72, 74, 5, 54], ⟨14, true, (14733/62500)⟩⟩, ⟨.polynomial 101, [18, 25, 74, 41, 12], ⟨46, false, (188753/1000000)⟩⟩, ⟨.polynomial 102, [19, 30, 11, 42, 13], ⟨48, false, (75539/200000)⟩⟩, ⟨.polynomial 6, [15, 75, 77, 45, 57], ⟨15, true, (127683/1000000)⟩⟩, ⟨.polynomial 103, [59, 11, 15, 46, 20], ⟨57, false, (67879/250000)⟩⟩]
def state18 : List Endpoint := [⟨57, false, (67879/250000)⟩, ⟨15, true, (127683/1000000)⟩, ⟨48, false, (75539/200000)⟩, ⟨46, false, (188753/1000000)⟩, ⟨14, true, (14733/62500)⟩, ⟨189, true, (10529/25000)⟩, ⟨139, true, (546443/1000000)⟩, ⟨123, true, (81233/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 104, [79, 26, 78, 30, 13], ⟨16, true, (621/6250)⟩⟩, ⟨.polynomial 105, [79, 33, 22, 27, 14], ⟨69, true, (7467/31250)⟩⟩, ⟨.polynomial 9, [80, 10, 23, 78, 50], ⟨38, true, (103329/250000)⟩⟩, ⟨.polynomial 10, [10, 75, 46, 77, 56], ⟨236, true, (29159/200000)⟩⟩, ⟨.polynomial 12, [22, 71, 20, 73, 63], ⟨347, true, (173659/1000000)⟩⟩, ⟨.polynomial 13, [2, 74, 26, 75, 27], ⟨389, true, (253381/1000000)⟩⟩, ⟨.polynomial 106, [85, 0, 3, 12, 65], ⟨138, true, (377419/1000000)⟩⟩, ⟨.polynomial 16, [25, 73, 18, 77, 48], ⟨48, true, (88057/500000)⟩⟩]
def state19 : List Endpoint := [⟨48, true, (88057/500000)⟩, ⟨138, true, (377419/1000000)⟩, ⟨389, true, (253381/1000000)⟩, ⟨347, true, (173659/1000000)⟩, ⟨236, true, (29159/200000)⟩, ⟨38, true, (103329/250000)⟩, ⟨69, true, (7467/31250)⟩, ⟨16, true, (621/6250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [26, 74, 19, 78, 10], ⟨345, true, (112377/500000)⟩⟩, ⟨.polynomial 107, [13, 44, 1, 73, 43], ⟨148, true, (172583/1000000)⟩⟩, ⟨.polynomial 108, [27, 75, 57, 1, 68], ⟨359, true, (141771/1000000)⟩⟩, ⟨.polynomial 109, [90, 34, 41, 4, 39], ⟨18, true, (242633/1000000)⟩⟩, ⟨.polynomial 110, [83, 43, 18, 76, 61], ⟨137, true, (276543/1000000)⟩⟩, ⟨.polynomial 111, [77, 18, 3, 44, 62], ⟨178, true, (143751/1000000)⟩⟩, ⟨.polynomial 112, [33, 76, 46, 89, 14], ⟨279, true, (37361/200000)⟩⟩, ⟨.polynomial 113, [31, 79, 45, 10, 43], ⟨47, true, (86841/500000)⟩⟩]
def state20 : List Endpoint := [⟨47, true, (86841/500000)⟩, ⟨279, true, (37361/200000)⟩, ⟨178, true, (143751/1000000)⟩, ⟨137, true, (276543/1000000)⟩, ⟨18, true, (242633/1000000)⟩, ⟨359, true, (141771/1000000)⟩, ⟨148, true, (172583/1000000)⟩, ⟨345, true, (112377/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 113, [50, 44, 32, 80, 46], ⟨347, false, (324541/1000000)⟩⟩, ⟨.polynomial 114, [33, 52, 1, 59, 50], ⟨347, true, (116523/500000)⟩⟩, ⟨.polynomial 114, [51, 1, 34, 53, 2], ⟨378, false, (69083/200000)⟩⟩, ⟨.polynomial 115, [3, 86, 51, 1, 32], ⟨479, true, (20909/125000)⟩⟩, ⟨.polynomial 116, [36, 60, 46, 66, 35], ⟨57, true, (229799/1000000)⟩⟩, ⟨.polynomial 116, [37, 61, 47, 67, 21], ⟨367, true, (226189/1000000)⟩⟩, ⟨.polynomial 117, [38, 84, 1, 89, 34], ⟨357, true, (200731/1000000)⟩⟩, ⟨.polynomial 118, [39, 9, 53, 65, 51], ⟨78, true, (116893/500000)⟩⟩]
def state21 : List Endpoint := [⟨78, true, (116893/500000)⟩, ⟨357, true, (200731/1000000)⟩, ⟨367, true, (226189/1000000)⟩, ⟨57, true, (229799/1000000)⟩, ⟨479, true, (20909/125000)⟩, ⟨378, false, (69083/200000)⟩, ⟨347, true, (116523/500000)⟩, ⟨347, false, (324541/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 119, [54, 59, 0, 88, 58], ⟨178, true, (155187/1000000)⟩⟩, ⟨.polynomial 120, [55, 5, 57, 89, 59], ⟨179, true, (40251/200000)⟩⟩, ⟨.polynomial 121, [10, 63, 52, 6, 38], ⟨467, true, (142831/1000000)⟩⟩, ⟨.polynomial 122, [53, 89, 59, 67, 27], ⟨679, true, (13843/100000)⟩⟩, ⟨.polynomial 123, [58, 0, 54, 2, 40], ⟨167, true, (17977/125000)⟩⟩, ⟨.polynomial 124, [11, 69, 6, 2, 44], ⟨457, true, (4059/20000)⟩⟩, ⟨.polynomial 125, [12, 1, 8, 94, 58], ⟨467, true, (19067/125000)⟩⟩, ⟨.polynomial 126, [13, 3, 98, 0, 46], ⟨479, true, (173793/1000000)⟩⟩]
def state22 : List Endpoint := [⟨479, true, (173793/1000000)⟩, ⟨467, true, (19067/125000)⟩, ⟨457, true, (4059/20000)⟩, ⟨167, true, (17977/125000)⟩, ⟨679, true, (13843/100000)⟩, ⟨467, true, (142831/1000000)⟩, ⟨179, true, (40251/200000)⟩, ⟨178, true, (155187/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨479, true, (173793/1000000)⟩, ⟨467, true, (19067/125000)⟩, ⟨457, true, (4059/20000)⟩, ⟨167, true, (17977/125000)⟩, ⟨679, true, (13843/100000)⟩, ⟨179, true, (40251/200000)⟩, ⟨178, true, (155187/1000000)⟩, ⟨357, true, (200731/1000000)⟩, ⟨367, true, (226189/1000000)⟩, ⟨57, true, (229799/1000000)⟩, ⟨378, false, (69083/200000)⟩, ⟨347, true, (116523/500000)⟩, ⟨47, true, (86841/500000)⟩, ⟨279, true, (37361/200000)⟩, ⟨137, true, (276543/1000000)⟩, ⟨18, true, (242633/1000000)⟩, ⟨359, true, (141771/1000000)⟩, ⟨345, true, (112377/500000)⟩, ⟨138, true, (377419/1000000)⟩, ⟨389, true, (253381/1000000)⟩, ⟨236, true, (29159/200000)⟩, ⟨38, true, (103329/250000)⟩, ⟨69, true, (7467/31250)⟩, ⟨16, true, (621/6250)⟩, ⟨15, true, (127683/1000000)⟩, ⟨46, false, (188753/1000000)⟩, ⟨58, true, (527777/1000000)⟩, ⟨79, false, (58417/200000)⟩, ⟨37, false, (443619/1000000)⟩, ⟨367, false, (267251/1000000)⟩, ⟨37, true, (200319/500000)⟩, ⟨35, true, (748463/1000000)⟩, ⟨34, true, (209923/500000)⟩, ⟨679, false, (168593/1000000)⟩, ⟨39, true, (751123/1000000)⟩, ⟨479, false, (54607/250000)⟩, ⟨67, true, (2757/25000)⟩, ⟨137, false, (357627/1000000)⟩, ⟨67, false, (66703/500000)⟩, ⟨78, false, (155313/500000)⟩, ⟨478, true, (25471/250000)⟩, ⟨369, false, (99451/200000)⟩, ⟨356, false, (546143/1000000)⟩, ⟨567, true, (109713/1000000)⟩, ⟨378, true, (181779/1000000)⟩, ⟨239, true, (8211/15625)⟩, ⟨235, true, (8229/15625)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨239, false, (697681/1000000)⟩, ⟨235, false, (697681/1000000)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 13, 14, 16, 17, 19, 20, 21, 23, 25, 26, 28, 29, 30, 31, 33, 35, 41, 44, 45, 47, 48, 49, 50, 52, 53, 56, 58, 60, 61, 65, 67, 70, 71, 72, 74, 75, 76, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 126, [29, 35, 63, 1, 4], ⟨347, false, (159609/500000)⟩⟩, ⟨.polynomial 127, [8, 4, 15, 44, 30], ⟨157, true, (221547/1000000)⟩⟩, ⟨.polynomial 128, [10, 8, 46, 5, 39], ⟨678, true, (171251/1000000)⟩⟩, ⟨.polynomial 129, [47, 7, 66, 0, 32], ⟨789, true, (123/800)⟩⟩, ⟨.polynomial 130, [65, 0, 44, 9, 39], ⟨178, true, (31867/200000)⟩⟩, ⟨.polynomial 131, [26, 67, 31, 69, 55], ⟨48, true, (186801/1000000)⟩⟩, ⟨.polynomial 132, [0, 1, 21, 46, 45], ⟨148, true, (175401/1000000)⟩⟩, ⟨.polynomial 133, [41, 73, 29, 52, 48], ⟨29, true, (196499/500000)⟩⟩]
def state23 : List Endpoint := [⟨29, true, (196499/500000)⟩, ⟨148, true, (175401/1000000)⟩, ⟨48, true, (186801/1000000)⟩, ⟨178, true, (31867/200000)⟩, ⟨789, true, (123/800)⟩, ⟨678, true, (171251/1000000)⟩, ⟨157, true, (221547/1000000)⟩, ⟨347, false, (159609/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 134, [0, 71, 42, 21, 59], ⟨79, true, (507/2000)⟩⟩, ⟨.polynomial 134, [1, 72, 43, 22, 36], ⟨239, true, (151379/250000)⟩⟩, ⟨.polynomial 134, [37, 61, 2, 73, 44], ⟨279, false, (44529/200000)⟩⟩, ⟨.polynomial 135, [33, 24, 2, 77, 44], ⟨29, true, (25287/62500)⟩⟩, ⟨.polynomial 135, [34, 25, 3, 78, 70], ⟨679, true, (142833/1000000)⟩⟩, ⟨.polynomial 23, [47, 73, 83, 29, 62], ⟨59, true, (60173/500000)⟩⟩, ⟨.polynomial 136, [41, 55, 36, 77, 48], ⟨679, false, (163781/1000000)⟩⟩, ⟨.polynomial 137, [1, 2, 37, 74, 42], ⟨569, true, (13493/100000)⟩⟩]
def state24 : List Endpoint := [⟨569, true, (13493/100000)⟩, ⟨679, false, (163781/1000000)⟩, ⟨59, true, (60173/500000)⟩, ⟨679, true, (142833/1000000)⟩, ⟨29, true, (25287/62500)⟩, ⟨279, false, (44529/200000)⟩, ⟨239, true, (151379/250000)⟩, ⟨79, true, (507/2000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 138, [82, 75, 29, 0, 1], ⟨259, true, (103353/500000)⟩⟩, ⟨.polynomial 139, [1, 91, 83, 48, 0, 88, 73], ⟨256, true, (64513/500000)⟩⟩, ⟨.polynomial 25, [86, 52, 77, 92, 1, 48, 75], ⟨279, true, (37991/200000)⟩⟩, ⟨.polynomial 140, [17, 51, 80, 50, 21, 91, 67], ⟨37, true, (202369/500000)⟩⟩, ⟨.polynomial 141, [67, 48, 81, 54, 20, 92, 52], ⟨179, false, (31553/125000)⟩⟩, ⟨.polynomial 142, [16, 55, 17, 93, 26, 42, 49], ⟨189, true, (110797/200000)⟩⟩, ⟨.polynomial 26, [59, 77, 83, 53, 33, 46, 31], ⟨134, false, (301663/500000)⟩⟩, ⟨.polynomial 26, [88, 32, 84, 54, 34, 47, 78], ⟨137, true, (307551/1000000)⟩⟩]
def state25 : List Endpoint := [⟨137, true, (307551/1000000)⟩, ⟨134, false, (301663/500000)⟩, ⟨189, true, (110797/200000)⟩, ⟨179, false, (31553/125000)⟩, ⟨37, true, (202369/500000)⟩, ⟨279, true, (37991/200000)⟩, ⟨256, true, (64513/500000)⟩, ⟨259, true, (103353/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨137, true, (307551/1000000)⟩, ⟨134, false, (301663/500000)⟩, ⟨189, true, (110797/200000)⟩, ⟨179, false, (31553/125000)⟩, ⟨37, true, (202369/500000)⟩, ⟨279, true, (37991/200000)⟩, ⟨256, true, (64513/500000)⟩, ⟨259, true, (103353/500000)⟩, ⟨59, true, (60173/500000)⟩, ⟨29, true, (25287/62500)⟩, ⟨279, false, (44529/200000)⟩, ⟨239, true, (151379/250000)⟩, ⟨148, true, (175401/1000000)⟩, ⟨48, true, (186801/1000000)⟩, ⟨178, true, (31867/200000)⟩, ⟨157, true, (221547/1000000)⟩, ⟨347, false, (159609/500000)⟩, ⟨457, true, (4059/20000)⟩, ⟨357, true, (200731/1000000)⟩, ⟨367, true, (226189/1000000)⟩, ⟨57, true, (229799/1000000)⟩, ⟨378, false, (69083/200000)⟩, ⟨347, true, (116523/500000)⟩, ⟨47, true, (86841/500000)⟩, ⟨345, true, (112377/500000)⟩, ⟨138, true, (377419/1000000)⟩, ⟨389, true, (253381/1000000)⟩, ⟨236, true, (29159/200000)⟩, ⟨38, true, (103329/250000)⟩, ⟨69, true, (7467/31250)⟩, ⟨16, true, (621/6250)⟩, ⟨15, true, (127683/1000000)⟩, ⟨46, false, (188753/1000000)⟩, ⟨79, false, (58417/200000)⟩, ⟨367, false, (267251/1000000)⟩, ⟨35, true, (748463/1000000)⟩, ⟨39, true, (751123/1000000)⟩, ⟨67, true, (2757/25000)⟩, ⟨137, false, (357627/1000000)⟩, ⟨67, false, (66703/500000)⟩, ⟨78, false, (155313/500000)⟩, ⟨478, true, (25471/250000)⟩, ⟨356, false, (546143/1000000)⟩, ⟨567, true, (109713/1000000)⟩, ⟨378, true, (181779/1000000)⟩, ⟨235, true, (8229/15625)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨235, false, (697681/1000000)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨579, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 17, 18, 19, 22, 23, 26, 31, 32, 33, 34, 35, 36, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 53, 55, 58, 60, 61, 62, 63, 64, 66, 67, 68, 70, 72, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 143, [14, 35, 44, 31, 25, 20, 38], ⟨58, true, (320441/500000)⟩⟩, ⟨.polynomial 144, [45, 9, 27, 21, 57, 0, 53], ⟨789, true, (82253/500000)⟩⟩, ⟨.polynomial 145, [56, 1, 43, 33, 14, 22, 52], ⟨178, true, (169669/1000000)⟩⟩, ⟨.polynomial 146, [0, 11, 1, 34, 5, 23, 6], ⟨58, true, (334217/500000)⟩⟩, ⟨.polynomial 147, [47, 67, 23, 35, 22, 34, 46], ⟨17, true, (145447/1000000)⟩⟩, ⟨.polynomial 148, [64, 34, 58, 69, 12, 42, 15], ⟨56, true, (241039/1000000)⟩⟩, ⟨.polynomial 149, [30, 66, 61, 68, 63, 0, 38], ⟨358, true, (275321/1000000)⟩⟩, ⟨.polynomial 150, [8, 46, 61, 69, 29, 37, 7], ⟨46, false, (39573/250000)⟩⟩]
def state26 : List Endpoint := [⟨46, false, (39573/250000)⟩, ⟨358, true, (275321/1000000)⟩, ⟨56, true, (241039/1000000)⟩, ⟨17, true, (145447/1000000)⟩, ⟨58, true, (334217/500000)⟩, ⟨178, true, (169669/1000000)⟩, ⟨789, true, (82253/500000)⟩, ⟨58, true, (320441/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 151, [30, 68, 49, 70, 65, 45, 0], ⟨378, true, (26157/100000)⟩⟩, ⟨.polynomial 151, [31, 69, 50, 71, 66, 46, 30], ⟨46, true, (29967/250000)⟩⟩, ⟨.polynomial 152, [10, 70, 7, 72, 1, 40, 49], ⟨138, true, (105499/200000)⟩⟩, ⟨.polynomial 153, [57, 50, 26, 1, 65, 5, 41], ⟨457, false, (58607/250000)⟩⟩, ⟨.polynomial 154, [67, 16, 5, 35, 69, 32, 52], ⟨345, true, (343919/1000000)⟩⟩, ⟨.polynomial 155, [25, 17, 2, 36, 70, 8, 53], ⟨134, true, (56703/100000)⟩⟩, ⟨.polynomial 155, [26, 18, 3, 37, 71, 9, 15], ⟨78, true, (291939/1000000)⟩⟩, ⟨.polynomial 156, [60, 75, 21, 43, 42, 11, 57], ⟨28, true, (45721/125000)⟩⟩]
def state27 : List Endpoint := [⟨28, true, (45721/125000)⟩, ⟨78, true, (291939/1000000)⟩, ⟨134, true, (56703/100000)⟩, ⟨345, true, (343919/1000000)⟩, ⟨457, false, (58607/250000)⟩, ⟨138, true, (105499/200000)⟩, ⟨46, true, (29967/250000)⟩, ⟨378, true, (26157/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨28, true, (45721/125000)⟩, ⟨78, true, (291939/1000000)⟩, ⟨134, true, (56703/100000)⟩, ⟨345, true, (343919/1000000)⟩, ⟨457, false, (58607/250000)⟩, ⟨279, true, (37991/200000)⟩, ⟨59, true, (60173/500000)⟩, ⟨29, true, (25287/62500)⟩, ⟨239, true, (151379/250000)⟩, ⟨48, true, (186801/1000000)⟩, ⟨347, false, (159609/500000)⟩, ⟨457, true, (4059/20000)⟩, ⟨357, true, (200731/1000000)⟩, ⟨236, true, (29159/200000)⟩, ⟨38, true, (103329/250000)⟩, ⟨79, false, (58417/200000)⟩, ⟨367, false, (267251/1000000)⟩, ⟨39, true, (751123/1000000)⟩, ⟨137, false, (357627/1000000)⟩, ⟨235, true, (8229/15625)⟩, ⟨235, false, (697681/1000000)⟩, ⟨89, false, (10918456369/13750000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 21, 24, 25, 27, 29, 32, 33, 34, 43, 44, 49, 50, 52, 54, 61, 63, 64, 65, 67, 70, 72, 74, 75, 76, 77] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 157, [19, 1, 12, 0, 27, 14, 22], ⟨237, true, (82333/250000)⟩⟩, ⟨.polynomial 158, [14, 2, 27, 15, 0, 29, 17], ⟨28, true, (83539/200000)⟩⟩, ⟨.polynomial 159, [27, 0, 7, 16, 10, 3, 23], ⟨237, true, (370409/1000000)⟩⟩, ⟨.polynomial 160, [6, 4, 14, 17, 15, 12, 25], ⟨347, true, (274989/1000000)⟩⟩, ⟨.polynomial 32, [16, 11, 31, 21, 1, 10, 24], ⟨79, true, (280423/1000000)⟩⟩, ⟨.polynomial 32, [25, 20, 17, 12, 32, 22, 2], ⟨59, false, (17789/125000)⟩⟩, ⟨.polynomial 161, [10, 29, 16, 0, 9, 1, 18], ⟨49, false, (663481/1000000)⟩⟩, ⟨.polynomial 33, [25, 0, 31, 24, 3, 36, 2], ⟨134, false, (101169/200000)⟩⟩]
def state28 : List Endpoint := [⟨134, false, (101169/200000)⟩, ⟨49, false, (663481/1000000)⟩, ⟨59, false, (17789/125000)⟩, ⟨79, true, (280423/1000000)⟩, ⟨347, true, (274989/1000000)⟩, ⟨237, true, (370409/1000000)⟩, ⟨28, true, (83539/200000)⟩, ⟨237, true, (82333/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS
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
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  exact false_of_endpoints (index := areaIndex (3,4,1))
    (l := 10) (u := 0) (low := (56703/100000)) (high := (101169/200000))
    hstate28 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmmpm
