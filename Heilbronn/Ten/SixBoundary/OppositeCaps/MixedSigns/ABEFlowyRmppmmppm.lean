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

/-! The scalar contradiction of the AB/EF route Rmppmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmmppm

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb20 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: tb13
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht13 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (377775112643/500000000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨389, false, (8127996693/13750000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (470939904959/687500000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨135, false, (424619/500000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (697681/1000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨13, false, (256304699209/500000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨24, false, (155507116647/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93820853121/500000000000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨345, true, (75381/500000)⟩, ⟨289, true, (5332608766999/24200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8700651963/25000000000)⟩, ⟨249, true, (1921209993739/5500000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨237, true, (1748010057/15625000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (3429549192871/11000000000000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (377775112643/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((377775112643/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (347643047/687500000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,5,1) true (6024788613/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((6024788613/7812500000))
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
    cap_seed hs (2,3,5) true (697681/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((697681/1000000))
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
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (75381/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-75381/500000))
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
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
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
def rel : Relation := Relation.plucker ⟨2,0,6,8,9⟩
def clause : Clause := [[(-1,[26, 289]), (-1,[28, 269]), (1,[29, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(-1,[147, 259]), (1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 4 1 6
def clause : Clause := [[(-1,[14, 269]), (1,[146, 29]), (-1,[16, 249]), (-1,[46, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 5 6 7 8
def clause : Clause := [[(-1,[567, 148]), (1,[678, 145]), (-1,[578, 146]), (-1,[568, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [[(-1,[23, 569]), (-1,[235, 69]), (-1,[35, 269]), (1,[25, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,3,6,7,8⟩
def clause : Clause := [[(1,[356, 578]), (-1,[357, 568]), (-1,[358, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [[(1,[134, 89]), (-1,[149, 38]), (-1,[139, 48]), (-1,[349, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 5 0 2 8 9
def clause : Clause := [[(-1,[28, 359]), (1,[289, 35]), (-1,[89, 235]), (-1,[29, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (-1,[147, 235]), (-1,[127, 345]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [[(-1,[34, 68]), (-1,[36, 48]), (1,[38, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨0,3,4,1,9⟩
def clause : Clause := [[(-1,[34, 19]), (-1,[13, 49]), (1,[39, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨5,3,4,6,7⟩
def clause : Clause := [[(-1,[345, 567]), (1,[356, 457]), (-1,[357, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 6 3 4 7 8
def clause : Clause := [[(-1,[347, 68]), (-1,[478, 36]), (1,[378, 46]), (-1,[348, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [[(-1,[27, 358]), (1,[278, 35]), (-1,[78, 235]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨2,3,5,1,9⟩
def clause : Clause := [[(-1,[235, 129]), (-1,[123, 259]), (1,[239, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(-1,[356, 78]), (-1,[567, 38]), (1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 5 6 4 1 7 8
def clause : Clause := [[(-1,[147, 568]), (1,[178, 456]), (-1,[478, 156]), (-1,[148, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.1
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    signed_clause hs C86.terms (by
      have h := p.upper_area.2
      norm_num [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [77, 74, 49], ⟨34, true, (373641/1000000)⟩⟩, ⟨.polynomial 1, [20, 78, 67], ⟨368, false, (76047/200000)⟩⟩, ⟨.polynomial 2, [65, 60, 46], ⟨235, true, (18617/62500)⟩⟩, ⟨.polynomial 3, [81, 74, 79, 75, 24], ⟨18, true, (132981/1000000)⟩⟩, ⟨.polynomial 4, [83, 72, 82, 74, 22], ⟨15, true, (57583/500000)⟩⟩, ⟨.polynomial 5, [84, 71, 82, 76, 24], ⟨56, true, (165191/1000000)⟩⟩, ⟨.polynomial 6, [87, 58, 86, 59, 29], ⟨268, true, (24311/250000)⟩⟩, ⟨.polynomial 7, [69, 60, 67, 63, 17], ⟨246, true, (149181/1000000)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (149181/1000000)⟩, ⟨268, true, (24311/250000)⟩, ⟨56, true, (165191/1000000)⟩, ⟨15, true, (57583/500000)⟩, ⟨18, true, (132981/1000000)⟩, ⟨235, true, (18617/62500)⟩, ⟨368, false, (76047/200000)⟩, ⟨34, true, (373641/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [87, 56, 84, 59, 30], ⟨358, true, (35077/250000)⟩⟩, ⟨.polynomial 9, [8, 46, 84, 57, 18], ⟨48, true, (62253/500000)⟩⟩, ⟨.polynomial 10, [72, 43, 70, 46, 11], ⟨247, true, (160041/1000000)⟩⟩, ⟨.polynomial 11, [61, 48, 59, 50, 20], ⟨148, true, (140657/1000000)⟩⟩, ⟨.polynomial 12, [62, 45, 59, 48, 13], ⟨347, true, (67801/500000)⟩⟩, ⟨.polynomial 13, [96, 57, 92, 71, 28], ⟨57, true, (129699/1000000)⟩⟩, ⟨.polynomial 14, [93, 46, 9, 57, 21], ⟨59, true, (22767/200000)⟩⟩, ⟨.polynomial 15, [12, 47, 74, 58, 22], ⟨259, true, (36739/250000)⟩⟩]
def state1 : List Endpoint := [⟨259, true, (36739/250000)⟩, ⟨59, true, (22767/200000)⟩, ⟨57, true, (129699/1000000)⟩, ⟨347, true, (67801/500000)⟩, ⟨148, true, (140657/1000000)⟩, ⟨247, true, (160041/1000000)⟩, ⟨48, true, (62253/500000)⟩, ⟨358, true, (35077/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [94, 51, 84, 66, 20], ⟨14, true, (21823/125000)⟩⟩, ⟨.polynomial 17, [46, 101, 70, 96, 1, 94, 35], ⟨256, true, (22109/200000)⟩⟩, ⟨.polynomial 18, [74, 91, 71, 1, 73, 92, 44], ⟨169, true, (109529/1000000)⟩⟩, ⟨.polynomial 19, [69, 5, 55, 98, 6, 14, 36], ⟨137, true, (209761/1000000)⟩⟩, ⟨.polynomial 20, [55, 101, 75, 94, 80, 89, 33], ⟨69, true, (101561/1000000)⟩⟩, ⟨.polynomial 21, [71, 87, 9, 98, 69, 90, 26], ⟨46, true, (11743/125000)⟩⟩, ⟨.polynomial 22, [99, 79, 88, 19, 98, 4, 47], ⟨368, true, (136693/1000000)⟩⟩, ⟨.polynomial 23, [59, 80, 57, 82, 11, 81, 37], ⟨178, true, (10347/100000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (10347/100000)⟩, ⟨368, true, (136693/1000000)⟩, ⟨46, true, (11743/125000)⟩, ⟨69, true, (101561/1000000)⟩, ⟨137, true, (209761/1000000)⟩, ⟨169, true, (109529/1000000)⟩, ⟨256, true, (22109/200000)⟩, ⟨14, true, (21823/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [60, 8, 57, 83, 59, 82, 38], ⟨179, true, (104319/1000000)⟩⟩, ⟨.polynomial 25, [104, 78, 68, 106, 10, 89, 43], ⟨256, true, (402/3125)⟩⟩, ⟨.polynomial 26, [9, 79, 95, 86, 4, 81, 49], ⟨146, true, (156907/1000000)⟩⟩, ⟨.polynomial 27, [24, 63, 71, 89, 85, 77, 29], ⟨237, true, (109623/500000)⟩⟩, ⟨.polynomial 28, [86, 16, 56, 90, 85, 64, 30], ⟨278, true, (2523/15625)⟩⟩, ⟨.polynomial 29, [87, 64, 56, 91, 13, 65, 31], ⟨279, true, (162553/1000000)⟩⟩, ⟨.polynomial 30, [75, 66, 61, 80, 74, 3, 32], ⟨367, true, (1919/12500)⟩⟩, ⟨.polynomial 31, [62, 19, 59, 4, 61, 67, 33], ⟨678, true, (19797/200000)⟩⟩]
def state3 : List Endpoint := [⟨678, true, (19797/200000)⟩, ⟨367, true, (1919/12500)⟩, ⟨279, true, (162553/1000000)⟩, ⟨278, true, (2523/15625)⟩, ⟨237, true, (109623/500000)⟩, ⟨146, true, (156907/1000000)⟩, ⟨256, true, (402/3125)⟩, ⟨179, true, (104319/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [111, 68, 27, 19, 110, 70, 39], ⟨47, true, (62471/500000)⟩⟩, ⟨.polynomial 33, [95, 60, 68, 91, 88, 71, 45], ⟨157, true, (126887/1000000)⟩⟩, ⟨.polynomial 34, [80, 101, 29, 3, 112, 65, 55], ⟨167, true, (107203/1000000)⟩⟩, ⟨.polynomial 35, [81, 101, 30, 12, 113, 65, 56], ⟨168, true, (41507/250000)⟩⟩, ⟨.polynomial 36, [115, 12, 31, 77, 114, 64, 43], ⟨78, true, (127721/1000000)⟩⟩, ⟨.polynomial 37, [118, 103, 30], ⟨28, true, (70811/250000)⟩⟩, ⟨.polynomial 38, [59, 24, 82], ⟨37, false, (626539/1000000)⟩⟩, ⟨.polynomial 39, [116, 106, 8], ⟨37, true, (1061/3125)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (1061/3125)⟩, ⟨37, false, (626539/1000000)⟩, ⟨28, true, (70811/250000)⟩, ⟨78, true, (127721/1000000)⟩, ⟨168, true, (41507/250000)⟩, ⟨167, true, (107203/1000000)⟩, ⟨157, true, (126887/1000000)⟩, ⟨47, true, (62471/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨37, true, (1061/3125)⟩, ⟨37, false, (626539/1000000)⟩, ⟨28, true, (70811/250000)⟩, ⟨78, true, (127721/1000000)⟩, ⟨168, true, (41507/250000)⟩, ⟨167, true, (107203/1000000)⟩, ⟨157, true, (126887/1000000)⟩, ⟨47, true, (62471/500000)⟩, ⟨678, true, (19797/200000)⟩, ⟨279, true, (162553/1000000)⟩, ⟨278, true, (2523/15625)⟩, ⟨237, true, (109623/500000)⟩, ⟨256, true, (402/3125)⟩, ⟨179, true, (104319/1000000)⟩, ⟨178, true, (10347/100000)⟩, ⟨368, true, (136693/1000000)⟩, ⟨46, true, (11743/125000)⟩, ⟨69, true, (101561/1000000)⟩, ⟨137, true, (209761/1000000)⟩, ⟨169, true, (109529/1000000)⟩, ⟨14, true, (21823/125000)⟩, ⟨59, true, (22767/200000)⟩, ⟨57, true, (129699/1000000)⟩, ⟨347, true, (67801/500000)⟩, ⟨148, true, (140657/1000000)⟩, ⟨247, true, (160041/1000000)⟩, ⟨48, true, (62253/500000)⟩, ⟨358, true, (35077/250000)⟩, ⟨246, true, (149181/1000000)⟩, ⟨268, true, (24311/250000)⟩, ⟨56, true, (165191/1000000)⟩, ⟨15, true, (57583/500000)⟩, ⟨18, true, (132981/1000000)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨389, false, (8127996693/13750000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (470939904959/687500000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨135, false, (424619/500000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (697681/1000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨13, false, (256304699209/500000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨24, false, (155507116647/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨345, true, (75381/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 76, 77, 78, 80, 82, 83, 84, 86, 88, 90, 91, 93, 94, 96, 98, 101, 102, 105, 106, 108, 109, 117, 118, 119, 121, 122, 124] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [87, 84, 15], ⟨38, true, (322693/1000000)⟩⟩, ⟨.polynomial 41, [23, 4, 63], ⟨58, true, (17521/50000)⟩⟩, ⟨.polynomial 42, [13, 82, 74], ⟨235, true, (202623/500000)⟩⟩, ⟨.polynomial 43, [28, 12, 68], ⟨249, true, (207797/500000)⟩⟩, ⟨.polynomial 44, [84, 14, 66], ⟨258, true, (21717/62500)⟩⟩, ⟨.polynomial 45, [84, 83, 10], ⟨127, true, (293203/1000000)⟩⟩, ⟨.polynomial 46, [85, 35, 10], ⟨128, true, (22267/62500)⟩⟩, ⟨.polynomial 47, [86, 84, 26], ⟨129, true, (295529/1000000)⟩⟩]
def state5 : List Endpoint := [⟨129, true, (295529/1000000)⟩, ⟨128, true, (22267/62500)⟩, ⟨127, true, (293203/1000000)⟩, ⟨258, true, (21717/62500)⟩, ⟨249, true, (207797/500000)⟩, ⟨235, true, (202623/500000)⟩, ⟨58, true, (17521/50000)⟩, ⟨38, true, (322693/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [31, 77, 73], ⟨349, true, (160801/500000)⟩⟩, ⟨.polynomial 49, [77, 75, 15], ⟨145, true, (312887/1000000)⟩⟩, ⟨.polynomial 50, [76, 75, 23], ⟨149, true, (290319/1000000)⟩⟩, ⟨.polynomial 51, [17, 73, 25], ⟨158, true, (323357/1000000)⟩⟩, ⟨.polynomial 52, [75, 74, 20], ⟨568, true, (56997/200000)⟩⟩, ⟨.polynomial 53, [101, 14], ⟨17, true, (173/1600)⟩⟩, ⟨.polynomial 54, [11, 62], ⟨234, true, (16489/125000)⟩⟩, ⟨.polynomial 55, [86, 52], ⟨589, true, (117783/1000000)⟩⟩]
def state6 : List Endpoint := [⟨589, true, (117783/1000000)⟩, ⟨234, true, (16489/125000)⟩, ⟨17, true, (173/1600)⟩, ⟨568, true, (56997/200000)⟩, ⟨158, true, (323357/1000000)⟩, ⟨149, true, (290319/1000000)⟩, ⟨145, true, (312887/1000000)⟩, ⟨349, true, (160801/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [6], ⟨134, false, (687113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [77, 45, 33, 107, 102, 9, 6], ⟨169, true, (2392/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,8, false⟩, [77, 30, 48, 108, 20, 13], ⟨268, true, (111229/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 0, 103, 109, 39, 101, 43], ⟨146, true, (106781/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [78, 1, 104, 110, 6, 14, 34], ⟨167, true, (137307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,5, false⟩, [78, 98, 38, 111, 80, 42], ⟨56, false, (177599/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 99, 39, 112, 111, 19, 93], ⟨356, true, (77333/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [80, 100, 40, 113, 23, 34, 92], ⟨367, true, (33571/200000)⟩⟩]
def state7 : List Endpoint := [⟨367, true, (33571/200000)⟩, ⟨356, true, (77333/200000)⟩, ⟨56, false, (177599/500000)⟩, ⟨167, true, (137307/1000000)⟩, ⟨146, true, (106781/500000)⟩, ⟨268, true, (111229/1000000)⟩, ⟨169, true, (2392/15625)⟩, ⟨134, false, (687113/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [81, 101, 41, 114, 46, 104, 85], ⟨567, true, (50073/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [80, 2, 55, 112, 24, 52], ⟨368, true, (162289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [80, 96, 112, 113, 52, 100, 50], ⟨468, true, (53681/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [80, 1, 111, 114, 116, 25], ⟨56, true, (85769/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [81, 2, 112, 115, 83, 55], ⟨356, false, (547231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [82, 3, 113, 116, 60, 102, 17], ⟨156, true, (10709/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [83, 4, 114, 117, 51, 101, 14], ⟨569, true, (14161/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [82, 99, 53, 38, 30, 105, 58], ⟨378, true, (66989/500000)⟩⟩]
def state8 : List Endpoint := [⟨378, true, (66989/500000)⟩, ⟨569, true, (14161/100000)⟩, ⟨156, true, (10709/50000)⟩, ⟨356, false, (547231/1000000)⟩, ⟨56, true, (85769/500000)⟩, ⟨468, true, (53681/500000)⟩, ⟨368, true, (162289/1000000)⟩, ⟨567, true, (50073/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [80, 100, 112, 57, 24, 21, 96], ⟨179, true, (36723/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,3, false⟩, [78, 3, 112, 45, 30, 116], ⟨236, true, (95411/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [78, 16, 111, 113, 116, 30], ⟨246, true, (5017/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [79, 17, 112, 114, 20, 110, 26], ⟨346, true, (110193/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [80, 18, 113, 115, 81, 100], ⟨156, false, (7669/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [79, 102, 106, 60, 3, 2, 114], ⟨267, true, (102877/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [79, 44, 56, 110, 112, 105, 62], ⟨478, true, (49109/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 14, 15, 111, 128, 11], ⟨57, true, (156157/1000000)⟩⟩]
def state9 : List Endpoint := [⟨57, true, (156157/1000000)⟩, ⟨478, true, (49109/500000)⟩, ⟨267, true, (102877/1000000)⟩, ⟨156, false, (7669/15625)⟩, ⟨346, true, (110193/500000)⟩, ⟨246, true, (5017/31250)⟩, ⟨236, true, (95411/1000000)⟩, ⟨179, true, (36723/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨57, true, (156157/1000000)⟩, ⟨478, true, (49109/500000)⟩, ⟨267, true, (102877/1000000)⟩, ⟨156, false, (7669/15625)⟩, ⟨346, true, (110193/500000)⟩, ⟨236, true, (95411/1000000)⟩, ⟨179, true, (36723/250000)⟩, ⟨378, true, (66989/500000)⟩, ⟨569, true, (14161/100000)⟩, ⟨156, true, (10709/50000)⟩, ⟨356, false, (547231/1000000)⟩, ⟨56, true, (85769/500000)⟩, ⟨468, true, (53681/500000)⟩, ⟨368, true, (162289/1000000)⟩, ⟨567, true, (50073/500000)⟩, ⟨367, true, (33571/200000)⟩, ⟨356, true, (77333/200000)⟩, ⟨56, false, (177599/500000)⟩, ⟨167, true, (137307/1000000)⟩, ⟨146, true, (106781/500000)⟩, ⟨169, true, (2392/15625)⟩, ⟨134, false, (687113/1000000)⟩, ⟨589, true, (117783/1000000)⟩, ⟨234, true, (16489/125000)⟩, ⟨568, true, (56997/200000)⟩, ⟨349, true, (160801/500000)⟩, ⟨128, true, (22267/62500)⟩, ⟨258, true, (21717/62500)⟩, ⟨249, true, (207797/500000)⟩, ⟨235, true, (202623/500000)⟩, ⟨58, true, (17521/50000)⟩, ⟨38, true, (322693/1000000)⟩, ⟨168, true, (41507/250000)⟩, ⟨47, true, (62471/500000)⟩, ⟨279, true, (162553/1000000)⟩, ⟨256, true, (402/3125)⟩, ⟨46, true, (11743/125000)⟩, ⟨59, true, (22767/200000)⟩, ⟨148, true, (140657/1000000)⟩, ⟨48, true, (62253/500000)⟩, ⟨15, true, (57583/500000)⟩, ⟨18, true, (132981/1000000)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (470939904959/687500000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨135, false, (424619/500000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (697681/1000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨345, true, (75381/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 31, 33, 35, 36, 37, 38, 39, 44, 47, 49, 52, 56, 61, 64, 66, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 124, 125, 126, 127, 128, 130, 131, 132] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [10, 14, 15, 77, 91, 40, 89], ⟨17, true, (66919/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [11, 15, 16, 78, 32, 59, 88], ⟨78, false, (223497/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [12, 16, 17, 79, 80, 11], ⟨157, true, (1297/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [48, 0, 74, 76, 39, 14, 92], ⟨67, true, (106709/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [49, 1, 75, 77, 43, 34, 45], ⟨78, true, (82373/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [50, 2, 76, 78, 90, 32, 31], ⟨278, true, (181887/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [51, 3, 77, 79, 10, 22, 81], ⟨367, true, (173917/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [52, 4, 78, 80, 19, 31, 39], ⟨678, true, (18491/125000)⟩⟩]
def state10 : List Endpoint := [⟨678, true, (18491/125000)⟩, ⟨367, true, (173917/1000000)⟩, ⟨278, true, (181887/1000000)⟩, ⟨78, true, (82373/500000)⟩, ⟨67, true, (106709/1000000)⟩, ⟨157, true, (1297/10000)⟩, ⟨78, false, (223497/500000)⟩, ⟨17, true, (66919/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [52, 14, 78, 79, 94, 36], ⟨247, true, (21529/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [53, 15, 79, 80, 89, 34], ⟨347, true, (143437/1000000)⟩⟩, ⟨.polynomial 57, [6, 24], ⟨35, true, (142741/200000)⟩⟩, ⟨.polynomial 58, [101, 7, 4], ⟨37, true, (186813/500000)⟩⟩, ⟨.polynomial 1, [102, 99, 25], ⟨38, true, (348289/1000000)⟩⟩, ⟨.polynomial 59, [13, 8, 81], ⟨58, true, (413903/1000000)⟩⟩, ⟨.polynomial 60, [19, 97, 89], ⟨123, true, (281411/1000000)⟩⟩, ⟨.polynomial 61, [6, 49, 85], ⟨249, true, (85557/200000)⟩⟩]
def state11 : List Endpoint := [⟨249, true, (85557/200000)⟩, ⟨123, true, (281411/1000000)⟩, ⟨58, true, (413903/1000000)⟩, ⟨38, true, (348289/1000000)⟩, ⟨37, true, (186813/500000)⟩, ⟨35, true, (142741/200000)⟩, ⟨347, true, (143437/1000000)⟩, ⟨247, true, (21529/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [51, 99, 25], ⟨125, true, (21791/50000)⟩⟩, ⟨.polynomial 63, [101, 11, 85], ⟨258, true, (367887/1000000)⟩⟩, ⟨.polynomial 64, [101, 20, 36], ⟨127, true, (5206/15625)⟩⟩, ⟨.polynomial 65, [102, 101, 39], ⟨129, true, (21193/62500)⟩⟩, ⟨.polynomial 66, [10, 94, 90], ⟨349, true, (329437/1000000)⟩⟩, ⟨.polynomial 67, [94, 92, 18], ⟨145, true, (3157/10000)⟩⟩, ⟨.polynomial 68, [93, 92, 28], ⟨149, true, (83223/250000)⟩⟩, ⟨.polynomial 69, [37, 91, 15], ⟨568, true, (170537/500000)⟩⟩]
def state12 : List Endpoint := [⟨568, true, (170537/500000)⟩, ⟨149, true, (83223/250000)⟩, ⟨145, true, (3157/10000)⟩, ⟨349, true, (329437/1000000)⟩, ⟨129, true, (21193/62500)⟩, ⟨127, true, (5206/15625)⟩, ⟨258, true, (367887/1000000)⟩, ⟨125, true, (21791/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 3, [115, 10, 11, 64, 86], ⟨18, true, (183211/1000000)⟩⟩, ⟨.polynomial 4, [14, 113, 116, 62, 85], ⟨15, true, (124897/1000000)⟩⟩, ⟨.polynomial 5, [15, 113, 116, 12, 87], ⟨56, true, (185201/1000000)⟩⟩, ⟨.polynomial 8, [16, 106, 14, 108, 90], ⟨358, true, (39117/250000)⟩⟩, ⟨.polynomial 70, [51, 66, 114, 107, 49], ⟨248, true, (48751/500000)⟩⟩, ⟨.polynomial 10, [115, 99, 13, 100, 73], ⟨247, true, (87237/500000)⟩⟩, ⟨.polynomial 11, [110, 102, 109, 8, 81], ⟨148, true, (73829/500000)⟩⟩, ⟨.polynomial 12, [111, 101, 10, 102, 75], ⟨347, true, (72439/500000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (72439/500000)⟩, ⟨148, true, (73829/500000)⟩, ⟨247, true, (87237/500000)⟩, ⟨248, true, (48751/500000)⟩, ⟨358, true, (39117/250000)⟩, ⟨56, true, (185201/1000000)⟩, ⟨15, true, (124897/1000000)⟩, ⟨18, true, (183211/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨347, true, (72439/500000)⟩, ⟨148, true, (73829/500000)⟩, ⟨247, true, (87237/500000)⟩, ⟨248, true, (48751/500000)⟩, ⟨358, true, (39117/250000)⟩, ⟨56, true, (185201/1000000)⟩, ⟨15, true, (124897/1000000)⟩, ⟨18, true, (183211/1000000)⟩, ⟨568, true, (170537/500000)⟩, ⟨149, true, (83223/250000)⟩, ⟨349, true, (329437/1000000)⟩, ⟨129, true, (21193/62500)⟩, ⟨127, true, (5206/15625)⟩, ⟨258, true, (367887/1000000)⟩, ⟨125, true, (21791/50000)⟩, ⟨123, true, (281411/1000000)⟩, ⟨58, true, (413903/1000000)⟩, ⟨38, true, (348289/1000000)⟩, ⟨37, true, (186813/500000)⟩, ⟨35, true, (142741/200000)⟩, ⟨67, true, (106709/1000000)⟩, ⟨78, false, (223497/500000)⟩, ⟨17, true, (66919/500000)⟩, ⟨478, true, (49109/500000)⟩, ⟨156, false, (7669/15625)⟩, ⟨346, true, (110193/500000)⟩, ⟨378, true, (66989/500000)⟩, ⟨569, true, (14161/100000)⟩, ⟨356, false, (547231/1000000)⟩, ⟨567, true, (50073/500000)⟩, ⟨356, true, (77333/200000)⟩, ⟨56, false, (177599/500000)⟩, ⟨146, true, (106781/500000)⟩, ⟨134, false, (687113/1000000)⟩, ⟨589, true, (117783/1000000)⟩, ⟨235, true, (202623/500000)⟩, ⟨47, true, (62471/500000)⟩, ⟨256, true, (402/3125)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (470939904959/687500000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨135, false, (424619/500000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (697681/1000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 28, 30, 31, 33, 35, 36, 39, 40, 42, 46, 48, 49, 51, 53, 54, 61, 65, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [19, 65, 6, 72, 45], ⟨59, true, (11919/100000)⟩⟩, ⟨.polynomial 71, [20, 30, 6, 74, 29], ⟨57, true, (32417/200000)⟩⟩, ⟨.polynomial 15, [37, 67, 16, 74, 47], ⟨259, true, (93779/500000)⟩⟩, ⟨.polynomial 16, [88, 12, 85, 79, 45], ⟨14, true, (1571/8000)⟩⟩, ⟨.polynomial 72, [19, 13, 15, 80, 55], ⟨139, true, (299801/1000000)⟩⟩, ⟨.polynomial 73, [89, 13, 86, 35, 36], ⟨368, true, (9527/50000)⟩⟩, ⟨.polynomial 74, [43, 77, 84, 36, 30], ⟨236, true, (2441/25000)⟩⟩, ⟨.polynomial 75, [24, 75, 23, 82, 51], ⟨48, true, (15129/100000)⟩⟩]
def state14 : List Endpoint := [⟨48, true, (15129/100000)⟩, ⟨236, true, (2441/25000)⟩, ⟨368, true, (9527/50000)⟩, ⟨139, true, (299801/1000000)⟩, ⟨14, true, (1571/8000)⟩, ⟨259, true, (93779/500000)⟩, ⟨57, true, (32417/200000)⟩, ⟨59, true, (11919/100000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [45, 25, 16, 96, 21, 92, 66], ⟨268, true, (32599/250000)⟩⟩, ⟨.polynomial 21, [85, 90, 10, 93, 84, 92, 52], ⟨46, true, (47447/500000)⟩⟩, ⟨.polynomial 77, [19, 94, 5, 0, 20, 93, 43], ⟨69, true, (131049/1000000)⟩⟩, ⟨.polynomial 78, [79, 29, 15, 47, 86, 9, 32], ⟨345, true, (155193/1000000)⟩⟩, ⟨.polynomial 23, [79, 25, 35, 26, 13, 91, 64], ⟨178, true, (131523/1000000)⟩⟩, ⟨.polynomial 25, [32, 90, 85, 99, 12, 6, 69], ⟨256, true, (13231/100000)⟩⟩, ⟨.polynomial 79, [32, 15, 40, 10, 31, 81, 47], ⟨78, true, (165721/1000000)⟩⟩, ⟨.polynomial 27, [50, 82, 88, 95, 94, 91, 56], ⟨237, true, (2971/12500)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (2971/12500)⟩, ⟨78, true, (165721/1000000)⟩, ⟨256, true, (13231/100000)⟩, ⟨178, true, (131523/1000000)⟩, ⟨345, true, (155193/1000000)⟩, ⟨69, true, (131049/1000000)⟩, ⟨46, true, (47447/500000)⟩, ⟨268, true, (32599/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [95, 25, 79, 96, 13, 83, 57], ⟨279, true, (22347/125000)⟩⟩, ⟨.polynomial 30, [47, 84, 46, 93, 90, 49, 58], ⟨367, true, (2934/15625)⟩⟩, ⟨.polynomial 32, [37, 85, 24, 18, 103, 87, 63], ⟨47, true, (65009/500000)⟩⟩, ⟨.polynomial 80, [38, 42, 23, 0, 36, 88, 73], ⟨347, true, (152301/1000000)⟩⟩, ⟨.polynomial 33, [100, 83, 29, 99, 31, 89, 70], ⟨157, true, (35073/250000)⟩⟩, ⟨.polynomial 35, [95, 102, 27, 15, 106, 29, 79], ⟨168, true, (97953/500000)⟩⟩, ⟨.polynomial 81, [110, 49, 57, 11, 41, 99, 84], ⟨369, true, (214609/1000000)⟩⟩, ⟨.polynomial 37, [109, 104, 14], ⟨28, true, (79099/250000)⟩⟩]
def state16 : List Endpoint := [⟨28, true, (79099/250000)⟩, ⟨369, true, (214609/1000000)⟩, ⟨168, true, (97953/500000)⟩, ⟨157, true, (35073/250000)⟩, ⟨347, true, (152301/1000000)⟩, ⟨47, true, (65009/500000)⟩, ⟨367, true, (2934/15625)⟩, ⟨279, true, (22347/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 82, [110, 13, 101], ⟨29, true, (317049/1000000)⟩⟩, ⟨.polynomial 83, [109, 15, 50], ⟨34, true, (10207/25000)⟩⟩, ⟨.polynomial 39, [110, 46, 8], ⟨37, true, (77497/200000)⟩⟩, ⟨.polynomial 40, [111, 108, 21], ⟨38, true, (18827/50000)⟩⟩, ⟨.polynomial 84, [112, 17, 5], ⟨39, true, (219329/500000)⟩⟩, ⟨.polynomial 41, [27, 14, 93], ⟨58, true, (210403/500000)⟩⟩, ⟨.polynomial 42, [14, 109, 103], ⟨235, true, (1324/3125)⟩⟩, ⟨.polynomial 85, [24, 109, 102], ⟨123, true, (7091/25000)⟩⟩]
def state17 : List Endpoint := [⟨123, true, (7091/25000)⟩, ⟨235, true, (1324/3125)⟩, ⟨58, true, (210403/500000)⟩, ⟨39, true, (219329/500000)⟩, ⟨38, true, (18827/50000)⟩, ⟨37, true, (77497/200000)⟩, ⟨34, true, (10207/25000)⟩, ⟨29, true, (317049/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [34, 15, 98], ⟨249, true, (357/800)⟩⟩, ⟨.polynomial 46, [111, 24, 11], ⟨128, true, (209651/500000)⟩⟩, ⟨.polynomial 48, [14, 104, 100], ⟨349, true, (338301/1000000)⟩⟩, ⟨.polynomial 49, [104, 102, 14], ⟨145, true, (81573/250000)⟩⟩, ⟨.polynomial 51, [15, 100, 23], ⟨158, true, (72963/200000)⟩⟩, ⟨.polynomial 54, [6, 89], ⟨234, true, (137913/1000000)⟩⟩, ⟨.polynomial 56, [2], ⟨134, false, (168427/250000)⟩⟩, ⟨.polynomial 86, [27], ⟨135, false, (844807/1000000)⟩⟩]
def state18 : List Endpoint := [⟨135, false, (844807/1000000)⟩, ⟨134, false, (168427/250000)⟩, ⟨234, true, (137913/1000000)⟩, ⟨158, true, (72963/200000)⟩, ⟨145, true, (81573/250000)⟩, ⟨349, true, (338301/1000000)⟩, ⟨128, true, (209651/500000)⟩, ⟨249, true, (357/800)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [102, 26, 45, 126, 122, 51, 105], ⟨169, true, (83367/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [102, 32, 122, 127, 37, 121, 42], ⟨146, true, (112077/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [103, 33, 123, 128, 64, 54, 29], ⟨167, true, (10439/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [103, 120, 32, 129, 17, 5, 8], ⟨346, true, (229587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [104, 121, 33, 130, 63, 13, 116], ⟨356, true, (100839/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [105, 122, 34, 131, 18, 29, 115], ⟨367, true, (3801/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [106, 123, 35, 132, 44, 125, 109], ⟨567, true, (106453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [105, 2, 52, 131, 105], ⟨56, false, (176441/500000)⟩⟩]
def state19 : List Endpoint := [⟨56, false, (176441/500000)⟩, ⟨567, true, (106453/1000000)⟩, ⟨367, true, (3801/20000)⟩, ⟨356, true, (100839/250000)⟩, ⟨346, true, (229587/1000000)⟩, ⟨167, true, (10439/62500)⟩, ⟨146, true, (112077/500000)⟩, ⟨169, true, (83367/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨56, false, (176441/500000)⟩, ⟨567, true, (106453/1000000)⟩, ⟨367, true, (3801/20000)⟩, ⟨356, true, (100839/250000)⟩, ⟨346, true, (229587/1000000)⟩, ⟨167, true, (10439/62500)⟩, ⟨146, true, (112077/500000)⟩, ⟨169, true, (83367/500000)⟩, ⟨135, false, (844807/1000000)⟩, ⟨134, false, (168427/250000)⟩, ⟨234, true, (137913/1000000)⟩, ⟨158, true, (72963/200000)⟩, ⟨145, true, (81573/250000)⟩, ⟨349, true, (338301/1000000)⟩, ⟨128, true, (209651/500000)⟩, ⟨249, true, (357/800)⟩, ⟨123, true, (7091/25000)⟩, ⟨235, true, (1324/3125)⟩, ⟨58, true, (210403/500000)⟩, ⟨39, true, (219329/500000)⟩, ⟨38, true, (18827/50000)⟩, ⟨37, true, (77497/200000)⟩, ⟨29, true, (317049/1000000)⟩, ⟨28, true, (79099/250000)⟩, ⟨168, true, (97953/500000)⟩, ⟨157, true, (35073/250000)⟩, ⟨347, true, (152301/1000000)⟩, ⟨47, true, (65009/500000)⟩, ⟨237, true, (2971/12500)⟩, ⟨256, true, (13231/100000)⟩, ⟨345, true, (155193/1000000)⟩, ⟨46, true, (47447/500000)⟩, ⟨48, true, (15129/100000)⟩, ⟨57, true, (32417/200000)⟩, ⟨59, true, (11919/100000)⟩, ⟨148, true, (73829/500000)⟩, ⟨247, true, (87237/500000)⟩, ⟨248, true, (48751/500000)⟩, ⟨358, true, (39117/250000)⟩, ⟨56, true, (185201/1000000)⟩, ⟨15, true, (124897/1000000)⟩, ⟨18, true, (183211/1000000)⟩, ⟨568, true, (170537/500000)⟩, ⟨149, true, (83223/250000)⟩, ⟨129, true, (21193/62500)⟩, ⟨258, true, (367887/1000000)⟩, ⟨35, true, (142741/200000)⟩, ⟨156, false, (7669/15625)⟩, ⟨589, true, (117783/1000000)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (470939904959/687500000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (697681/1000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 32, 34, 36, 38, 40, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 61, 67, 72, 82, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [68, 3, 39, 94, 20, 38], ⟨368, true, (195977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 4, 40, 95, 33, 86, 79], ⟨468, true, (24137/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [70, 85, 35, 23, 34, 87, 80], ⟨478, true, (99383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [70, 2, 94, 97, 49, 21], ⟨56, true, (37267/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [71, 3, 95, 98, 72, 42], ⟨356, false, (544577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [72, 4, 96, 99, 45, 89, 16], ⟨156, true, (56881/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [68, 85, 95, 42, 50, 49, 81], ⟨179, true, (158501/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,3, false⟩, [66, 1, 95, 36, 24, 23], ⟨236, true, (99757/1000000)⟩⟩]
def state20 : List Endpoint := [⟨236, true, (99757/1000000)⟩, ⟨179, true, (158501/1000000)⟩, ⟨156, true, (56881/250000)⟩, ⟨356, false, (544577/1000000)⟩, ⟨56, true, (37267/200000)⟩, ⟨478, true, (99383/1000000)⟩, ⟨468, true, (24137/200000)⟩, ⟨368, true, (195977/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [66, 15, 95, 96, 98, 23], ⟨246, true, (829/5000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [65, 85, 89, 35, 1, 0, 96], ⟨267, true, (104233/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 11, 12, 93, 56, 6], ⟨57, true, (34267/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [6, 12, 13, 94, 106, 51, 104], ⟨17, true, (14049/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [7, 13, 14, 95, 32, 76, 103], ⟨78, false, (210819/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 38, 90, 92, 44, 9, 106], ⟨67, true, (54757/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [66, 39, 91, 93, 46, 32, 55], ⟨78, true, (203041/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [67, 40, 92, 94, 52, 60, 29], ⟨278, true, (199169/1000000)⟩⟩]
def state21 : List Endpoint := [⟨278, true, (199169/1000000)⟩, ⟨78, true, (203041/1000000)⟩, ⟨67, true, (54757/500000)⟩, ⟨78, false, (210819/500000)⟩, ⟨17, true, (14049/100000)⟩, ⟨57, true, (34267/200000)⟩, ⟨267, true, (104233/1000000)⟩, ⟨246, true, (829/5000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [68, 41, 93, 95, 14, 58, 40], ⟨678, true, (42859/250000)⟩⟩, ⟨.polynomial 57, [3, 18], ⟨35, true, (722817/1000000)⟩⟩, ⟨.polynomial 87, [114, 4, 8], ⟨27, true, (306747/1000000)⟩⟩, ⟨.polynomial 58, [113, 5, 21], ⟨37, true, (98141/250000)⟩⟩, ⟨.polynomial 1, [114, 111, 19], ⟨38, true, (381977/1000000)⟩⟩, ⟨.polynomial 59, [10, 6, 95], ⟨58, true, (29211/62500)⟩⟩, ⟨.polynomial 60, [14, 110, 103], ⟨123, true, (285757/1000000)⟩⟩, ⟨.polynomial 62, [52, 111, 17], ⟨125, true, (226417/500000)⟩⟩]
def state22 : List Endpoint := [⟨125, true, (226417/500000)⟩, ⟨123, true, (285757/1000000)⟩, ⟨58, true, (29211/62500)⟩, ⟨38, true, (381977/1000000)⟩, ⟨37, true, (98141/250000)⟩, ⟨27, true, (306747/1000000)⟩, ⟨35, true, (722817/1000000)⟩, ⟨678, true, (42859/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 63, [113, 8, 98], ⟨258, true, (385169/1000000)⟩⟩, ⟨.polynomial 64, [113, 15, 30], ⟨127, true, (364257/1000000)⟩⟩, ⟨.polynomial 65, [114, 113, 33], ⟨129, true, (176367/500000)⟩⟩, ⟨.polynomial 68, [104, 103, 20], ⟨149, true, (344501/1000000)⟩⟩, ⟨.polynomial 69, [29, 102, 11], ⟨568, true, (370889/1000000)⟩⟩, ⟨.polynomial 3, [124, 7, 8, 69, 97], ⟨18, true, (52431/250000)⟩⟩, ⟨.polynomial 4, [12, 122, 125, 64, 96], ⟨15, true, (127877/1000000)⟩⟩, ⟨.polynomial 5, [13, 122, 125, 9, 98], ⟨56, true, (4887/25000)⟩⟩]
def state23 : List Endpoint := [⟨56, true, (4887/25000)⟩, ⟨15, true, (127877/1000000)⟩, ⟨18, true, (52431/250000)⟩, ⟨568, true, (370889/1000000)⟩, ⟨149, true, (344501/1000000)⟩, ⟨129, true, (176367/500000)⟩, ⟨127, true, (364257/1000000)⟩, ⟨258, true, (385169/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨56, true, (4887/25000)⟩, ⟨15, true, (127877/1000000)⟩, ⟨18, true, (52431/250000)⟩, ⟨568, true, (370889/1000000)⟩, ⟨149, true, (344501/1000000)⟩, ⟨129, true, (176367/500000)⟩, ⟨127, true, (364257/1000000)⟩, ⟨258, true, (385169/1000000)⟩, ⟨125, true, (226417/500000)⟩, ⟨123, true, (285757/1000000)⟩, ⟨58, true, (29211/62500)⟩, ⟨38, true, (381977/1000000)⟩, ⟨37, true, (98141/250000)⟩, ⟨27, true, (306747/1000000)⟩, ⟨35, true, (722817/1000000)⟩, ⟨678, true, (42859/250000)⟩, ⟨78, true, (203041/1000000)⟩, ⟨67, true, (54757/500000)⟩, ⟨78, false, (210819/500000)⟩, ⟨17, true, (14049/100000)⟩, ⟨356, false, (544577/1000000)⟩, ⟨478, true, (99383/1000000)⟩, ⟨56, false, (176441/500000)⟩, ⟨567, true, (106453/1000000)⟩, ⟨356, true, (100839/250000)⟩, ⟨346, true, (229587/1000000)⟩, ⟨146, true, (112077/500000)⟩, ⟨135, false, (844807/1000000)⟩, ⟨134, false, (168427/250000)⟩, ⟨234, true, (137913/1000000)⟩, ⟨145, true, (81573/250000)⟩, ⟨349, true, (338301/1000000)⟩, ⟨235, true, (1324/3125)⟩, ⟨39, true, (219329/500000)⟩, ⟨29, true, (317049/1000000)⟩, ⟨28, true, (79099/250000)⟩, ⟨347, true, (152301/1000000)⟩, ⟨47, true, (65009/500000)⟩, ⟨237, true, (2971/12500)⟩, ⟨256, true, (13231/100000)⟩, ⟨345, true, (155193/1000000)⟩, ⟨148, true, (73829/500000)⟩, ⟨156, false, (7669/15625)⟩, ⟨589, true, (117783/1000000)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (470939904959/687500000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (697681/1000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 27, 29, 32, 33, 35, 36, 38, 40, 41, 42, 44, 45, 49, 51, 54, 55, 58, 59, 60, 61, 62, 67, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 8, [14, 79, 11, 40, 64], ⟨358, true, (5203/31250)⟩⟩, ⟨.polynomial 70, [30, 42, 85, 80, 29], ⟨248, true, (102129/1000000)⟩⟩, ⟨.polynomial 11, [82, 74, 81, 32, 54], ⟨148, true, (149679/1000000)⟩⟩, ⟨.polynomial 14, [17, 72, 4, 79, 30], ⟨59, true, (60901/500000)⟩⟩, ⟨.polynomial 71, [18, 27, 4, 81, 24], ⟨57, true, (87339/500000)⟩⟩, ⟨.polynomial 88, [82, 8, 4, 28, 25], ⟨578, true, (23971/250000)⟩⟩, ⟨.polynomial 16, [95, 10, 92, 86, 54], ⟨14, true, (201069/1000000)⟩⟩, ⟨.polynomial 72, [16, 11, 12, 87, 63], ⟨139, true, (313063/1000000)⟩⟩]
def state24 : List Endpoint := [⟨139, true, (313063/1000000)⟩, ⟨14, true, (201069/1000000)⟩, ⟨578, true, (23971/250000)⟩, ⟨57, true, (87339/500000)⟩, ⟨59, true, (60901/500000)⟩, ⟨148, true, (149679/1000000)⟩, ⟨248, true, (102129/1000000)⟩, ⟨358, true, (5203/31250)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 73, [96, 11, 93, 32, 30], ⟨368, true, (204047/1000000)⟩⟩, ⟨.polynomial 74, [48, 84, 91, 33, 51], ⟨236, true, (50749/500000)⟩⟩, ⟨.polynomial 75, [21, 82, 20, 89, 60], ⟨48, true, (168591/1000000)⟩⟩, ⟨.polynomial 76, [50, 22, 14, 103, 18, 99, 74], ⟨268, true, (142307/1000000)⟩⟩, ⟨.polynomial 21, [92, 97, 9, 100, 91, 99, 61], ⟨46, true, (95169/1000000)⟩⟩, ⟨.polynomial 77, [17, 101, 5, 0, 44, 100, 41], ⟨69, true, (138479/1000000)⟩⟩, ⟨.polynomial 78, [86, 26, 13, 51, 93, 9, 32], ⟨345, true, (176457/1000000)⟩⟩, ⟨.polynomial 89, [19, 26, 7, 4, 46, 17, 43], ⟨89, true, (189489/500000)⟩⟩]
def state25 : List Endpoint := [⟨89, true, (189489/500000)⟩, ⟨345, true, (176457/1000000)⟩, ⟨69, true, (138479/1000000)⟩, ⟨46, true, (95169/1000000)⟩, ⟨268, true, (142307/1000000)⟩, ⟨48, true, (168591/1000000)⟩, ⟨236, true, (50749/500000)⟩, ⟨368, true, (204047/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 23, [87, 23, 37, 24, 13, 99, 73], ⟨178, true, (137311/1000000)⟩⟩, ⟨.polynomial 25, [31, 98, 93, 107, 13, 7, 78], ⟨256, true, (134311/1000000)⟩⟩, ⟨.polynomial 90, [94, 31, 14, 56, 51, 101, 81], ⟨279, true, (91451/500000)⟩⟩, ⟨.polynomial 91, [54, 95, 3, 51, 53, 18, 82], ⟨289, true, (177587/500000)⟩⟩, ⟨.polynomial 92, [104, 97, 91, 52, 26, 5, 47], ⟨247, true, (180063/1000000)⟩⟩, ⟨.polynomial 27, [53, 92, 98, 105, 104, 101, 68], ⟨237, true, (48169/200000)⟩⟩, ⟨.polynomial 30, [46, 93, 45, 102, 99, 48, 69], ⟨367, true, (49449/250000)⟩⟩, ⟨.polynomial 32, [37, 94, 24, 59, 112, 96, 50], ⟨47, true, (133337/1000000)⟩⟩]
def state26 : List Endpoint := [⟨47, true, (133337/1000000)⟩, ⟨367, true, (49449/250000)⟩, ⟨237, true, (48169/200000)⟩, ⟨247, true, (180063/1000000)⟩, ⟨289, true, (177587/500000)⟩, ⟨279, true, (91451/500000)⟩, ⟨256, true, (134311/1000000)⟩, ⟨178, true, (137311/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 80, [38, 45, 23, 0, 35, 97, 83], ⟨347, true, (160641/1000000)⟩⟩, ⟨.polynomial 33, [109, 93, 29, 108, 30, 98, 80], ⟨157, true, (143263/1000000)⟩⟩, ⟨.polynomial 35, [104, 111, 27, 17, 115, 29, 89], ⟨168, true, (52101/250000)⟩⟩, ⟨.polynomial 37, [117, 112, 15], ⟨28, true, (328307/1000000)⟩⟩, ⟨.polynomial 82, [118, 14, 109], ⟨29, true, (324479/1000000)⟩⟩, ⟨.polynomial 83, [117, 16, 54], ⟨34, true, (104439/250000)⟩⟩, ⟨.polynomial 38, [93, 25, 107], ⟨37, false, (14539/25000)⟩⟩, ⟨.polynomial 39, [119, 48, 8], ⟨37, true, (40031/100000)⟩⟩]
def state27 : List Endpoint := [⟨37, true, (40031/100000)⟩, ⟨37, false, (14539/25000)⟩, ⟨34, true, (104439/250000)⟩, ⟨29, true, (324479/1000000)⟩, ⟨28, true, (328307/1000000)⟩, ⟨168, true, (52101/250000)⟩, ⟨157, true, (143263/1000000)⟩, ⟨347, true, (160641/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨37, true, (40031/100000)⟩, ⟨37, false, (14539/25000)⟩, ⟨34, true, (104439/250000)⟩, ⟨29, true, (324479/1000000)⟩, ⟨28, true, (328307/1000000)⟩, ⟨168, true, (52101/250000)⟩, ⟨157, true, (143263/1000000)⟩, ⟨347, true, (160641/1000000)⟩, ⟨47, true, (133337/1000000)⟩, ⟨367, true, (49449/250000)⟩, ⟨237, true, (48169/200000)⟩, ⟨247, true, (180063/1000000)⟩, ⟨289, true, (177587/500000)⟩, ⟨279, true, (91451/500000)⟩, ⟨256, true, (134311/1000000)⟩, ⟨178, true, (137311/1000000)⟩, ⟨345, true, (176457/1000000)⟩, ⟨69, true, (138479/1000000)⟩, ⟨268, true, (142307/1000000)⟩, ⟨48, true, (168591/1000000)⟩, ⟨236, true, (50749/500000)⟩, ⟨368, true, (204047/1000000)⟩, ⟨14, true, (201069/1000000)⟩, ⟨578, true, (23971/250000)⟩, ⟨57, true, (87339/500000)⟩, ⟨59, true, (60901/500000)⟩, ⟨148, true, (149679/1000000)⟩, ⟨248, true, (102129/1000000)⟩, ⟨358, true, (5203/31250)⟩, ⟨56, true, (4887/25000)⟩, ⟨15, true, (127877/1000000)⟩, ⟨18, true, (52431/250000)⟩, ⟨149, true, (344501/1000000)⟩, ⟨129, true, (176367/500000)⟩, ⟨127, true, (364257/1000000)⟩, ⟨35, true, (722817/1000000)⟩, ⟨678, true, (42859/250000)⟩, ⟨78, true, (203041/1000000)⟩, ⟨17, true, (14049/100000)⟩, ⟨567, true, (106453/1000000)⟩, ⟨156, false, (7669/15625)⟩, ⟨589, true, (117783/1000000)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (697681/1000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 46, 47, 48, 51, 55, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 40, [85, 82, 21], ⟨38, true, (390047/1000000)⟩⟩, ⟨.polynomial 41, [25, 38, 24], ⟨58, true, (473603/1000000)⟩⟩, ⟨.polynomial 42, [12, 82, 76], ⟨235, true, (85369/200000)⟩⟩, ⟨.polynomial 85, [23, 82, 75], ⟨123, true, (143749/500000)⟩⟩, ⟨.polynomial 43, [15, 17, 71], ⟨249, true, (91193/200000)⟩⟩, ⟨.polynomial 46, [84, 23, 10], ⟨128, true, (443711/1000000)⟩⟩, ⟨.polynomial 48, [13, 77, 73], ⟨349, true, (346641/1000000)⟩⟩, ⟨.polynomial 49, [77, 75, 13], ⟨145, true, (329263/1000000)⟩⟩]
def state28 : List Endpoint := [⟨145, true, (329263/1000000)⟩, ⟨349, true, (346641/1000000)⟩, ⟨128, true, (443711/1000000)⟩, ⟨249, true, (91193/200000)⟩, ⟨123, true, (143749/500000)⟩, ⟨235, true, (85369/200000)⟩, ⟨58, true, (473603/1000000)⟩, ⟨38, true, (390047/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 51, [14, 31, 23], ⟨158, true, (188229/500000)⟩⟩, ⟨.polynomial 52, [48, 32, 45], ⟨568, true, (373773/1000000)⟩⟩, ⟨.polynomial 93, [9, 11], ⟨378, true, (168311/1000000)⟩⟩, ⟨.polynomial 54, [8, 65], ⟨234, true, (138943/1000000)⟩⟩, ⟨.polynomial 56, [4], ⟨134, false, (670737/1000000)⟩⟩, ⟨.polynomial 86, [29], ⟨135, false, (823543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [78, 28, 43, 101, 97, 47, 80], ⟨169, true, (87571/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 33, 97, 102, 37, 96, 41], ⟨146, true, (45523/200000)⟩⟩]
def state29 : List Endpoint := [⟨146, true, (45523/200000)⟩, ⟨169, true, (87571/500000)⟩, ⟨135, false, (823543/1000000)⟩, ⟨134, false, (670737/1000000)⟩, ⟨234, true, (138943/1000000)⟩, ⟨378, true, (168311/1000000)⟩, ⟨568, true, (373773/1000000)⟩, ⟨158, true, (188229/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [79, 34, 98, 103, 54, 50, 31], ⟨167, true, (177473/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [79, 95, 34, 104, 19, 5, 10], ⟨346, true, (116843/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [80, 96, 35, 105, 53, 15, 91], ⟨356, true, (408299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [81, 97, 36, 106, 43, 99, 84], ⟨567, true, (21781/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [80, 1, 49, 105, 80], ⟨36, false, (245459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [81, 2, 50, 106, 81], ⟨56, false, (347939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [82, 3, 51, 107, 21, 50], ⟨368, true, (643/3125)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [83, 4, 52, 108, 42, 99, 92], ⟨468, true, (64671/500000)⟩⟩]
def state30 : List Endpoint := [⟨468, true, (64671/500000)⟩, ⟨368, true, (643/3125)⟩, ⟨56, false, (347939/1000000)⟩, ⟨36, false, (245459/1000000)⟩, ⟨567, true, (21781/200000)⟩, ⟨356, true, (408299/1000000)⟩, ⟨346, true, (116843/500000)⟩, ⟨167, true, (177473/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [84, 98, 48, 24, 43, 100, 93], ⟨478, true, (101277/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [84, 2, 107, 110, 27, 44], ⟨46, true, (96303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [85, 3, 108, 111, 61, 24], ⟨56, true, (196503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [86, 4, 109, 112, 87, 55], ⟨356, false, (54293/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [87, 5, 110, 113, 36, 35, 3], ⟨467, true, (122677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [88, 6, 111, 114, 59, 104, 20], ⟨156, true, (231437/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [89, 7, 112, 115, 55, 103, 71], ⟨569, true, (72861/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [85, 101, 111, 42, 64, 63, 97], ⟨179, true, (32381/200000)⟩⟩]
def state31 : List Endpoint := [⟨179, true, (32381/200000)⟩, ⟨569, true, (72861/500000)⟩, ⟨156, true, (231437/1000000)⟩, ⟨467, true, (122677/1000000)⟩, ⟨356, false, (54293/100000)⟩, ⟨56, true, (196503/1000000)⟩, ⟨46, true, (96303/1000000)⟩, ⟨478, true, (101277/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 2,3, false⟩, [83, 2, 111, 46, 29, 28], ⟨236, true, (101547/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [83, 18, 111, 112, 114, 28], ⟨246, true, (33493/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [82, 101, 105, 41, 1, 0, 112], ⟨267, true, (104721/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [7, 15, 44, 109, 95, 14], ⟨37, false, (575469/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 16, 45, 110, 71, 9], ⟨57, true, (178647/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [9, 17, 46, 111, 123, 67, 121], ⟨17, true, (28603/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [10, 18, 47, 112, 37, 94, 120], ⟨78, false, (206209/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [11, 19, 48, 113, 11], ⟨367, false, (13641/40000)⟩⟩]
def state32 : List Endpoint := [⟨367, false, (13641/40000)⟩, ⟨78, false, (206209/500000)⟩, ⟨17, true, (28603/200000)⟩, ⟨57, true, (178647/1000000)⟩, ⟨37, false, (575469/1000000)⟩, ⟨267, true, (104721/1000000)⟩, ⟨246, true, (33493/200000)⟩, ⟨236, true, (101547/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [12, 20, 49, 114, 68, 30], ⟨578, true, (97421/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [86, 47, 109, 111, 60, 39, 72], ⟨78, true, (114009/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [87, 48, 110, 112, 18, 32, 47], ⟨678, true, (2311/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [87, 11, 110, 111, 70, 37, 55], ⟨278, true, (211491/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [87, 59, 3, 50, 17, 128, 126], ⟨67, true, (11181/100000)⟩⟩, ⟨.polynomial 57, [0, 25], ⟨35, true, (145513/200000)⟩⟩, ⟨.polynomial 0, [131, 20, 28], ⟨34, true, (422989/1000000)⟩⟩, ⟨.polynomial 58, [132, 2, 56], ⟨37, true, (201303/500000)⟩⟩]
def state33 : List Endpoint := [⟨37, true, (201303/500000)⟩, ⟨34, true, (422989/1000000)⟩, ⟨35, true, (145513/200000)⟩, ⟨67, true, (11181/100000)⟩, ⟨278, true, (211491/1000000)⟩, ⟨678, true, (2311/12500)⟩, ⟨78, true, (114009/500000)⟩, ⟨578, true, (97421/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨37, true, (201303/500000)⟩, ⟨34, true, (422989/1000000)⟩, ⟨35, true, (145513/200000)⟩, ⟨67, true, (11181/100000)⟩, ⟨278, true, (211491/1000000)⟩, ⟨678, true, (2311/12500)⟩, ⟨78, true, (114009/500000)⟩, ⟨578, true, (97421/1000000)⟩, ⟨367, false, (13641/40000)⟩, ⟨78, false, (206209/500000)⟩, ⟨17, true, (28603/200000)⟩, ⟨57, true, (178647/1000000)⟩, ⟨37, false, (575469/1000000)⟩, ⟨267, true, (104721/1000000)⟩, ⟨236, true, (101547/1000000)⟩, ⟨179, true, (32381/200000)⟩, ⟨569, true, (72861/500000)⟩, ⟨156, true, (231437/1000000)⟩, ⟨467, true, (122677/1000000)⟩, ⟨356, false, (54293/100000)⟩, ⟨478, true, (101277/1000000)⟩, ⟨368, true, (643/3125)⟩, ⟨56, false, (347939/1000000)⟩, ⟨567, true, (21781/200000)⟩, ⟨356, true, (408299/1000000)⟩, ⟨346, true, (116843/500000)⟩, ⟨167, true, (177473/1000000)⟩, ⟨146, true, (45523/200000)⟩, ⟨169, true, (87571/500000)⟩, ⟨135, false, (823543/1000000)⟩, ⟨134, false, (670737/1000000)⟩, ⟨234, true, (138943/1000000)⟩, ⟨378, true, (168311/1000000)⟩, ⟨145, true, (329263/1000000)⟩, ⟨349, true, (346641/1000000)⟩, ⟨235, true, (85369/200000)⟩, ⟨29, true, (324479/1000000)⟩, ⟨28, true, (328307/1000000)⟩, ⟨347, true, (160641/1000000)⟩, ⟨47, true, (133337/1000000)⟩, ⟨237, true, (48169/200000)⟩, ⟨256, true, (134311/1000000)⟩, ⟨345, true, (176457/1000000)⟩, ⟨48, true, (168591/1000000)⟩, ⟨59, true, (60901/500000)⟩, ⟨148, true, (149679/1000000)⟩, ⟨15, true, (127877/1000000)⟩, ⟨156, false, (7669/15625)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (697681/1000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 23, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 45, 51, 52, 55, 56, 58, 62, 64, 67, 73, 74, 78, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 1, [91, 88, 21], ⟨38, true, (4897/12500)⟩⟩, ⟨.polynomial 59, [12, 7, 8], ⟨58, true, (252043/500000)⟩⟩, ⟨.polynomial 60, [16, 87, 80], ⟨123, true, (287547/1000000)⟩⟩, ⟨.polynomial 62, [44, 88, 20], ⟨125, true, (114687/250000)⟩⟩, ⟨.polynomial 63, [90, 8, 11], ⟨258, true, (50239/125000)⟩⟩, ⟨.polynomial 64, [90, 18, 31], ⟨127, true, (187597/500000)⟩⟩, ⟨.polynomial 65, [91, 90, 34], ⟨129, true, (180571/500000)⟩⟩, ⟨.polynomial 94, [83, 25, 30], ⟨456, true, (162291/500000)⟩⟩]
def state34 : List Endpoint := [⟨456, true, (162291/500000)⟩, ⟨129, true, (180571/500000)⟩, ⟨127, true, (187597/500000)⟩, ⟨258, true, (50239/125000)⟩, ⟨125, true, (114687/250000)⟩, ⟨123, true, (287547/1000000)⟩, ⟨58, true, (252043/500000)⟩, ⟨38, true, (4897/12500)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 68, [82, 81, 23], ⟨149, true, (69581/200000)⟩⟩, ⟨.polynomial 69, [32, 16, 14], ⟨568, true, (195603/500000)⟩⟩, ⟨.polynomial 95, [11, 98, 101, 53, 75], ⟨46, true, (48581/500000)⟩⟩, ⟨.polynomial 3, [103, 9, 10, 57, 77], ⟨18, true, (224597/1000000)⟩⟩, ⟨.polynomial 4, [14, 101, 104, 56, 76], ⟨15, true, (64683/500000)⟩⟩, ⟨.polynomial 5, [15, 101, 104, 11, 78], ⟨56, true, (20229/100000)⟩⟩, ⟨.polynomial 8, [16, 96, 13, 56, 81], ⟨358, true, (180039/1000000)⟩⟩, ⟨.polynomial 70, [46, 60, 102, 97, 45], ⟨248, true, (51613/500000)⟩⟩]
def state35 : List Endpoint := [⟨248, true, (51613/500000)⟩, ⟨358, true, (180039/1000000)⟩, ⟨56, true, (20229/100000)⟩, ⟨15, true, (64683/500000)⟩, ⟨18, true, (224597/1000000)⟩, ⟨46, true, (48581/500000)⟩, ⟨568, true, (195603/500000)⟩, ⟨149, true, (69581/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 11, [99, 91, 98, 49, 71], ⟨148, true, (75123/500000)⟩⟩, ⟨.polynomial 14, [19, 89, 4, 96, 46], ⟨59, true, (31497/250000)⟩⟩, ⟨.polynomial 71, [20, 41, 4, 98, 37], ⟨57, true, (180591/1000000)⟩⟩, ⟨.polynomial 16, [111, 10, 108, 102, 71], ⟨14, true, (40489/200000)⟩⟩, ⟨.polynomial 72, [17, 11, 13, 103, 79], ⟨139, true, (319621/1000000)⟩⟩, ⟨.polynomial 73, [112, 11, 109, 45, 43], ⟨368, true, (106849/500000)⟩⟩, ⟨.polynomial 74, [63, 100, 107, 46, 69], ⟨236, true, (102813/1000000)⟩⟩, ⟨.polynomial 96, [103, 28, 55, 46, 31], ⟨578, true, (104167/1000000)⟩⟩]
def state36 : List Endpoint := [⟨578, true, (104167/1000000)⟩, ⟨236, true, (102813/1000000)⟩, ⟨368, true, (106849/500000)⟩, ⟨139, true, (319621/1000000)⟩, ⟨14, true, (40489/200000)⟩, ⟨57, true, (180591/1000000)⟩, ⟨59, true, (31497/250000)⟩, ⟨148, true, (75123/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 75, [23, 99, 22, 106, 77], ⟨48, true, (177819/1000000)⟩⟩, ⟨.polynomial 76, [66, 24, 15, 120, 20, 116, 91], ⟨268, true, (37203/250000)⟩⟩, ⟨.polynomial 77, [17, 117, 5, 15, 60, 116, 56], ⟨69, true, (142601/1000000)⟩⟩, ⟨.polynomial 78, [102, 27, 12, 66, 109, 8, 36], ⟨345, true, (94859/500000)⟩⟩, ⟨.polynomial 89, [19, 27, 7, 3, 62, 16, 58], ⟨89, true, (40401/100000)⟩⟩, ⟨.polynomial 23, [103, 24, 49, 25, 12, 115, 89], ⟨178, true, (28351/200000)⟩⟩, ⟨.polynomial 25, [32, 114, 109, 123, 12, 7, 94], ⟨256, true, (217/1600)⟩⟩, ⟨.polynomial 97, [103, 71, 10, 117, 110, 25, 60], ⟨279, true, (190399/1000000)⟩⟩]
def state37 : List Endpoint := [⟨279, true, (190399/1000000)⟩, ⟨256, true, (217/1600)⟩, ⟨178, true, (28351/200000)⟩, ⟨89, true, (40401/100000)⟩, ⟨345, true, (94859/500000)⟩, ⟨69, true, (142601/1000000)⟩, ⟨268, true, (37203/250000)⟩, ⟨48, true, (177819/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨279, true, (190399/1000000)⟩, ⟨256, true, (217/1600)⟩, ⟨178, true, (28351/200000)⟩, ⟨89, true, (40401/100000)⟩, ⟨345, true, (94859/500000)⟩, ⟨69, true, (142601/1000000)⟩, ⟨268, true, (37203/250000)⟩, ⟨48, true, (177819/1000000)⟩, ⟨578, true, (104167/1000000)⟩, ⟨236, true, (102813/1000000)⟩, ⟨368, true, (106849/500000)⟩, ⟨14, true, (40489/200000)⟩, ⟨57, true, (180591/1000000)⟩, ⟨59, true, (31497/250000)⟩, ⟨148, true, (75123/500000)⟩, ⟨248, true, (51613/500000)⟩, ⟨358, true, (180039/1000000)⟩, ⟨56, true, (20229/100000)⟩, ⟨15, true, (64683/500000)⟩, ⟨18, true, (224597/1000000)⟩, ⟨46, true, (48581/500000)⟩, ⟨568, true, (195603/500000)⟩, ⟨149, true, (69581/200000)⟩, ⟨456, true, (162291/500000)⟩, ⟨129, true, (180571/500000)⟩, ⟨127, true, (187597/500000)⟩, ⟨38, true, (4897/12500)⟩, ⟨35, true, (145513/200000)⟩, ⟨67, true, (11181/100000)⟩, ⟨678, true, (2311/12500)⟩, ⟨78, true, (114009/500000)⟩, ⟨17, true, (28603/200000)⟩, ⟨37, false, (575469/1000000)⟩, ⟨569, true, (72861/500000)⟩, ⟨478, true, (101277/1000000)⟩, ⟨567, true, (21781/200000)⟩, ⟨356, true, (408299/1000000)⟩, ⟨346, true, (116843/500000)⟩, ⟨146, true, (45523/200000)⟩, ⟨135, false, (823543/1000000)⟩, ⟨235, true, (85369/200000)⟩, ⟨29, true, (324479/1000000)⟩, ⟨28, true, (328307/1000000)⟩, ⟨347, true, (160641/1000000)⟩, ⟨156, false, (7669/15625)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (697681/1000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31, 34, 35, 37, 38, 42, 44, 48, 52, 55, 56, 57, 59, 61, 67, 68, 69, 70, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 91, [42, 75, 3, 40, 41, 16, 62], ⟨289, true, (5933/15625)⟩⟩, ⟨.polynomial 92, [84, 77, 71, 41, 26, 5, 40], ⟨247, true, (38691/200000)⟩⟩, ⟨.polynomial 27, [42, 72, 78, 85, 84, 81, 50], ⟨237, true, (241389/1000000)⟩⟩, ⟨.polynomial 30, [39, 73, 38, 82, 79, 41, 51], ⟨367, true, (100657/500000)⟩⟩, ⟨.polynomial 32, [31, 74, 22, 47, 92, 76, 43], ⟨47, true, (69451/500000)⟩⟩, ⟨.polynomial 80, [32, 39, 21, 0, 31, 77, 63], ⟨347, true, (20943/125000)⟩⟩, ⟨.polynomial 33, [89, 73, 28, 88, 30, 78, 60], ⟨157, true, (36163/250000)⟩⟩, ⟨.polynomial 35, [84, 91, 25, 17, 95, 28, 69], ⟨168, true, (216907/1000000)⟩⟩]
def state38 : List Endpoint := [⟨168, true, (216907/1000000)⟩, ⟨157, true, (36163/250000)⟩, ⟨347, true, (20943/125000)⟩, ⟨47, true, (69451/500000)⟩, ⟨367, true, (100657/500000)⟩, ⟨237, true, (241389/1000000)⟩, ⟨247, true, (38691/200000)⟩, ⟨289, true, (5933/15625)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 81, [99, 41, 48, 13, 35, 88, 74], ⟨369, true, (22987/100000)⟩⟩, ⟨.polynomial 37, [98, 93, 15], ⟨28, true, (83703/250000)⟩⟩, ⟨.polynomial 82, [99, 15, 90], ⟨29, true, (328601/1000000)⟩⟩, ⟨.polynomial 83, [98, 31, 48], ⟨34, true, (52981/125000)⟩⟩, ⟨.polynomial 39, [99, 40, 8], ⟨37, true, (101531/250000)⟩⟩, ⟨.polynomial 40, [100, 97, 23], ⟨38, true, (199849/500000)⟩⟩, ⟨.polynomial 84, [101, 19, 5], ⟨39, true, (465471/1000000)⟩⟩, ⟨.polynomial 41, [27, 45, 23], ⟨58, true, (64097/125000)⟩⟩]
def state39 : List Endpoint := [⟨58, true, (64097/125000)⟩, ⟨39, true, (465471/1000000)⟩, ⟨38, true, (199849/500000)⟩, ⟨37, true, (101531/250000)⟩, ⟨34, true, (52981/125000)⟩, ⟨29, true, (328601/1000000)⟩, ⟨28, true, (83703/250000)⟩, ⟨369, true, (22987/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [13, 98, 92], ⟨235, true, (427389/1000000)⟩⟩, ⟨.polynomial 85, [26, 98, 91], ⟨123, true, (288813/1000000)⟩⟩, ⟨.polynomial 43, [16, 18, 87], ⟨249, true, (238427/500000)⟩⟩, ⟨.polynomial 46, [100, 25, 11], ⟨128, true, (458719/1000000)⟩⟩, ⟨.polynomial 48, [14, 93, 89], ⟨349, true, (44193/125000)⟩⟩, ⟨.polynomial 49, [93, 91, 14], ⟨145, true, (82663/250000)⟩⟩, ⟨.polynomial 51, [15, 30, 24], ⟨158, true, (195287/500000)⟩⟩, ⟨.polynomial 52, [58, 31, 52], ⟨568, true, (6218/15625)⟩⟩]
def state40 : List Endpoint := [⟨568, true, (6218/15625)⟩, ⟨158, true, (195287/500000)⟩, ⟨145, true, (82663/250000)⟩, ⟨349, true, (44193/125000)⟩, ⟨128, true, (458719/1000000)⟩, ⟨249, true, (238427/500000)⟩, ⟨123, true, (288813/1000000)⟩, ⟨235, true, (427389/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 93, [10, 56], ⟨378, true, (34971/200000)⟩⟩, ⟨.polynomial 54, [8, 81], ⟨234, true, (1739/12500)⟩⟩, ⟨.polynomial 56, [4], ⟨134, false, (167337/250000)⟩⟩, ⟨.polynomial 86, [31], ⟨135, false, (405141/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [94, 29, 45, 117, 113, 52, 96], ⟨169, true, (45189/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [94, 35, 113, 118, 40, 112, 43], ⟨146, true, (228931/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [95, 36, 114, 119, 25, 28, 64], ⟨467, true, (63839/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [96, 37, 115, 120, 62, 56, 33], ⟨167, true, (182549/1000000)⟩⟩]
def state41 : List Endpoint := [⟨167, true, (182549/1000000)⟩, ⟨467, true, (63839/500000)⟩, ⟨146, true, (228931/1000000)⟩, ⟨169, true, (45189/250000)⟩, ⟨135, false, (405141/500000)⟩, ⟨134, false, (167337/250000)⟩, ⟨234, true, (1739/12500)⟩, ⟨378, true, (34971/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [96, 112, 37, 121, 20, 6, 11], ⟨346, true, (59081/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [97, 113, 38, 122, 60, 16, 108], ⟨356, true, (205331/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [98, 114, 39, 123, 46, 116, 101], ⟨567, true, (110057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [97, 1, 52, 122, 97], ⟨36, false, (118143/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [98, 2, 53, 123, 98], ⟨56, false, (43197/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [99, 3, 54, 124, 44, 115, 108], ⟨468, true, (26803/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [100, 114, 50, 25, 45, 116, 109], ⟨478, true, (6393/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [100, 49, 123, 126, 27, 46], ⟨46, true, (98819/1000000)⟩⟩]
def state42 : List Endpoint := [⟨46, true, (98819/1000000)⟩, ⟨478, true, (6393/62500)⟩, ⟨468, true, (26803/200000)⟩, ⟨56, false, (43197/125000)⟩, ⟨36, false, (118143/500000)⟩, ⟨567, true, (110057/1000000)⟩, ⟨356, true, (205331/500000)⟩, ⟨346, true, (59081/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨46, true, (98819/1000000)⟩, ⟨478, true, (6393/62500)⟩, ⟨468, true, (26803/200000)⟩, ⟨56, false, (43197/125000)⟩, ⟨36, false, (118143/500000)⟩, ⟨567, true, (110057/1000000)⟩, ⟨356, true, (205331/500000)⟩, ⟨346, true, (59081/250000)⟩, ⟨167, true, (182549/1000000)⟩, ⟨467, true, (63839/500000)⟩, ⟨146, true, (228931/1000000)⟩, ⟨169, true, (45189/250000)⟩, ⟨135, false, (405141/500000)⟩, ⟨134, false, (167337/250000)⟩, ⟨378, true, (34971/200000)⟩, ⟨568, true, (6218/15625)⟩, ⟨158, true, (195287/500000)⟩, ⟨349, true, (44193/125000)⟩, ⟨128, true, (458719/1000000)⟩, ⟨249, true, (238427/500000)⟩, ⟨123, true, (288813/1000000)⟩, ⟨235, true, (427389/1000000)⟩, ⟨58, true, (64097/125000)⟩, ⟨39, true, (465471/1000000)⟩, ⟨38, true, (199849/500000)⟩, ⟨29, true, (328601/1000000)⟩, ⟨28, true, (83703/250000)⟩, ⟨168, true, (216907/1000000)⟩, ⟨157, true, (36163/250000)⟩, ⟨347, true, (20943/125000)⟩, ⟨47, true, (69451/500000)⟩, ⟨367, true, (100657/500000)⟩, ⟨237, true, (241389/1000000)⟩, ⟨247, true, (38691/200000)⟩, ⟨289, true, (5933/15625)⟩, ⟨256, true, (217/1600)⟩, ⟨178, true, (28351/200000)⟩, ⟨345, true, (94859/500000)⟩, ⟨48, true, (177819/1000000)⟩, ⟨236, true, (102813/1000000)⟩, ⟨368, true, (106849/500000)⟩, ⟨59, true, (31497/250000)⟩, ⟨248, true, (51613/500000)⟩, ⟨358, true, (180039/1000000)⟩, ⟨15, true, (64683/500000)⟩, ⟨18, true, (224597/1000000)⟩, ⟨149, true, (69581/200000)⟩, ⟨456, true, (162291/500000)⟩, ⟨129, true, (180571/500000)⟩, ⟨35, true, (145513/200000)⟩, ⟨156, false, (7669/15625)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨149, false, (347643047/687500000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (697681/1000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 44, 47, 49, 50, 53, 55, 56, 58, 59, 62, 63, 64, 67, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [67, 40, 90, 93, 49, 22], ⟨56, true, (203717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [68, 41, 91, 94, 69, 44], ⟨356, false, (270353/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [69, 42, 92, 95, 46, 85, 18], ⟨156, true, (46951/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [66, 85, 91, 35, 28, 26, 44], ⟨79, true, (24781/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [66, 82, 92, 37, 52, 50, 78], ⟨179, true, (163497/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [63, 16, 91, 92, 94, 24], ⟨246, true, (85523/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [62, 81, 85, 35, 45, 0, 92], ⟨267, true, (21081/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [5, 12, 38, 89, 75, 11], ⟨37, false, (142739/250000)⟩⟩]
def state43 : List Endpoint := [⟨37, false, (142739/250000)⟩, ⟨267, true, (21081/200000)⟩, ⟨246, true, (85523/500000)⟩, ⟨179, true, (163497/1000000)⟩, ⟨79, true, (24781/125000)⟩, ⟨156, true, (46951/200000)⟩, ⟨356, false, (270353/500000)⟩, ⟨56, true, (203717/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [6, 13, 39, 90, 57, 7], ⟨57, true, (183129/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [7, 14, 40, 91, 103, 53, 101], ⟨17, true, (72199/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [8, 15, 41, 92, 34, 74, 100], ⟨78, false, (406283/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [9, 16, 42, 93, 9], ⟨367, false, (337649/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,8, true⟩, [10, 17, 43, 94, 67, 63], ⟨378, false, (357977/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [11, 18, 44, 95, 50, 60], ⟨457, true, (94443/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [12, 19, 45, 96, 57, 29], ⟨578, true, (26273/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [69, 43, 91, 1, 53, 37, 60], ⟨78, true, (6087/25000)⟩⟩]
def state44 : List Endpoint := [⟨78, true, (6087/25000)⟩, ⟨578, true, (26273/250000)⟩, ⟨457, true, (94443/1000000)⟩, ⟨378, false, (357977/1000000)⟩, ⟨367, false, (337649/1000000)⟩, ⟨78, false, (406283/1000000)⟩, ⟨17, true, (72199/500000)⟩, ⟨57, true, (183129/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [70, 44, 92, 2, 18, 31, 43], ⟨678, true, (9689/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [70, 12, 92, 93, 59, 35, 51], ⟨278, true, (219457/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [70, 54, 3, 46, 17, 110, 108], ⟨67, true, (28443/250000)⟩⟩, ⟨.polynomial 57, [0, 24], ⟨35, true, (730679/1000000)⟩⟩, ⟨.polynomial 87, [115, 1, 13], ⟨27, true, (312177/1000000)⟩⟩, ⟨.polynomial 0, [114, 21, 28], ⟨34, true, (428143/1000000)⟩⟩, ⟨.polynomial 58, [115, 3, 53], ⟨37, true, (204043/500000)⟩⟩, ⟨.polynomial 98, [53, 19, 98], ⟨49, true, (8603/20000)⟩⟩]
def state45 : List Endpoint := [⟨49, true, (8603/20000)⟩, ⟨37, true, (204043/500000)⟩, ⟨34, true, (428143/1000000)⟩, ⟨27, true, (312177/1000000)⟩, ⟨35, true, (730679/1000000)⟩, ⟨67, true, (28443/250000)⟩, ⟨278, true, (219457/1000000)⟩, ⟨678, true, (9689/50000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 59, [15, 8, 9], ⟨58, true, (531701/1000000)⟩⟩, ⟨.polynomial 62, [60, 112, 22], ⟨125, true, (23169/50000)⟩⟩, ⟨.polynomial 63, [114, 8, 11], ⟨258, true, (417549/1000000)⟩⟩, ⟨.polynomial 64, [114, 20, 35], ⟨127, true, (190477/500000)⟩⟩, ⟨.polynomial 65, [115, 114, 39], ⟨129, true, (91689/250000)⟩⟩, ⟨.polynomial 67, [15, 105, 57], ⟨145, true, (66419/200000)⟩⟩, ⟨.polynomial 94, [16, 39, 35], ⟨456, true, (166089/500000)⟩⟩, ⟨.polynomial 68, [107, 106, 26], ⟨149, true, (349497/1000000)⟩⟩]
def state46 : List Endpoint := [⟨149, true, (349497/1000000)⟩, ⟨456, true, (166089/500000)⟩, ⟨145, true, (66419/200000)⟩, ⟨129, true, (91689/250000)⟩, ⟨127, true, (190477/500000)⟩, ⟨258, true, (417549/1000000)⟩, ⟨125, true, (23169/50000)⟩, ⟨58, true, (531701/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨149, true, (349497/1000000)⟩, ⟨456, true, (166089/500000)⟩, ⟨145, true, (66419/200000)⟩, ⟨129, true, (91689/250000)⟩, ⟨127, true, (190477/500000)⟩, ⟨258, true, (417549/1000000)⟩, ⟨125, true, (23169/50000)⟩, ⟨58, true, (531701/1000000)⟩, ⟨49, true, (8603/20000)⟩, ⟨37, true, (204043/500000)⟩, ⟨34, true, (428143/1000000)⟩, ⟨27, true, (312177/1000000)⟩, ⟨35, true, (730679/1000000)⟩, ⟨67, true, (28443/250000)⟩, ⟨678, true, (9689/50000)⟩, ⟨78, true, (6087/25000)⟩, ⟨578, true, (26273/250000)⟩, ⟨378, false, (357977/1000000)⟩, ⟨367, false, (337649/1000000)⟩, ⟨78, false, (406283/1000000)⟩, ⟨17, true, (72199/500000)⟩, ⟨37, false, (142739/250000)⟩, ⟨356, false, (270353/500000)⟩, ⟨478, true, (6393/62500)⟩, ⟨56, false, (43197/125000)⟩, ⟨567, true, (110057/1000000)⟩, ⟨356, true, (205331/500000)⟩, ⟨346, true, (59081/250000)⟩, ⟨467, true, (63839/500000)⟩, ⟨146, true, (228931/1000000)⟩, ⟨135, false, (405141/500000)⟩, ⟨134, false, (167337/250000)⟩, ⟨378, true, (34971/200000)⟩, ⟨349, true, (44193/125000)⟩, ⟨123, true, (288813/1000000)⟩, ⟨235, true, (427389/1000000)⟩, ⟨38, true, (199849/500000)⟩, ⟨28, true, (83703/250000)⟩, ⟨347, true, (20943/125000)⟩, ⟨47, true, (69451/500000)⟩, ⟨237, true, (241389/1000000)⟩, ⟨256, true, (217/1600)⟩, ⟨345, true, (94859/500000)⟩, ⟨48, true, (177819/1000000)⟩, ⟨59, true, (31497/250000)⟩, ⟨15, true, (64683/500000)⟩, ⟨156, false, (7669/15625)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 24, 30, 33, 35, 37, 38, 39, 41, 42, 44, 45, 46, 49, 52, 53, 56, 58, 61, 62, 64, 67, 69, 70, 73, 76, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 69, [25, 16, 14], ⟨568, true, (408929/1000000)⟩⟩, ⟨.polynomial 99, [11, 85, 88, 9, 61], ⟨14, true, (25427/125000)⟩⟩, ⟨.polynomial 95, [12, 85, 88, 45, 63], ⟨46, true, (24881/250000)⟩⟩, ⟨.polynomial 3, [90, 10, 39, 48, 65], ⟨18, true, (117783/500000)⟩⟩, ⟨.polynomial 4, [16, 88, 91, 48, 64], ⟨15, true, (131221/1000000)⟩⟩, ⟨.polynomial 5, [17, 88, 91, 12, 66], ⟨56, true, (207337/1000000)⟩⟩, ⟨.polynomial 8, [18, 83, 42, 48, 69], ⟨358, true, (4731/25000)⟩⟩, ⟨.polynomial 11, [85, 78, 84, 9, 59], ⟨148, true, (75393/500000)⟩⟩]
def state47 : List Endpoint := [⟨148, true, (75393/500000)⟩, ⟨358, true, (4731/25000)⟩, ⟨56, true, (207337/1000000)⟩, ⟨15, true, (131221/1000000)⟩, ⟨18, true, (117783/500000)⟩, ⟨46, true, (24881/250000)⟩, ⟨14, true, (25427/125000)⟩, ⟨568, true, (408929/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 14, [20, 76, 3, 82, 38], ⟨59, true, (64523/500000)⟩⟩, ⟨.polynomial 71, [21, 34, 3, 84, 31], ⟨57, true, (92193/500000)⟩⟩, ⟨.polynomial 15, [45, 78, 16, 84, 40], ⟨259, true, (104303/500000)⟩⟩, ⟨.polynomial 100, [53, 36, 86, 12, 33], ⟨457, true, (95749/1000000)⟩⟩, ⟨.polynomial 72, [46, 12, 15, 90, 68], ⟨139, true, (161901/500000)⟩⟩, ⟨.polynomial 73, [99, 12, 96, 39, 37], ⟨368, true, (55141/250000)⟩⟩, ⟨.polynomial 73, [38, 61, 97, 40, 13], ⟨36, false, (113967/500000)⟩⟩, ⟨.polynomial 74, [56, 88, 95, 41, 61], ⟨236, true, (10351/100000)⟩⟩]
def state48 : List Endpoint := [⟨236, true, (10351/100000)⟩, ⟨36, false, (113967/500000)⟩, ⟨368, true, (55141/250000)⟩, ⟨139, true, (161901/500000)⟩, ⟨457, true, (95749/1000000)⟩, ⟨259, true, (104303/500000)⟩, ⟨57, true, (92193/500000)⟩, ⟨59, true, (64523/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 96, [91, 30, 48, 41, 34], ⟨578, true, (110367/1000000)⟩⟩, ⟨.polynomial 75, [53, 88, 24, 94, 67], ⟨48, true, (46219/250000)⟩⟩, ⟨.polynomial 76, [59, 54, 17, 108, 23, 104, 80], ⟨268, true, (7717/50000)⟩⟩, ⟨.polynomial 77, [19, 105, 6, 16, 52, 104, 50], ⟨69, true, (72913/500000)⟩⟩, ⟨.polynomial 101, [58, 103, 43, 106, 97, 33, 37], ⟨46, true, (99657/1000000)⟩⟩, ⟨.polynomial 78, [92, 30, 14, 60, 98, 11, 40], ⟨345, true, (200317/1000000)⟩⟩, ⟨.polynomial 23, [92, 27, 45, 28, 14, 103, 79], ⟨178, true, (72647/500000)⟩⟩, ⟨.polynomial 25, [35, 102, 97, 111, 14, 7, 83], ⟨256, true, (34127/250000)⟩⟩]
def state49 : List Endpoint := [⟨256, true, (34127/250000)⟩, ⟨178, true, (72647/500000)⟩, ⟨345, true, (200317/1000000)⟩, ⟨46, true, (99657/1000000)⟩, ⟨69, true, (72913/500000)⟩, ⟨268, true, (7717/50000)⟩, ⟨48, true, (46219/250000)⟩, ⟨578, true, (110367/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 97, [92, 64, 11, 105, 98, 28, 54], ⟨279, true, (196041/1000000)⟩⟩, ⟨.polynomial 102, [36, 18, 40, 60, 62, 100, 87], ⟨278, true, (228763/1000000)⟩⟩, ⟨.polynomial 92, [108, 101, 96, 61, 30, 4, 56], ⟨247, true, (40603/200000)⟩⟩, ⟨.polynomial 27, [62, 97, 102, 109, 108, 105, 76], ⟨237, true, (120741/500000)⟩⟩, ⟨.polynomial 30, [54, 98, 53, 106, 103, 57, 77], ⟨367, true, (5073/25000)⟩⟩, ⟨.polynomial 32, [41, 99, 24, 67, 116, 17, 59], ⟨47, true, (28793/200000)⟩⟩, ⟨.polynomial 80, [42, 53, 23, 0, 66, 18, 88], ⟨347, true, (86951/500000)⟩⟩, ⟨.polynomial 33, [113, 98, 31, 112, 34, 19, 86], ⟨157, true, (73387/500000)⟩⟩]
def state50 : List Endpoint := [⟨157, true, (73387/500000)⟩, ⟨347, true, (86951/500000)⟩, ⟨47, true, (28793/200000)⟩, ⟨367, true, (5073/25000)⟩, ⟨237, true, (120741/500000)⟩, ⟨247, true, (40603/200000)⟩, ⟨278, true, (228763/1000000)⟩, ⟨279, true, (196041/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨157, true, (73387/500000)⟩, ⟨347, true, (86951/500000)⟩, ⟨47, true, (28793/200000)⟩, ⟨367, true, (5073/25000)⟩, ⟨237, true, (120741/500000)⟩, ⟨247, true, (40603/200000)⟩, ⟨278, true, (228763/1000000)⟩, ⟨279, true, (196041/1000000)⟩, ⟨256, true, (34127/250000)⟩, ⟨178, true, (72647/500000)⟩, ⟨345, true, (200317/1000000)⟩, ⟨46, true, (99657/1000000)⟩, ⟨69, true, (72913/500000)⟩, ⟨268, true, (7717/50000)⟩, ⟨48, true, (46219/250000)⟩, ⟨578, true, (110367/1000000)⟩, ⟨236, true, (10351/100000)⟩, ⟨36, false, (113967/500000)⟩, ⟨368, true, (55141/250000)⟩, ⟨457, true, (95749/1000000)⟩, ⟨259, true, (104303/500000)⟩, ⟨57, true, (92193/500000)⟩, ⟨59, true, (64523/500000)⟩, ⟨148, true, (75393/500000)⟩, ⟨358, true, (4731/25000)⟩, ⟨56, true, (207337/1000000)⟩, ⟨15, true, (131221/1000000)⟩, ⟨18, true, (117783/500000)⟩, ⟨14, true, (25427/125000)⟩, ⟨568, true, (408929/1000000)⟩, ⟨149, true, (349497/1000000)⟩, ⟨129, true, (91689/250000)⟩, ⟨127, true, (190477/500000)⟩, ⟨35, true, (730679/1000000)⟩, ⟨67, true, (28443/250000)⟩, ⟨678, true, (9689/50000)⟩, ⟨78, true, (6087/25000)⟩, ⟨17, true, (72199/500000)⟩, ⟨37, false, (142739/250000)⟩, ⟨478, true, (6393/62500)⟩, ⟨567, true, (110057/1000000)⟩, ⟨346, true, (59081/250000)⟩, ⟨467, true, (63839/500000)⟩, ⟨156, false, (7669/15625)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 35, 36, 44, 45, 46, 47, 52, 53, 55, 57, 59, 60, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 35, [73, 80, 26, 18, 84, 29, 59], ⟨168, true, (224257/1000000)⟩⟩, ⟨.polynomial 37, [86, 81, 14], ⟨28, true, (17017/50000)⟩⟩, ⟨.polynomial 83, [85, 13, 43], ⟨34, true, (428981/1000000)⟩⟩, ⟨.polynomial 39, [86, 37, 6], ⟨37, true, (102423/250000)⟩⟩, ⟨.polynomial 40, [87, 84, 22], ⟨38, true, (101641/250000)⟩⟩, ⟨.polynomial 41, [26, 41, 20], ⟨58, true, (538233/1000000)⟩⟩, ⟨.polynomial 42, [10, 84, 78], ⟨235, true, (213741/500000)⟩⟩, ⟨.polynomial 85, [23, 84, 77], ⟨123, true, (28951/100000)⟩⟩]
def state51 : List Endpoint := [⟨123, true, (28951/100000)⟩, ⟨235, true, (213741/500000)⟩, ⟨58, true, (538233/1000000)⟩, ⟨38, true, (101641/250000)⟩, ⟨37, true, (102423/250000)⟩, ⟨34, true, (428981/1000000)⟩, ⟨28, true, (17017/50000)⟩, ⟨168, true, (224257/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 43, [13, 15, 74], ⟨249, true, (61507/125000)⟩⟩, ⟨.polynomial 44, [87, 15, 24], ⟨258, true, (43213/100000)⟩⟩, ⟨.polynomial 48, [11, 79, 76], ⟨349, true, (179951/500000)⟩⟩, ⟨.polynomial 49, [30, 78, 11], ⟨145, true, (335523/1000000)⟩⟩, ⟨.polynomial 103, [31, 54, 52], ⟨456, true, (83371/250000)⟩⟩, ⟨.polynomial 51, [13, 28, 22], ⟨158, true, (80487/200000)⟩⟩, ⟨.polynomial 52, [54, 29, 49], ⟨568, true, (103551/250000)⟩⟩, ⟨.polynomial 93, [10, 53], ⟨378, true, (44913/250000)⟩⟩]
def state52 : List Endpoint := [⟨378, true, (44913/250000)⟩, ⟨568, true, (103551/250000)⟩, ⟨158, true, (80487/200000)⟩, ⟨456, true, (83371/250000)⟩, ⟨145, true, (335523/1000000)⟩, ⟨349, true, (179951/500000)⟩, ⟨258, true, (43213/100000)⟩, ⟨249, true, (61507/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 54, [9, 70], ⟨234, true, (139151/1000000)⟩⟩, ⟨.polynomial 56, [5], ⟨134, false, (664477/1000000)⟩⟩, ⟨.polynomial 86, [28], ⟨135, false, (799683/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [82, 27, 44, 104, 100, 50, 84], ⟨169, true, (46207/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 33, 100, 105, 48, 99, 43], ⟨146, true, (230039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 34, 101, 106, 23, 26, 60], ⟨467, true, (131723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [84, 35, 102, 107, 59, 54, 31], ⟨167, true, (92769/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [84, 99, 35, 108, 20, 6, 12], ⟨346, true, (238581/1000000)⟩⟩]
def state53 : List Endpoint := [⟨346, true, (238581/1000000)⟩, ⟨167, true, (92769/500000)⟩, ⟨467, true, (131723/1000000)⟩, ⟨146, true, (230039/1000000)⟩, ⟨169, true, (46207/250000)⟩, ⟨135, false, (799683/1000000)⟩, ⟨134, false, (664477/1000000)⟩, ⟨234, true, (139151/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [85, 100, 36, 109, 57, 17, 95], ⟨356, true, (412299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [86, 101, 37, 110, 46, 103, 89], ⟨567, true, (27699/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [85, 1, 51, 109, 85], ⟨56, false, (343939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [86, 2, 52, 110, 41, 101, 95], ⟨468, true, (27521/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [87, 100, 49, 24, 42, 102, 96], ⟨478, true, (103061/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [87, 47, 109, 112, 26, 43], ⟨46, true, (100821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [88, 48, 110, 113, 63, 24], ⟨56, true, (208409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [89, 49, 111, 114, 90, 55], ⟨356, false, (269597/500000)⟩⟩]
def state54 : List Endpoint := [⟨356, false, (269597/500000)⟩, ⟨56, true, (208409/1000000)⟩, ⟨46, true, (100821/1000000)⟩, ⟨478, true, (103061/1000000)⟩, ⟨468, true, (27521/200000)⟩, ⟨56, false, (343939/1000000)⟩, ⟨567, true, (27699/250000)⟩, ⟨356, true, (412299/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [90, 50, 112, 115, 58, 105, 18], ⟨156, true, (237949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [87, 52, 111, 38, 64, 63, 98], ⟨179, true, (165559/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [84, 14, 110, 111, 113, 25], ⟨246, true, (43413/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [83, 101, 104, 36, 51, 0, 111], ⟨267, true, (6617/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 10, 39, 108, 95, 53], ⟨37, false, (567571/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 11, 40, 109, 70, 6], ⟨57, true, (186089/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [6, 12, 41, 110, 122, 64, 120], ⟨17, true, (36401/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [7, 13, 42, 111, 34, 94, 119], ⟨78, false, (402097/1000000)⟩⟩]
def state55 : List Endpoint := [⟨78, false, (402097/1000000)⟩, ⟨17, true, (36401/250000)⟩, ⟨57, true, (186089/1000000)⟩, ⟨37, false, (567571/1000000)⟩, ⟨267, true, (6617/62500)⟩, ⟨246, true, (43413/250000)⟩, ⟨179, true, (165559/1000000)⟩, ⟨156, true, (237949/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨78, false, (402097/1000000)⟩, ⟨17, true, (36401/250000)⟩, ⟨57, true, (186089/1000000)⟩, ⟨37, false, (567571/1000000)⟩, ⟨267, true, (6617/62500)⟩, ⟨179, true, (165559/1000000)⟩, ⟨156, true, (237949/1000000)⟩, ⟨356, false, (269597/500000)⟩, ⟨56, true, (208409/1000000)⟩, ⟨46, true, (100821/1000000)⟩, ⟨478, true, (103061/1000000)⟩, ⟨468, true, (27521/200000)⟩, ⟨56, false, (343939/1000000)⟩, ⟨567, true, (27699/250000)⟩, ⟨356, true, (412299/1000000)⟩, ⟨346, true, (238581/1000000)⟩, ⟨167, true, (92769/500000)⟩, ⟨467, true, (131723/1000000)⟩, ⟨146, true, (230039/1000000)⟩, ⟨169, true, (46207/250000)⟩, ⟨135, false, (799683/1000000)⟩, ⟨134, false, (664477/1000000)⟩, ⟨378, true, (44913/250000)⟩, ⟨568, true, (103551/250000)⟩, ⟨456, true, (83371/250000)⟩, ⟨349, true, (179951/500000)⟩, ⟨258, true, (43213/100000)⟩, ⟨249, true, (61507/125000)⟩, ⟨123, true, (28951/100000)⟩, ⟨235, true, (213741/500000)⟩, ⟨58, true, (538233/1000000)⟩, ⟨38, true, (101641/250000)⟩, ⟨28, true, (17017/50000)⟩, ⟨168, true, (224257/1000000)⟩, ⟨157, true, (73387/500000)⟩, ⟨347, true, (86951/500000)⟩, ⟨47, true, (28793/200000)⟩, ⟨367, true, (5073/25000)⟩, ⟨237, true, (120741/500000)⟩, ⟨256, true, (34127/250000)⟩, ⟨178, true, (72647/500000)⟩, ⟨345, true, (200317/1000000)⟩, ⟨48, true, (46219/250000)⟩, ⟨578, true, (110367/1000000)⟩, ⟨259, true, (104303/500000)⟩, ⟨59, true, (64523/500000)⟩, ⟨15, true, (131221/1000000)⟩, ⟨18, true, (117783/500000)⟩, ⟨156, false, (7669/15625)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 48, 49, 50, 54, 55, 60, 62, 66, 67, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [7, 13, 37, 77, 7], ⟨367, false, (167699/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,8, true⟩, [8, 14, 38, 78, 53, 50], ⟨378, false, (14281/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [9, 15, 39, 79, 43, 26], ⟨457, true, (98681/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [54, 37, 75, 0, 45, 33, 50], ⟨78, true, (10191/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [55, 38, 76, 1, 15, 27, 37], ⟨678, true, (200877/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [55, 45, 48, 39, 13, 92, 90], ⟨67, true, (115193/1000000)⟩⟩, ⟨.polynomial 57, [0, 19], ⟨35, true, (732839/1000000)⟩⟩, ⟨.polynomial 87, [97, 1, 11], ⟨27, true, (62813/200000)⟩⟩]
def state56 : List Endpoint := [⟨27, true, (62813/200000)⟩, ⟨35, true, (732839/1000000)⟩, ⟨67, true, (115193/1000000)⟩, ⟨678, true, (200877/1000000)⟩, ⟨78, true, (10191/40000)⟩, ⟨457, true, (98681/1000000)⟩, ⟨378, false, (14281/40000)⟩, ⟨367, false, (167699/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 0, [96, 17, 23], ⟨34, true, (216201/500000)⟩⟩, ⟨.polynomial 58, [97, 3, 46], ⟨37, true, (411113/1000000)⟩⟩, ⟨.polynomial 104, [46, 12, 7], ⟨45, true, (85747/200000)⟩⟩, ⟨.polynomial 59, [13, 7, 54], ⟨58, true, (551231/1000000)⟩⟩, ⟨.polynomial 62, [51, 94, 18], ⟨125, true, (467457/1000000)⟩⟩, ⟨.polynomial 64, [95, 17, 29], ⟨127, true, (38441/100000)⟩⟩, ⟨.polynomial 65, [96, 95, 33], ⟨129, true, (92707/250000)⟩⟩, ⟨.polynomial 67, [12, 87, 49], ⟨145, true, (67691/200000)⟩⟩]
def state57 : List Endpoint := [⟨145, true, (67691/200000)⟩, ⟨129, true, (92707/250000)⟩, ⟨127, true, (38441/100000)⟩, ⟨125, true, (467457/1000000)⟩, ⟨58, true, (551231/1000000)⟩, ⟨45, true, (85747/200000)⟩, ⟨37, true, (411113/1000000)⟩, ⟨34, true, (216201/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 94, [13, 33, 29], ⟨456, true, (853/2500)⟩⟩, ⟨.polynomial 68, [89, 88, 22], ⟨149, true, (351559/1000000)⟩⟩, ⟨.polynomial 69, [31, 61, 13], ⟨568, true, (10551/25000)⟩⟩, ⟨.polynomial 105, [10, 65, 108, 8, 83], ⟨14, true, (41533/200000)⟩⟩, ⟨.polynomial 95, [11, 105, 108, 62, 83], ⟨46, true, (101383/1000000)⟩⟩, ⟨.polynomial 3, [110, 9, 52, 67, 85], ⟨18, true, (60979/250000)⟩⟩, ⟨.polynomial 4, [15, 108, 111, 67, 84], ⟨15, true, (132563/1000000)⟩⟩, ⟨.polynomial 5, [16, 108, 111, 11, 86], ⟨56, true, (210899/1000000)⟩⟩]
def state58 : List Endpoint := [⟨56, true, (210899/1000000)⟩, ⟨15, true, (132563/1000000)⟩, ⟨18, true, (60979/250000)⟩, ⟨46, true, (101383/1000000)⟩, ⟨14, true, (41533/200000)⟩, ⟨568, true, (10551/25000)⟩, ⟨149, true, (351559/1000000)⟩, ⟨456, true, (853/2500)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 106, [53, 9, 52, 68, 80], ⟨239, true, (283873/1000000)⟩⟩, ⟨.polynomial 8, [18, 104, 56, 66, 90], ⟨358, true, (196891/1000000)⟩⟩, ⟨.polynomial 11, [106, 99, 105, 10, 80], ⟨148, true, (151999/1000000)⟩⟩, ⟨.polynomial 14, [20, 97, 4, 103, 47], ⟨59, true, (5259/40000)⟩⟩, ⟨.polynomial 71, [21, 41, 4, 105, 35], ⟨57, true, (93481/500000)⟩⟩, ⟨.polynomial 15, [58, 99, 16, 105, 49], ⟨259, true, (53201/250000)⟩⟩, ⟨.polynomial 100, [71, 43, 107, 13, 37], ⟨457, true, (25003/250000)⟩⟩, ⟨.polynomial 72, [59, 13, 16, 111, 89], ⟨139, true, (16353/50000)⟩⟩]
def state59 : List Endpoint := [⟨139, true, (16353/50000)⟩, ⟨457, true, (25003/250000)⟩, ⟨259, true, (53201/250000)⟩, ⟨57, true, (93481/500000)⟩, ⟨59, true, (5259/40000)⟩, ⟨148, true, (151999/1000000)⟩, ⟨358, true, (196891/1000000)⟩, ⟨239, true, (283873/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 73, [120, 13, 117, 46, 44], ⟨368, true, (112801/500000)⟩⟩, ⟨.polynomial 73, [45, 82, 118, 47, 14], ⟨36, false, (219017/1000000)⟩⟩, ⟨.polynomial 74, [73, 109, 116, 48, 82], ⟨236, true, (25997/250000)⟩⟩, ⟨.polynomial 96, [112, 30, 57, 48, 34], ⟨578, true, (57523/500000)⟩⟩, ⟨.polynomial 75, [67, 109, 24, 115, 88], ⟨48, true, (47529/250000)⟩⟩, ⟨.polynomial 76, [76, 68, 18, 129, 63, 125, 101], ⟨268, true, (158891/1000000)⟩⟩, ⟨.polynomial 77, [20, 126, 6, 17, 63, 125, 59], ⟨69, true, (149477/1000000)⟩⟩, ⟨.polynomial 101, [74, 124, 49, 127, 118, 33, 37], ⟨46, true, (102151/1000000)⟩⟩]
def state60 : List Endpoint := [⟨46, true, (102151/1000000)⟩, ⟨69, true, (149477/1000000)⟩, ⟨268, true, (158891/1000000)⟩, ⟨48, true, (47529/250000)⟩, ⟨578, true, (57523/500000)⟩, ⟨236, true, (25997/250000)⟩, ⟨36, false, (219017/1000000)⟩, ⟨368, true, (112801/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨46, true, (102151/1000000)⟩, ⟨69, true, (149477/1000000)⟩, ⟨268, true, (158891/1000000)⟩, ⟨48, true, (47529/250000)⟩, ⟨578, true, (57523/500000)⟩, ⟨236, true, (25997/250000)⟩, ⟨36, false, (219017/1000000)⟩, ⟨368, true, (112801/500000)⟩, ⟨139, true, (16353/50000)⟩, ⟨457, true, (25003/250000)⟩, ⟨259, true, (53201/250000)⟩, ⟨57, true, (93481/500000)⟩, ⟨59, true, (5259/40000)⟩, ⟨148, true, (151999/1000000)⟩, ⟨358, true, (196891/1000000)⟩, ⟨239, true, (283873/1000000)⟩, ⟨56, true, (210899/1000000)⟩, ⟨15, true, (132563/1000000)⟩, ⟨18, true, (60979/250000)⟩, ⟨14, true, (41533/200000)⟩, ⟨568, true, (10551/25000)⟩, ⟨149, true, (351559/1000000)⟩, ⟨129, true, (92707/250000)⟩, ⟨127, true, (38441/100000)⟩, ⟨125, true, (467457/1000000)⟩, ⟨37, true, (411113/1000000)⟩, ⟨34, true, (216201/500000)⟩, ⟨27, true, (62813/200000)⟩, ⟨35, true, (732839/1000000)⟩, ⟨67, true, (115193/1000000)⟩, ⟨678, true, (200877/1000000)⟩, ⟨78, true, (10191/40000)⟩, ⟨78, false, (402097/1000000)⟩, ⟨17, true, (36401/250000)⟩, ⟨37, false, (567571/1000000)⟩, ⟨478, true, (103061/1000000)⟩, ⟨567, true, (27699/250000)⟩, ⟨356, true, (412299/1000000)⟩, ⟨467, true, (131723/1000000)⟩, ⟨146, true, (230039/1000000)⟩, ⟨135, false, (799683/1000000)⟩, ⟨258, true, (43213/100000)⟩, ⟨249, true, (61507/125000)⟩, ⟨235, true, (213741/500000)⟩, ⟨38, true, (101641/250000)⟩, ⟨28, true, (17017/50000)⟩, ⟨347, true, (86951/500000)⟩, ⟨47, true, (28793/200000)⟩, ⟨237, true, (120741/500000)⟩, ⟨156, false, (7669/15625)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 40, 41, 43, 50, 53, 54, 57, 58, 60, 66, 67, 69, 71, 72, 75, 76, 78, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 78, [74, 25, 14, 47, 80, 11, 32], ⟨345, true, (208821/1000000)⟩⟩, ⟨.polynomial 23, [74, 42, 36, 25, 14, 85, 61], ⟨178, true, (148551/1000000)⟩⟩, ⟨.polynomial 25, [30, 84, 79, 93, 14, 7, 65], ⟨256, true, (34291/250000)⟩⟩, ⟨.polynomial 97, [74, 51, 11, 87, 80, 26, 43], ⟨279, true, (40047/200000)⟩⟩, ⟨.polynomial 107, [30, 86, 4, 19, 93, 46, 71], ⟨346, true, (240749/1000000)⟩⟩, ⟨.polynomial 102, [32, 19, 36, 48, 50, 83, 70], ⟨278, true, (238331/1000000)⟩⟩, ⟨.polynomial 92, [91, 84, 79, 49, 29, 5, 46], ⟨247, true, (21067/100000)⟩⟩, ⟨.polynomial 27, [50, 80, 85, 92, 91, 88, 59], ⟨237, true, (120749/500000)⟩⟩]
def state61 : List Endpoint := [⟨237, true, (120749/500000)⟩, ⟨247, true, (21067/100000)⟩, ⟨278, true, (238331/1000000)⟩, ⟨346, true, (240749/1000000)⟩, ⟨279, true, (40047/200000)⟩, ⟨256, true, (34291/250000)⟩, ⟨178, true, (148551/1000000)⟩, ⟨345, true, (208821/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 30, [45, 81, 44, 89, 86, 47, 60], ⟨367, true, (12751/62500)⟩⟩, ⟨.polynomial 32, [37, 82, 26, 55, 99, 18, 49], ⟨47, true, (74473/500000)⟩⟩, ⟨.polynomial 80, [38, 45, 24, 0, 54, 19, 71], ⟨347, true, (22553/125000)⟩⟩, ⟨.polynomial 33, [96, 81, 32, 95, 33, 20, 69], ⟨157, true, (149509/1000000)⟩⟩, ⟨.polynomial 35, [91, 98, 29, 19, 102, 32, 77], ⟨168, true, (229699/1000000)⟩⟩, ⟨.polynomial 37, [104, 99, 15], ⟨28, true, (344891/1000000)⟩⟩, ⟨.polynomial 83, [103, 14, 9], ⟨34, true, (4359/10000)⟩⟩, ⟨.polynomial 39, [104, 44, 6], ⟨37, true, (412209/1000000)⟩⟩]
def state62 : List Endpoint := [⟨37, true, (412209/1000000)⟩, ⟨34, true, (4359/10000)⟩, ⟨28, true, (344891/1000000)⟩, ⟨168, true, (229699/1000000)⟩, ⟨157, true, (149509/1000000)⟩, ⟨347, true, (22553/125000)⟩, ⟨47, true, (74473/500000)⟩, ⟨367, true, (12751/62500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 40, [105, 102, 23], ⟨38, true, (205801/500000)⟩⟩, ⟨.polynomial 41, [28, 48, 21], ⟨58, true, (556783/1000000)⟩⟩, ⟨.polynomial 42, [10, 102, 96], ⟨235, true, (213749/500000)⟩⟩, ⟨.polynomial 85, [24, 102, 95], ⟨123, true, (72497/250000)⟩⟩, ⟨.polynomial 43, [13, 16, 92], ⟨249, true, (100781/200000)⟩⟩, ⟨.polynomial 44, [105, 15, 25], ⟨258, true, (446377/1000000)⟩⟩, ⟨.polynomial 48, [11, 97, 94], ⟨349, true, (45803/125000)⟩⟩, ⟨.polynomial 49, [32, 96, 11], ⟨145, true, (342521/1000000)⟩⟩]
def state63 : List Endpoint := [⟨145, true, (342521/1000000)⟩, ⟨349, true, (45803/125000)⟩, ⟨258, true, (446377/1000000)⟩, ⟨249, true, (100781/200000)⟩, ⟨123, true, (72497/250000)⟩, ⟨235, true, (213749/500000)⟩, ⟨58, true, (556783/1000000)⟩, ⟨38, true, (205801/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 103, [33, 62, 60], ⟨456, true, (342531/1000000)⟩⟩, ⟨.polynomial 51, [13, 29, 23], ⟨158, true, (206553/500000)⟩⟩, ⟨.polynomial 52, [62, 30, 56], ⟨568, true, (426719/1000000)⟩⟩, ⟨.polynomial 93, [10, 61], ⟨378, true, (4581/25000)⟩⟩, ⟨.polynomial 54, [9, 88], ⟨234, true, (34789/250000)⟩⟩, ⟨.polynomial 56, [5], ⟨134, false, (657479/1000000)⟩⟩, ⟨.polynomial 86, [29], ⟨135, false, (791179/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [100, 28, 47, 122, 118, 53, 102], ⟨169, true, (37559/200000)⟩⟩]
def state64 : List Endpoint := [⟨169, true, (37559/200000)⟩, ⟨135, false, (791179/1000000)⟩, ⟨134, false, (657479/1000000)⟩, ⟨234, true, (34789/250000)⟩, ⟨378, true, (4581/25000)⟩, ⟨568, true, (426719/1000000)⟩, ⟨158, true, (206553/500000)⟩, ⟨456, true, (342531/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [100, 34, 118, 123, 51, 117, 45], ⟨146, true, (232387/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [101, 35, 119, 124, 23, 26, 68], ⟨467, true, (135287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [102, 36, 120, 125, 67, 57, 32], ⟨167, true, (187489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [102, 117, 36, 126, 20, 6, 12], ⟨346, true, (241201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [103, 118, 37, 127, 64, 17, 113], ⟨356, true, (20693/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [104, 119, 38, 128, 48, 121, 107], ⟨567, true, (55649/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [103, 1, 54, 127, 103], ⟨56, false, (171189/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [104, 2, 55, 128, 42, 119, 113], ⟨468, true, (140327/1000000)⟩⟩]
def state65 : List Endpoint := [⟨468, true, (140327/1000000)⟩, ⟨56, false, (171189/500000)⟩, ⟨567, true, (55649/500000)⟩, ⟨356, true, (20693/50000)⟩, ⟨346, true, (241201/1000000)⟩, ⟨167, true, (187489/1000000)⟩, ⟨467, true, (135287/1000000)⟩, ⟨146, true, (232387/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨468, true, (140327/1000000)⟩, ⟨56, false, (171189/500000)⟩, ⟨567, true, (55649/500000)⟩, ⟨356, true, (20693/50000)⟩, ⟨346, true, (241201/1000000)⟩, ⟨167, true, (187489/1000000)⟩, ⟨467, true, (135287/1000000)⟩, ⟨146, true, (232387/1000000)⟩, ⟨169, true, (37559/200000)⟩, ⟨135, false, (791179/1000000)⟩, ⟨134, false, (657479/1000000)⟩, ⟨378, true, (4581/25000)⟩, ⟨568, true, (426719/1000000)⟩, ⟨158, true, (206553/500000)⟩, ⟨456, true, (342531/1000000)⟩, ⟨349, true, (45803/125000)⟩, ⟨258, true, (446377/1000000)⟩, ⟨249, true, (100781/200000)⟩, ⟨123, true, (72497/250000)⟩, ⟨235, true, (213749/500000)⟩, ⟨58, true, (556783/1000000)⟩, ⟨38, true, (205801/500000)⟩, ⟨37, true, (412209/1000000)⟩, ⟨34, true, (4359/10000)⟩, ⟨28, true, (344891/1000000)⟩, ⟨168, true, (229699/1000000)⟩, ⟨157, true, (149509/1000000)⟩, ⟨347, true, (22553/125000)⟩, ⟨47, true, (74473/500000)⟩, ⟨367, true, (12751/62500)⟩, ⟨237, true, (120749/500000)⟩, ⟨247, true, (21067/100000)⟩, ⟨256, true, (34291/250000)⟩, ⟨178, true, (148551/1000000)⟩, ⟨345, true, (208821/1000000)⟩, ⟨48, true, (47529/250000)⟩, ⟨578, true, (57523/500000)⟩, ⟨236, true, (25997/250000)⟩, ⟨36, false, (219017/1000000)⟩, ⟨368, true, (112801/500000)⟩, ⟨457, true, (25003/250000)⟩, ⟨259, true, (53201/250000)⟩, ⟨57, true, (93481/500000)⟩, ⟨59, true, (5259/40000)⟩, ⟨358, true, (196891/1000000)⟩, ⟨15, true, (132563/1000000)⟩, ⟨18, true, (60979/250000)⟩, ⟨149, true, (351559/1000000)⟩, ⟨129, true, (92707/250000)⟩, ⟨35, true, (732839/1000000)⟩, ⟨156, false, (7669/15625)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 38, 39, 43, 44, 45, 46, 47, 49, 50, 51, 52, 54, 57, 58, 61, 62, 68, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [66, 79, 42, 22, 35, 81, 75], ⟨478, true, (20727/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [66, 40, 88, 91, 24, 36], ⟨46, true, (51409/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [67, 41, 89, 92, 51, 22], ⟨56, true, (211811/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [68, 42, 90, 93, 69, 47], ⟨356, false, (268969/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [69, 43, 91, 94, 49, 84, 17], ⟨156, true, (240603/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [66, 45, 90, 36, 53, 52, 77], ⟨179, true, (168119/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [63, 14, 89, 90, 92, 23], ⟨246, true, (43921/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [62, 80, 83, 34, 44, 0, 90], ⟨267, true, (53113/500000)⟩⟩]
def state66 : List Endpoint := [⟨267, true, (53113/500000)⟩, ⟨246, true, (43921/250000)⟩, ⟨179, true, (168119/1000000)⟩, ⟨156, true, (240603/1000000)⟩, ⟨356, false, (268969/500000)⟩, ⟨56, true, (211811/1000000)⟩, ⟨46, true, (51409/500000)⟩, ⟨478, true, (20727/200000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 10, 37, 87, 74, 46], ⟨37, false, (564579/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 11, 38, 88, 58, 6], ⟨57, true, (2353/12500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [6, 12, 39, 89, 101, 55, 99], ⟨17, true, (146487/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [7, 13, 40, 90, 32, 73, 98], ⟨78, false, (199489/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [8, 14, 41, 91, 8], ⟨367, false, (8341/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,8, true⟩, [9, 15, 42, 92, 67, 64], ⟨378, false, (356327/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [10, 16, 43, 93, 48, 28], ⟨457, true, (51211/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [68, 41, 89, 0, 50, 35, 61], ⟨78, true, (131619/500000)⟩⟩]
def state67 : List Endpoint := [⟨78, true, (131619/500000)⟩, ⟨457, true, (51211/500000)⟩, ⟨378, false, (356327/1000000)⟩, ⟨367, false, (8341/25000)⟩, ⟨78, false, (199489/500000)⟩, ⟨17, true, (146487/1000000)⟩, ⟨57, true, (2353/12500)⟩, ⟨37, false, (564579/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [69, 42, 90, 1, 16, 28, 41], ⟨678, true, (206393/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [69, 50, 53, 43, 14, 106, 104], ⟨67, true, (116359/1000000)⟩⟩, ⟨.polynomial 57, [0, 20], ⟨35, true, (734507/1000000)⟩⟩, ⟨.polynomial 87, [111, 1, 11], ⟨27, true, (63117/200000)⟩⟩, ⟨.polynomial 0, [110, 18, 24], ⟨34, true, (437019/1000000)⟩⟩, ⟨.polynomial 58, [111, 3, 50], ⟨37, true, (3307/8000)⟩⟩, ⟨.polynomial 59, [12, 6, 58], ⟨58, true, (141631/250000)⟩⟩, ⟨.polynomial 62, [55, 107, 18], ⟨125, true, (470767/1000000)⟩⟩]
def state68 : List Endpoint := [⟨125, true, (470767/1000000)⟩, ⟨58, true, (141631/250000)⟩, ⟨37, true, (3307/8000)⟩, ⟨34, true, (437019/1000000)⟩, ⟨27, true, (63117/200000)⟩, ⟨35, true, (734507/1000000)⟩, ⟨67, true, (116359/1000000)⟩, ⟨678, true, (206393/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 64, [108, 16, 29], ⟨127, true, (77343/200000)⟩⟩, ⟨.polynomial 65, [109, 108, 33], ⟨129, true, (74759/200000)⟩⟩, ⟨.polynomial 67, [11, 100, 52], ⟨145, true, (344931/1000000)⟩⟩, ⟨.polynomial 94, [12, 33, 29], ⟨456, true, (349007/1000000)⟩⟩, ⟨.polynomial 68, [102, 101, 22], ⟨149, true, (354119/1000000)⟩⟩, ⟨.polynomial 69, [31, 65, 12], ⟨568, true, (432737/1000000)⟩⟩, ⟨.polynomial 95, [9, 117, 120, 65, 95], ⟨46, true, (51501/500000)⟩⟩, ⟨.polynomial 3, [122, 8, 52, 76, 97], ⟨18, true, (250369/1000000)⟩⟩]
def state69 : List Endpoint := [⟨18, true, (250369/1000000)⟩, ⟨46, true, (51501/500000)⟩, ⟨568, true, (432737/1000000)⟩, ⟨149, true, (354119/1000000)⟩, ⟨456, true, (349007/1000000)⟩, ⟨145, true, (344931/1000000)⟩, ⟨129, true, (74759/200000)⟩, ⟨127, true, (77343/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨18, true, (250369/1000000)⟩, ⟨46, true, (51501/500000)⟩, ⟨568, true, (432737/1000000)⟩, ⟨149, true, (354119/1000000)⟩, ⟨456, true, (349007/1000000)⟩, ⟨145, true, (344931/1000000)⟩, ⟨129, true, (74759/200000)⟩, ⟨127, true, (77343/200000)⟩, ⟨125, true, (470767/1000000)⟩, ⟨58, true, (141631/250000)⟩, ⟨37, true, (3307/8000)⟩, ⟨34, true, (437019/1000000)⟩, ⟨27, true, (63117/200000)⟩, ⟨35, true, (734507/1000000)⟩, ⟨67, true, (116359/1000000)⟩, ⟨678, true, (206393/1000000)⟩, ⟨78, true, (131619/500000)⟩, ⟨378, false, (356327/1000000)⟩, ⟨367, false, (8341/25000)⟩, ⟨78, false, (199489/500000)⟩, ⟨17, true, (146487/1000000)⟩, ⟨37, false, (564579/1000000)⟩, ⟨356, false, (268969/500000)⟩, ⟨478, true, (20727/200000)⟩, ⟨56, false, (171189/500000)⟩, ⟨567, true, (55649/500000)⟩, ⟨356, true, (20693/50000)⟩, ⟨467, true, (135287/1000000)⟩, ⟨146, true, (232387/1000000)⟩, ⟨135, false, (791179/1000000)⟩, ⟨134, false, (657479/1000000)⟩, ⟨378, true, (4581/25000)⟩, ⟨349, true, (45803/125000)⟩, ⟨258, true, (446377/1000000)⟩, ⟨249, true, (100781/200000)⟩, ⟨123, true, (72497/250000)⟩, ⟨235, true, (213749/500000)⟩, ⟨38, true, (205801/500000)⟩, ⟨28, true, (344891/1000000)⟩, ⟨347, true, (22553/125000)⟩, ⟨47, true, (74473/500000)⟩, ⟨237, true, (120749/500000)⟩, ⟨256, true, (34291/250000)⟩, ⟨345, true, (208821/1000000)⟩, ⟨259, true, (53201/250000)⟩, ⟨59, true, (5259/40000)⟩, ⟨156, false, (7669/15625)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 28, 31, 33, 34, 35, 38, 39, 41, 42, 43, 47, 48, 49, 50, 51, 53, 56, 59, 60, 62, 64, 66, 73, 75, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 4, [13, 84, 87, 45, 60], ⟨15, true, (133623/1000000)⟩⟩, ⟨.polynomial 5, [14, 84, 87, 10, 62], ⟨56, true, (42737/200000)⟩⟩, ⟨.polynomial 106, [38, 8, 37, 46, 56], ⟨239, true, (143617/500000)⟩⟩, ⟨.polynomial 8, [16, 80, 40, 46, 66], ⟨358, true, (20303/100000)⟩⟩, ⟨.polynomial 11, [82, 75, 81, 9, 56], ⟨148, true, (30647/200000)⟩⟩, ⟨.polynomial 14, [18, 73, 4, 79, 34], ⟨59, true, (133459/1000000)⟩⟩, ⟨.polynomial 71, [19, 31, 4, 81, 28], ⟨57, true, (188909/1000000)⟩⟩, ⟨.polynomial 100, [50, 32, 82, 11, 29], ⟨457, true, (103541/1000000)⟩⟩]
def state70 : List Endpoint := [⟨457, true, (103541/1000000)⟩, ⟨57, true, (188909/1000000)⟩, ⟨59, true, (133459/1000000)⟩, ⟨148, true, (30647/200000)⟩, ⟨358, true, (20303/100000)⟩, ⟨239, true, (143617/500000)⟩, ⟨56, true, (42737/200000)⟩, ⟨15, true, (133623/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 72, [43, 11, 14, 86, 64], ⟨139, true, (5153/15625)⟩⟩, ⟨.polynomial 73, [95, 11, 92, 35, 33], ⟨368, true, (5749/25000)⟩⟩, ⟨.polynomial 73, [34, 57, 93, 36, 12], ⟨36, false, (26487/125000)⟩⟩, ⟨.polynomial 74, [53, 84, 91, 37, 57], ⟨236, true, (13051/125000)⟩⟩, ⟨.polynomial 96, [87, 27, 43, 37, 30], ⟨578, true, (118657/1000000)⟩⟩, ⟨.polynomial 75, [50, 84, 22, 90, 63], ⟨48, true, (194151/1000000)⟩⟩, ⟨.polynomial 76, [56, 51, 16, 104, 47, 100, 76], ⟨268, true, (162751/1000000)⟩⟩, ⟨.polynomial 19, [93, 8, 85, 28, 54, 14, 74], ⟨137, true, (268957/1000000)⟩⟩]
def state71 : List Endpoint := [⟨137, true, (268957/1000000)⟩, ⟨268, true, (162751/1000000)⟩, ⟨48, true, (194151/1000000)⟩, ⟨578, true, (118657/1000000)⟩, ⟨236, true, (13051/125000)⟩, ⟨36, false, (26487/125000)⟩, ⟨368, true, (5749/25000)⟩, ⟨139, true, (5153/15625)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 77, [19, 102, 7, 17, 48, 101, 46], ⟨69, true, (76793/500000)⟩⟩, ⟨.polynomial 101, [56, 100, 40, 103, 94, 31, 34], ⟨46, true, (104507/1000000)⟩⟩, ⟨.polynomial 78, [89, 28, 14, 58, 95, 11, 37], ⟨345, true, (27023/125000)⟩⟩, ⟨.polynomial 108, [27, 102, 99, 28, 61, 19, 84], ⟨156, true, (15231/62500)⟩⟩, ⟨.polynomial 23, [90, 53, 43, 28, 15, 101, 77], ⟨178, true, (37881/250000)⟩⟩, ⟨.polynomial 25, [34, 100, 95, 109, 15, 9, 81], ⟨256, true, (27539/200000)⟩⟩, ⟨.polynomial 97, [90, 63, 13, 103, 96, 29, 51], ⟨279, true, (203523/1000000)⟩⟩, ⟨.polynomial 107, [34, 102, 5, 20, 109, 57, 87], ⟨346, true, (61523/250000)⟩⟩]
def state72 : List Endpoint := [⟨346, true, (61523/250000)⟩, ⟨279, true, (203523/1000000)⟩, ⟨256, true, (27539/200000)⟩, ⟨178, true, (37881/250000)⟩, ⟨156, true, (15231/62500)⟩, ⟨345, true, (27023/125000)⟩, ⟨46, true, (104507/1000000)⟩, ⟨69, true, (76793/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 102, [36, 20, 40, 60, 62, 99, 86], ⟨278, true, (7679/31250)⟩⟩, ⟨.polynomial 92, [107, 100, 95, 61, 32, 6, 54], ⟨247, true, (27143/125000)⟩⟩, ⟨.polynomial 27, [62, 96, 101, 108, 107, 104, 75], ⟨237, true, (241501/1000000)⟩⟩, ⟨.polynomial 30, [53, 97, 52, 105, 102, 55, 76], ⟨367, true, (25639/125000)⟩⟩, ⟨.polynomial 32, [41, 98, 27, 67, 115, 20, 57], ⟨47, true, (76661/500000)⟩⟩, ⟨.polynomial 80, [42, 52, 25, 0, 66, 21, 87], ⟨347, true, (185821/1000000)⟩⟩, ⟨.polynomial 33, [112, 97, 33, 111, 36, 22, 85], ⟨157, true, (75927/500000)⟩⟩, ⟨.polynomial 35, [107, 114, 30, 21, 118, 33, 93], ⟨168, true, (234181/1000000)⟩⟩]
def state73 : List Endpoint := [⟨168, true, (234181/1000000)⟩, ⟨157, true, (75927/500000)⟩, ⟨347, true, (185821/1000000)⟩, ⟨47, true, (76661/500000)⟩, ⟨367, true, (25639/125000)⟩, ⟨237, true, (241501/1000000)⟩, ⟨247, true, (27143/125000)⟩, ⟨278, true, (7679/31250)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨168, true, (234181/1000000)⟩, ⟨157, true, (75927/500000)⟩, ⟨347, true, (185821/1000000)⟩, ⟨47, true, (76661/500000)⟩, ⟨367, true, (25639/125000)⟩, ⟨237, true, (241501/1000000)⟩, ⟨247, true, (27143/125000)⟩, ⟨278, true, (7679/31250)⟩, ⟨346, true, (61523/250000)⟩, ⟨279, true, (203523/1000000)⟩, ⟨256, true, (27539/200000)⟩, ⟨178, true, (37881/250000)⟩, ⟨156, true, (15231/62500)⟩, ⟨345, true, (27023/125000)⟩, ⟨46, true, (104507/1000000)⟩, ⟨69, true, (76793/500000)⟩, ⟨137, true, (268957/1000000)⟩, ⟨268, true, (162751/1000000)⟩, ⟨48, true, (194151/1000000)⟩, ⟨578, true, (118657/1000000)⟩, ⟨236, true, (13051/125000)⟩, ⟨36, false, (26487/125000)⟩, ⟨368, true, (5749/25000)⟩, ⟨457, true, (103541/1000000)⟩, ⟨57, true, (188909/1000000)⟩, ⟨59, true, (133459/1000000)⟩, ⟨358, true, (20303/100000)⟩, ⟨56, true, (42737/200000)⟩, ⟨15, true, (133623/1000000)⟩, ⟨18, true, (250369/1000000)⟩, ⟨149, true, (354119/1000000)⟩, ⟨129, true, (74759/200000)⟩, ⟨127, true, (77343/200000)⟩, ⟨35, true, (734507/1000000)⟩, ⟨67, true, (116359/1000000)⟩, ⟨678, true, (206393/1000000)⟩, ⟨78, true, (131619/500000)⟩, ⟨17, true, (146487/1000000)⟩, ⟨37, false, (564579/1000000)⟩, ⟨478, true, (20727/200000)⟩, ⟨567, true, (55649/500000)⟩, ⟨467, true, (135287/1000000)⟩, ⟨156, false, (7669/15625)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 30, 31, 32, 35, 38, 39, 45, 46, 47, 48, 52, 53, 55, 57, 59, 78, 79, 80, 81, 82, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 37, [81, 76, 17], ⟨28, true, (348751/1000000)⟩⟩, ⟨.polynomial 83, [80, 15, 9], ⟨34, true, (443599/1000000)⟩⟩, ⟨.polynomial 39, [81, 36, 6], ⟨37, true, (414471/1000000)⟩⟩, ⟨.polynomial 40, [82, 79, 25], ⟨38, true, (10399/25000)⟩⟩, ⟨.polynomial 41, [28, 40, 23], ⟨58, true, (142701/250000)⟩⟩, ⟨.polynomial 42, [10, 79, 74], ⟨235, true, (427501/1000000)⟩⟩, ⟨.polynomial 85, [26, 79, 73], ⟨123, true, (36301/125000)⟩⟩, ⟨.polynomial 43, [13, 16, 70], ⟨249, true, (513667/1000000)⟩⟩]
def state74 : List Endpoint := [⟨249, true, (513667/1000000)⟩, ⟨123, true, (36301/125000)⟩, ⟨235, true, (427501/1000000)⟩, ⟨58, true, (142701/250000)⟩, ⟨38, true, (10399/25000)⟩, ⟨37, true, (414471/1000000)⟩, ⟨34, true, (443599/1000000)⟩, ⟨28, true, (348751/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 109, [18, 81, 20], ⟨125, true, (474391/1000000)⟩⟩, ⟨.polynomial 44, [83, 16, 28], ⟨258, true, (91477/200000)⟩⟩, ⟨.polynomial 48, [12, 76, 73], ⟨349, true, (371821/1000000)⟩⟩, ⟨.polynomial 110, [80, 27, 12], ⟨135, true, (513811/1000000)⟩⟩, ⟨.polynomial 49, [35, 76, 13], ⟨145, true, (69679/200000)⟩⟩, ⟨.polynomial 103, [36, 54, 53], ⟨456, true, (175063/500000)⟩⟩, ⟨.polynomial 52, [54, 33, 49], ⟨568, true, (109087/250000)⟩⟩, ⟨.polynomial 93, [11, 53], ⟨378, true, (186397/1000000)⟩⟩]
def state75 : List Endpoint := [⟨378, true, (186397/1000000)⟩, ⟨568, true, (109087/250000)⟩, ⟨456, true, (175063/500000)⟩, ⟨145, true, (69679/200000)⟩, ⟨135, true, (513811/1000000)⟩, ⟨349, true, (371821/1000000)⟩, ⟨258, true, (91477/200000)⟩, ⟨125, true, (474391/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 56, [3], ⟨134, false, (130321/200000)⟩⟩, ⟨.polynomial 86, [30], ⟨135, false, (97977/125000)⟩⟩, ⟨.polynomial 86, [6], ⟨345, false, (486189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [79, 29, 46, 100, 96, 50, 81], ⟨169, true, (190073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [79, 37, 96, 101, 23, 26, 59], ⟨467, true, (69183/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [80, 38, 97, 102, 58, 53, 32], ⟨167, true, (188981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [80, 94, 37, 103, 55, 16, 90], ⟨356, true, (51933/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [81, 95, 38, 104, 47, 97, 84], ⟨567, true, (111677/1000000)⟩⟩]
def state76 : List Endpoint := [⟨567, true, (111677/1000000)⟩, ⟨356, true, (51933/125000)⟩, ⟨167, true, (188981/1000000)⟩, ⟨467, true, (69183/500000)⟩, ⟨169, true, (190073/1000000)⟩, ⟨345, false, (486189/1000000)⟩, ⟨135, false, (97977/125000)⟩, ⟨134, false, (130321/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [80, 1, 51, 103, 80], ⟨56, false, (170387/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [81, 2, 52, 104, 43, 95, 90], ⟨468, true, (28497/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [82, 95, 50, 23, 44, 96, 91], ⟨478, true, (104077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [82, 49, 103, 106, 25, 45], ⟨46, true, (20949/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [83, 50, 104, 107, 61, 23], ⟨56, true, (53597/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [84, 51, 105, 108, 85, 55], ⟨356, false, (53693/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [81, 53, 104, 36, 61, 60, 92], ⟨179, true, (17033/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [79, 11, 103, 104, 106, 23], ⟨246, true, (177357/1000000)⟩⟩]
def state77 : List Endpoint := [⟨246, true, (177357/1000000)⟩, ⟨179, true, (17033/100000)⟩, ⟨356, false, (53693/100000)⟩, ⟨56, true, (53597/250000)⟩, ⟨46, true, (20949/200000)⟩, ⟨478, true, (104077/1000000)⟩, ⟨468, true, (28497/200000)⟩, ⟨56, false, (170387/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [79, 95, 98, 34, 52, 0, 104], ⟨267, true, (53261/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [3, 9, 37, 102, 89, 54], ⟨37, false, (140553/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [4, 10, 38, 103, 67, 5], ⟨57, true, (11869/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [5, 11, 39, 104, 115, 63, 113], ⟨17, true, (36801/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 12, 40, 105, 32, 88, 112], ⟨78, false, (396447/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [7, 13, 41, 106, 7], ⟨367, false, (332253/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,8, true⟩, [8, 14, 42, 107, 84, 81], ⟨378, false, (177893/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [9, 15, 43, 108, 52, 25], ⟨457, true, (13201/125000)⟩⟩]
def state78 : List Endpoint := [⟨457, true, (13201/125000)⟩, ⟨378, false, (177893/500000)⟩, ⟨367, false, (332253/1000000)⟩, ⟨78, false, (396447/1000000)⟩, ⟨17, true, (36801/250000)⟩, ⟨57, true, (11869/62500)⟩, ⟨37, false, (140553/250000)⟩, ⟨267, true, (53261/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨457, true, (13201/125000)⟩, ⟨378, false, (177893/500000)⟩, ⟨367, false, (332253/1000000)⟩, ⟨78, false, (396447/1000000)⟩, ⟨17, true, (36801/250000)⟩, ⟨57, true, (11869/62500)⟩, ⟨37, false, (140553/250000)⟩, ⟨267, true, (53261/500000)⟩, ⟨179, true, (17033/100000)⟩, ⟨356, false, (53693/100000)⟩, ⟨56, true, (53597/250000)⟩, ⟨46, true, (20949/200000)⟩, ⟨478, true, (104077/1000000)⟩, ⟨468, true, (28497/200000)⟩, ⟨56, false, (170387/500000)⟩, ⟨567, true, (111677/1000000)⟩, ⟨356, true, (51933/125000)⟩, ⟨167, true, (188981/1000000)⟩, ⟨467, true, (69183/500000)⟩, ⟨169, true, (190073/1000000)⟩, ⟨345, false, (486189/1000000)⟩, ⟨135, false, (97977/125000)⟩, ⟨134, false, (130321/200000)⟩, ⟨378, true, (186397/1000000)⟩, ⟨568, true, (109087/250000)⟩, ⟨135, true, (513811/1000000)⟩, ⟨349, true, (371821/1000000)⟩, ⟨258, true, (91477/200000)⟩, ⟨125, true, (474391/1000000)⟩, ⟨123, true, (36301/125000)⟩, ⟨235, true, (427501/1000000)⟩, ⟨58, true, (142701/250000)⟩, ⟨38, true, (10399/25000)⟩, ⟨28, true, (348751/1000000)⟩, ⟨168, true, (234181/1000000)⟩, ⟨157, true, (75927/500000)⟩, ⟨347, true, (185821/1000000)⟩, ⟨47, true, (76661/500000)⟩, ⟨367, true, (25639/125000)⟩, ⟨237, true, (241501/1000000)⟩, ⟨346, true, (61523/250000)⟩, ⟨256, true, (27539/200000)⟩, ⟨178, true, (37881/250000)⟩, ⟨345, true, (27023/125000)⟩, ⟨48, true, (194151/1000000)⟩, ⟨578, true, (118657/1000000)⟩, ⟨59, true, (133459/1000000)⟩, ⟨15, true, (133623/1000000)⟩, ⟨18, true, (250369/1000000)⟩, ⟨156, false, (7669/15625)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 33, 34, 35, 36, 39, 40, 41, 42, 43, 44, 45, 48, 50, 51, 53, 58, 59, 65, 68, 69, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [52, 35, 71, 0, 44, 31, 48], ⟨78, true, (10791/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [53, 36, 72, 1, 14, 25, 35], ⟨678, true, (52703/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [53, 44, 47, 37, 12, 87, 85], ⟨67, true, (3667/31250)⟩⟩, ⟨.polynomial 57, [0, 18], ⟨35, true, (735871/1000000)⟩⟩, ⟨.polynomial 87, [92, 1, 11], ⟨27, true, (158433/500000)⟩⟩, ⟨.polynomial 0, [91, 16, 45], ⟨34, true, (443837/1000000)⟩⟩, ⟨.polynomial 58, [92, 3, 44], ⟨37, true, (12983/31250)⟩⟩, ⟨.polynomial 59, [12, 6, 52], ⟨58, true, (18073/31250)⟩⟩]
def state79 : List Endpoint := [⟨58, true, (18073/31250)⟩, ⟨37, true, (12983/31250)⟩, ⟨34, true, (443837/1000000)⟩, ⟨27, true, (158433/500000)⟩, ⟨35, true, (735871/1000000)⟩, ⟨67, true, (3667/31250)⟩, ⟨678, true, (52703/250000)⟩, ⟨78, true, (10791/40000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 64, [88, 15, 25], ⟨127, true, (388503/1000000)⟩⟩, ⟨.polynomial 65, [89, 88, 28], ⟨129, true, (376073/1000000)⟩⟩, ⟨.polynomial 67, [10, 81, 45], ⟨145, true, (175231/500000)⟩⟩, ⟨.polynomial 94, [11, 29, 26], ⟨456, true, (355651/1000000)⟩⟩, ⟨.polynomial 68, [83, 82, 20], ⟨149, true, (35633/100000)⟩⟩, ⟨.polynomial 69, [28, 58, 11], ⟨568, true, (220573/500000)⟩⟩, ⟨.polynomial 95, [8, 97, 100, 58, 76], ⟨46, true, (20957/200000)⟩⟩, ⟨.polynomial 3, [102, 7, 47, 62, 78], ⟨18, true, (255449/1000000)⟩⟩]
def state80 : List Endpoint := [⟨18, true, (255449/1000000)⟩, ⟨46, true, (20957/200000)⟩, ⟨568, true, (220573/500000)⟩, ⟨149, true, (35633/100000)⟩, ⟨456, true, (355651/1000000)⟩, ⟨145, true, (175231/500000)⟩, ⟨129, true, (376073/1000000)⟩, ⟨127, true, (388503/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 4, [12, 100, 103, 62, 77], ⟨15, true, (134489/1000000)⟩⟩, ⟨.polynomial 5, [13, 100, 103, 9, 79], ⟨56, true, (215849/1000000)⟩⟩, ⟨.polynomial 8, [14, 95, 50, 61, 82], ⟨358, true, (104213/500000)⟩⟩, ⟨.polynomial 11, [97, 91, 96, 8, 39], ⟨148, true, (154703/1000000)⟩⟩, ⟨.polynomial 14, [16, 89, 3, 95, 41], ⟨59, true, (67591/500000)⟩⟩, ⟨.polynomial 71, [17, 36, 3, 97, 30], ⟨57, true, (190441/1000000)⟩⟩, ⟨.polynomial 100, [65, 37, 98, 10, 31], ⟨457, true, (21313/200000)⟩⟩, ⟨.polynomial 72, [52, 10, 13, 101, 80], ⟨139, true, (83/250)⟩⟩]
def state81 : List Endpoint := [⟨139, true, (83/250)⟩, ⟨457, true, (21313/200000)⟩, ⟨57, true, (190441/1000000)⟩, ⟨59, true, (67591/500000)⟩, ⟨148, true, (154703/1000000)⟩, ⟨358, true, (104213/500000)⟩, ⟨56, true, (215849/1000000)⟩, ⟨15, true, (134489/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 73, [110, 10, 107, 40, 38], ⟨368, true, (9351/40000)⟩⟩, ⟨.polynomial 73, [39, 75, 108, 41, 11], ⟨36, false, (25767/125000)⟩⟩, ⟨.polynomial 74, [67, 100, 106, 42, 75], ⟨236, true, (26203/250000)⟩⟩, ⟨.polynomial 96, [103, 25, 50, 42, 29], ⟨578, true, (121659/1000000)⟩⟩, ⟨.polynomial 75, [60, 100, 20, 105, 81], ⟨48, true, (197361/1000000)⟩⟩, ⟨.polynomial 76, [70, 61, 15, 119, 56, 115, 92], ⟨268, true, (165841/1000000)⟩⟩, ⟨.polynomial 19, [108, 8, 101, 26, 66, 13, 90], ⟨137, true, (33941/125000)⟩⟩, ⟨.polynomial 77, [18, 117, 7, 16, 57, 116, 53], ⟨69, true, (78657/500000)⟩⟩]
def state82 : List Endpoint := [⟨69, true, (78657/500000)⟩, ⟨137, true, (33941/125000)⟩, ⟨268, true, (165841/1000000)⟩, ⟨48, true, (197361/1000000)⟩, ⟨578, true, (121659/1000000)⟩, ⟨236, true, (26203/250000)⟩, ⟨36, false, (25767/125000)⟩, ⟨368, true, (9351/40000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨69, true, (78657/500000)⟩, ⟨137, true, (33941/125000)⟩, ⟨268, true, (165841/1000000)⟩, ⟨48, true, (197361/1000000)⟩, ⟨578, true, (121659/1000000)⟩, ⟨236, true, (26203/250000)⟩, ⟨36, false, (25767/125000)⟩, ⟨368, true, (9351/40000)⟩, ⟨139, true, (83/250)⟩, ⟨457, true, (21313/200000)⟩, ⟨57, true, (190441/1000000)⟩, ⟨59, true, (67591/500000)⟩, ⟨148, true, (154703/1000000)⟩, ⟨358, true, (104213/500000)⟩, ⟨56, true, (215849/1000000)⟩, ⟨15, true, (134489/1000000)⟩, ⟨18, true, (255449/1000000)⟩, ⟨568, true, (220573/500000)⟩, ⟨149, true, (35633/100000)⟩, ⟨129, true, (376073/1000000)⟩, ⟨127, true, (388503/1000000)⟩, ⟨58, true, (18073/31250)⟩, ⟨37, true, (12983/31250)⟩, ⟨27, true, (158433/500000)⟩, ⟨35, true, (735871/1000000)⟩, ⟨67, true, (3667/31250)⟩, ⟨678, true, (52703/250000)⟩, ⟨78, true, (10791/40000)⟩, ⟨378, false, (177893/500000)⟩, ⟨78, false, (396447/1000000)⟩, ⟨17, true, (36801/250000)⟩, ⟨37, false, (140553/250000)⟩, ⟨478, true, (104077/1000000)⟩, ⟨567, true, (111677/1000000)⟩, ⟨356, true, (51933/125000)⟩, ⟨467, true, (69183/500000)⟩, ⟨135, false, (97977/125000)⟩, ⟨134, false, (130321/200000)⟩, ⟨135, true, (513811/1000000)⟩, ⟨349, true, (371821/1000000)⟩, ⟨258, true, (91477/200000)⟩, ⟨125, true, (474391/1000000)⟩, ⟨235, true, (427501/1000000)⟩, ⟨38, true, (10399/25000)⟩, ⟨28, true, (348751/1000000)⟩, ⟨347, true, (185821/1000000)⟩, ⟨47, true, (76661/500000)⟩, ⟨237, true, (241501/1000000)⟩, ⟨256, true, (27539/200000)⟩, ⟨156, false, (7669/15625)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 25, 27, 28, 29, 30, 31, 33, 35, 36, 38, 44, 47, 48, 50, 53, 54, 57, 58, 59, 60, 62, 64, 65, 68, 69, 71, 73, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 101, [45, 83, 32, 86, 77, 25, 28], ⟨46, true, (2129/20000)⟩⟩, ⟨.polynomial 78, [73, 23, 14, 47, 78, 11, 30], ⟨345, true, (11137/50000)⟩⟩, ⟨.polynomial 108, [43, 85, 82, 23, 50, 18, 68], ⟨156, true, (247921/1000000)⟩⟩, ⟨.polynomial 89, [21, 46, 11, 6, 42, 19, 40], ⟨89, true, (47379/100000)⟩⟩, ⟨.polynomial 111, [38, 31, 37, 47, 80, 87, 63], ⟨367, true, (51823/250000)⟩⟩, ⟨.polynomial 23, [76, 45, 37, 46, 17, 86, 63], ⟨178, true, (77027/500000)⟩⟩, ⟨.polynomial 25, [30, 85, 81, 94, 17, 11, 67], ⟨256, true, (27631/200000)⟩⟩, ⟨.polynomial 97, [76, 54, 15, 88, 82, 27, 43], ⟨279, true, (103167/500000)⟩⟩]
def state83 : List Endpoint := [⟨279, true, (103167/500000)⟩, ⟨256, true, (27631/200000)⟩, ⟨178, true, (77027/500000)⟩, ⟨367, true, (51823/250000)⟩, ⟨89, true, (47379/100000)⟩, ⟨156, true, (247921/1000000)⟩, ⟨345, true, (11137/50000)⟩, ⟨46, true, (2129/20000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 102, [31, 21, 35, 50, 52, 84, 71], ⟨278, true, (125881/500000)⟩⟩, ⟨.polynomial 92, [91, 85, 80, 51, 29, 7, 45], ⟨247, true, (222927/1000000)⟩⟩, ⟨.polynomial 32, [34, 81, 25, 55, 97, 19, 46], ⟨47, true, (78563/500000)⟩⟩, ⟨.polynomial 80, [35, 43, 24, 0, 54, 20, 70], ⟨347, true, (2977/15625)⟩⟩, ⟨.polynomial 33, [94, 80, 30, 93, 31, 21, 68], ⟨157, true, (3077/20000)⟩⟩, ⟨.polynomial 35, [51, 96, 28, 20, 100, 30, 76], ⟨168, true, (119109/500000)⟩⟩, ⟨.polynomial 39, [100, 39, 9], ⟨37, true, (104409/250000)⟩⟩, ⟨.polynomial 40, [101, 98, 22], ⟨38, true, (16791/40000)⟩⟩]
def state84 : List Endpoint := [⟨38, true, (16791/40000)⟩, ⟨37, true, (104409/250000)⟩, ⟨168, true, (119109/500000)⟩, ⟨157, true, (3077/20000)⟩, ⟨347, true, (2977/15625)⟩, ⟨47, true, (78563/500000)⟩, ⟨247, true, (222927/1000000)⟩, ⟨278, true, (125881/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 41, [26, 43, 20], ⟨58, true, (931/1600)⟩⟩, ⟨.polynomial 85, [22, 97, 91], ⟨123, true, (72703/250000)⟩⟩, ⟨.polynomial 43, [8, 10, 88], ⟨249, true, (522261/1000000)⟩⟩, ⟨.polynomial 109, [12, 99, 16], ⟨125, true, (119769/250000)⟩⟩, ⟨.polynomial 44, [101, 11, 24], ⟨258, true, (466421/1000000)⟩⟩, ⟨.polynomial 48, [9, 94, 91], ⟨349, true, (23533/62500)⟩⟩, ⟨.polynomial 110, [98, 23, 9], ⟨135, true, (259189/500000)⟩⟩, ⟨.polynomial 49, [32, 94, 10], ⟨145, true, (70683/200000)⟩⟩]
def state85 : List Endpoint := [⟨145, true, (70683/200000)⟩, ⟨135, true, (259189/500000)⟩, ⟨349, true, (23533/62500)⟩, ⟨258, true, (466421/1000000)⟩, ⟨125, true, (119769/250000)⟩, ⟨249, true, (522261/1000000)⟩, ⟨123, true, (72703/250000)⟩, ⟨58, true, (931/1600)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 103, [33, 59, 57], ⟨456, true, (5572/15625)⟩⟩, ⟨.polynomial 52, [58, 29, 51], ⟨568, true, (111037/250000)⟩⟩, ⟨.polynomial 93, [10, 57], ⟨378, true, (94539/500000)⟩⟩, ⟨.polynomial 56, [3], ⟨134, false, (129317/200000)⟩⟩, ⟨.polynomial 86, [26], ⟨135, false, (38863/50000)⟩⟩, ⟨.polynomial 86, [6], ⟨345, false, (240811/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [97, 23, 44, 118, 114, 49, 99], ⟨169, true, (47963/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [97, 33, 114, 119, 20, 21, 63], ⟨467, true, (70529/500000)⟩⟩]
def state86 : List Endpoint := [⟨467, true, (70529/500000)⟩, ⟨169, true, (47963/250000)⟩, ⟨345, false, (240811/500000)⟩, ⟨135, false, (38863/50000)⟩, ⟨134, false, (129317/200000)⟩, ⟨378, true, (94539/500000)⟩, ⟨568, true, (111037/250000)⟩, ⟨456, true, (5572/15625)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨467, true, (70529/500000)⟩, ⟨169, true, (47963/250000)⟩, ⟨345, false, (240811/500000)⟩, ⟨135, false, (38863/50000)⟩, ⟨134, false, (129317/200000)⟩, ⟨378, true, (94539/500000)⟩, ⟨568, true, (111037/250000)⟩, ⟨456, true, (5572/15625)⟩, ⟨135, true, (259189/500000)⟩, ⟨349, true, (23533/62500)⟩, ⟨258, true, (466421/1000000)⟩, ⟨125, true, (119769/250000)⟩, ⟨249, true, (522261/1000000)⟩, ⟨123, true, (72703/250000)⟩, ⟨58, true, (931/1600)⟩, ⟨38, true, (16791/40000)⟩, ⟨37, true, (104409/250000)⟩, ⟨168, true, (119109/500000)⟩, ⟨157, true, (3077/20000)⟩, ⟨347, true, (2977/15625)⟩, ⟨47, true, (78563/500000)⟩, ⟨247, true, (222927/1000000)⟩, ⟨256, true, (27631/200000)⟩, ⟨178, true, (77027/500000)⟩, ⟨367, true, (51823/250000)⟩, ⟨89, true, (47379/100000)⟩, ⟨345, true, (11137/50000)⟩, ⟨46, true, (2129/20000)⟩, ⟨69, true, (78657/500000)⟩, ⟨268, true, (165841/1000000)⟩, ⟨48, true, (197361/1000000)⟩, ⟨578, true, (121659/1000000)⟩, ⟨236, true, (26203/250000)⟩, ⟨36, false, (25767/125000)⟩, ⟨368, true, (9351/40000)⟩, ⟨457, true, (21313/200000)⟩, ⟨57, true, (190441/1000000)⟩, ⟨59, true, (67591/500000)⟩, ⟨358, true, (104213/500000)⟩, ⟨56, true, (215849/1000000)⟩, ⟨15, true, (134489/1000000)⟩, ⟨18, true, (255449/1000000)⟩, ⟨149, true, (35633/100000)⟩, ⟨129, true, (376073/1000000)⟩, ⟨127, true, (388503/1000000)⟩, ⟨35, true, (735871/1000000)⟩, ⟨17, true, (36801/250000)⟩, ⟨235, true, (427501/1000000)⟩, ⟨156, false, (7669/15625)⟩, ⟨368, false, (76047/200000)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨349, false, (82329361701/125000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 30, 31, 32, 34, 35, 36, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 50, 51, 52, 56, 62, 74, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [65, 29, 82, 87, 46, 44, 23], ⟨167, true, (190197/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [65, 79, 29, 88, 46, 48, 75], ⟨356, true, (52111/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [66, 80, 30, 89, 38, 82, 69], ⟨567, true, (4479/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [65, 1, 42, 88, 65], ⟨56, false, (6787/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, true⟩, [66, 2, 43, 89, 63, 6], ⟨456, false, (68237/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [67, 3, 44, 90, 35, 81, 76], ⟨468, true, (14423/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [68, 81, 42, 22, 36, 82, 77], ⟨478, true, (26107/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [68, 41, 89, 92, 52, 21], ⟨56, true, (21643/100000)⟩⟩]
def state87 : List Endpoint := [⟨56, true, (21643/100000)⟩, ⟨478, true, (26107/250000)⟩, ⟨468, true, (14423/100000)⟩, ⟨456, false, (68237/125000)⟩, ⟨56, false, (6787/20000)⟩, ⟨567, true, (4479/40000)⟩, ⟨356, true, (52111/125000)⟩, ⟨167, true, (190197/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [69, 42, 90, 93, 70, 46], ⟨356, false, (536043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [66, 44, 89, 30, 52, 51, 77], ⟨179, true, (17221/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [64, 11, 88, 89, 91, 22], ⟨246, true, (178831/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [64, 80, 83, 30, 43, 0, 89], ⟨267, true, (106787/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [3, 9, 36, 87, 74, 45], ⟨37, false, (280133/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [4, 10, 37, 88, 58, 5], ⟨57, true, (95633/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [5, 11, 38, 89, 29, 72, 96], ⟨78, false, (98573/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [6, 12, 39, 90, 6], ⟨367, false, (82767/250000)⟩⟩]
def state88 : List Endpoint := [⟨367, false, (82767/250000)⟩, ⟨78, false, (98573/250000)⟩, ⟨57, true, (95633/500000)⟩, ⟨37, false, (280133/500000)⟩, ⟨267, true, (106787/1000000)⟩, ⟨246, true, (178831/1000000)⟩, ⟨179, true, (17221/100000)⟩, ⟨356, false, (536043/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,8, true⟩, [7, 13, 40, 91, 68, 65], ⟨378, false, (355339/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [8, 14, 41, 92, 43, 24], ⟨457, true, (108397/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [69, 36, 88, 0, 48, 32, 59], ⟨78, true, (274999/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [70, 37, 89, 1, 13, 25, 36], ⟨678, true, (3352/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [70, 43, 51, 38, 12, 104, 102], ⟨67, true, (59083/500000)⟩⟩, ⟨.polynomial 57, [0, 18], ⟨35, true, (736991/1000000)⟩⟩, ⟨.polynomial 58, [107, 1, 46], ⟨37, true, (209229/500000)⟩⟩, ⟨.polynomial 59, [9, 4, 54], ⟨58, true, (146981/250000)⟩⟩]
def state89 : List Endpoint := [⟨58, true, (146981/250000)⟩, ⟨37, true, (209229/500000)⟩, ⟨35, true, (736991/1000000)⟩, ⟨67, true, (59083/500000)⟩, ⟨678, true, (3352/15625)⟩, ⟨78, true, (274999/1000000)⟩, ⟨457, true, (108397/1000000)⟩, ⟨378, false, (355339/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨58, true, (146981/250000)⟩, ⟨37, true, (209229/500000)⟩, ⟨35, true, (736991/1000000)⟩, ⟨67, true, (59083/500000)⟩, ⟨678, true, (3352/15625)⟩, ⟨78, true, (274999/1000000)⟩, ⟨457, true, (108397/1000000)⟩, ⟨378, false, (355339/1000000)⟩, ⟨367, false, (82767/250000)⟩, ⟨78, false, (98573/250000)⟩, ⟨37, false, (280133/500000)⟩, ⟨267, true, (106787/1000000)⟩, ⟨179, true, (17221/100000)⟩, ⟨356, false, (536043/1000000)⟩, ⟨478, true, (26107/250000)⟩, ⟨456, false, (68237/125000)⟩, ⟨56, false, (6787/20000)⟩, ⟨567, true, (4479/40000)⟩, ⟨356, true, (52111/125000)⟩, ⟨167, true, (190197/1000000)⟩, ⟨467, true, (70529/500000)⟩, ⟨169, true, (47963/250000)⟩, ⟨345, false, (240811/500000)⟩, ⟨135, false, (38863/50000)⟩, ⟨134, false, (129317/200000)⟩, ⟨378, true, (94539/500000)⟩, ⟨135, true, (259189/500000)⟩, ⟨349, true, (23533/62500)⟩, ⟨258, true, (466421/1000000)⟩, ⟨125, true, (119769/250000)⟩, ⟨123, true, (72703/250000)⟩, ⟨38, true, (16791/40000)⟩, ⟨157, true, (3077/20000)⟩, ⟨347, true, (2977/15625)⟩, ⟨47, true, (78563/500000)⟩, ⟨256, true, (27631/200000)⟩, ⟨89, true, (47379/100000)⟩, ⟨345, true, (11137/50000)⟩, ⟨46, true, (2129/20000)⟩, ⟨578, true, (121659/1000000)⟩, ⟨59, true, (67591/500000)⟩, ⟨15, true, (134489/1000000)⟩, ⟨235, true, (427501/1000000)⟩, ⟨156, false, (7669/15625)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 39, 42, 43, 44, 46, 49, 50, 51, 55, 61, 64, 71, 72, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 64, [71, 11, 19], ⟨127, true, (12187/31250)⟩⟩, ⟨.polynomial 65, [72, 71, 22], ⟨129, true, (94463/250000)⟩⟩, ⟨.polynomial 67, [8, 64, 34], ⟨145, true, (355247/1000000)⟩⟩, ⟨.polynomial 94, [9, 23, 20], ⟨456, true, (36143/100000)⟩⟩, ⟨.polynomial 68, [66, 65, 16], ⟨149, true, (35821/100000)⟩⟩, ⟨.polynomial 69, [22, 44, 9], ⟨568, true, (224081/500000)⟩⟩, ⟨.polynomial 3, [84, 6, 37, 47, 60], ⟨18, true, (259627/1000000)⟩⟩, ⟨.polynomial 4, [9, 82, 85, 47, 59], ⟨15, true, (135233/1000000)⟩⟩]
def state90 : List Endpoint := [⟨15, true, (135233/1000000)⟩, ⟨18, true, (259627/1000000)⟩, ⟨568, true, (224081/500000)⟩, ⟨149, true, (35821/100000)⟩, ⟨456, true, (36143/100000)⟩, ⟨145, true, (355247/1000000)⟩, ⟨129, true, (94463/250000)⟩, ⟨127, true, (12187/31250)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 5, [10, 82, 85, 8, 61], ⟨56, true, (217607/1000000)⟩⟩, ⟨.polynomial 8, [11, 77, 40, 46, 64], ⟨358, true, (21327/100000)⟩⟩, ⟨.polynomial 11, [79, 73, 78, 7, 32], ⟨148, true, (78547/500000)⟩⟩, ⟨.polynomial 14, [13, 71, 3, 77, 34], ⟨59, true, (34181/250000)⟩⟩, ⟨.polynomial 71, [14, 29, 3, 79, 25], ⟨57, true, (23963/125000)⟩⟩, ⟨.polynomial 100, [50, 30, 80, 9, 26], ⟨457, true, (54617/500000)⟩⟩, ⟨.polynomial 72, [44, 9, 12, 83, 62], ⟨139, true, (333813/1000000)⟩⟩, ⟨.polynomial 73, [92, 9, 89, 33, 31], ⟨368, true, (237069/1000000)⟩⟩]
def state91 : List Endpoint := [⟨368, true, (237069/1000000)⟩, ⟨139, true, (333813/1000000)⟩, ⟨457, true, (54617/500000)⟩, ⟨57, true, (23963/125000)⟩, ⟨59, true, (34181/250000)⟩, ⟨148, true, (78547/500000)⟩, ⟨358, true, (21327/100000)⟩, ⟨56, true, (217607/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 74, [51, 81, 87, 34, 59], ⟨236, true, (105169/1000000)⟩⟩, ⟨.polynomial 96, [84, 21, 42, 34, 25], ⟨578, true, (124213/1000000)⟩⟩, ⟨.polynomial 75, [49, 81, 18, 86, 64], ⟨48, true, (200021/1000000)⟩⟩, ⟨.polynomial 76, [54, 50, 13, 100, 47, 96, 73], ⟨268, true, (33689/200000)⟩⟩, ⟨.polynomial 19, [89, 7, 82, 22, 53, 12, 71], ⟨137, true, (136859/500000)⟩⟩, ⟨.polynomial 77, [16, 98, 6, 59, 48, 97, 45], ⟨69, true, (40159/250000)⟩⟩, ⟨.polynomial 101, [55, 96, 36, 99, 90, 25, 29], ⟨46, true, (108123/1000000)⟩⟩, ⟨.polynomial 78, [86, 24, 13, 57, 91, 10, 32], ⟨345, true, (28613/125000)⟩⟩]
def state92 : List Endpoint := [⟨345, true, (28613/125000)⟩, ⟨46, true, (108123/1000000)⟩, ⟨69, true, (40159/250000)⟩, ⟨137, true, (136859/500000)⟩, ⟨268, true, (33689/200000)⟩, ⟨48, true, (200021/1000000)⟩, ⟨578, true, (124213/1000000)⟩, ⟨236, true, (105169/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 108, [53, 98, 95, 24, 59, 17, 81], ⟨156, true, (31461/125000)⟩⟩, ⟨.polynomial 112, [96, 61, 95, 18, 23, 99, 82], ⟨169, true, (38507/200000)⟩⟩, ⟨.polynomial 89, [21, 57, 11, 7, 53, 19, 50], ⟨89, true, (487011/1000000)⟩⟩, ⟨.polynomial 111, [45, 32, 44, 58, 94, 101, 77], ⟨367, true, (13197/62500)⟩⟩, ⟨.polynomial 25, [30, 98, 94, 107, 16, 11, 80], ⟨256, true, (27711/200000)⟩⟩, ⟨.polynomial 92, [102, 96, 91, 71, 28, 5, 52], ⟨247, true, (57081/250000)⟩⟩, ⟨.polynomial 32, [32, 92, 22, 63, 108, 16, 53], ⟨47, true, (160541/1000000)⟩⟩, ⟨.polynomial 80, [33, 45, 21, 0, 62, 17, 81], ⟨347, true, (194733/1000000)⟩⟩]
def state93 : List Endpoint := [⟨347, true, (194733/1000000)⟩, ⟨47, true, (160541/1000000)⟩, ⟨247, true, (57081/250000)⟩, ⟨256, true, (27711/200000)⟩, ⟨367, true, (13197/62500)⟩, ⟨89, true, (487011/1000000)⟩, ⟨169, true, (38507/200000)⟩, ⟨156, true, (31461/125000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨347, true, (194733/1000000)⟩, ⟨47, true, (160541/1000000)⟩, ⟨247, true, (57081/250000)⟩, ⟨256, true, (27711/200000)⟩, ⟨367, true, (13197/62500)⟩, ⟨89, true, (487011/1000000)⟩, ⟨169, true, (38507/200000)⟩, ⟨156, true, (31461/125000)⟩, ⟨345, true, (28613/125000)⟩, ⟨46, true, (108123/1000000)⟩, ⟨69, true, (40159/250000)⟩, ⟨137, true, (136859/500000)⟩, ⟨268, true, (33689/200000)⟩, ⟨48, true, (200021/1000000)⟩, ⟨578, true, (124213/1000000)⟩, ⟨236, true, (105169/1000000)⟩, ⟨368, true, (237069/1000000)⟩, ⟨457, true, (54617/500000)⟩, ⟨57, true, (23963/125000)⟩, ⟨59, true, (34181/250000)⟩, ⟨148, true, (78547/500000)⟩, ⟨358, true, (21327/100000)⟩, ⟨56, true, (217607/1000000)⟩, ⟨15, true, (135233/1000000)⟩, ⟨18, true, (259627/1000000)⟩, ⟨568, true, (224081/500000)⟩, ⟨149, true, (35821/100000)⟩, ⟨129, true, (94463/250000)⟩, ⟨35, true, (736991/1000000)⟩, ⟨678, true, (3352/15625)⟩, ⟨78, true, (274999/1000000)⟩, ⟨37, false, (280133/500000)⟩, ⟨478, true, (26107/250000)⟩, ⟨456, false, (68237/125000)⟩, ⟨567, true, (4479/40000)⟩, ⟨467, true, (70529/500000)⟩, ⟨135, true, (259189/500000)⟩, ⟨235, true, (427501/1000000)⟩, ⟨156, false, (7669/15625)⟩, ⟨158, false, (377775112643/500000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 34, 36, 37, 42, 46, 47, 49, 52, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 113, [56, 25, 32, 7, 20, 34, 33], ⟨178, true, (1959/12500)⟩⟩, ⟨.polynomial 33, [68, 54, 27, 67, 28, 18, 43], ⟨157, true, (155587/1000000)⟩⟩, ⟨.polynomial 35, [38, 70, 25, 18, 74, 27, 50], ⟨168, true, (241753/1000000)⟩⟩, ⟨.polynomial 40, [74, 71, 19], ⟨38, true, (423069/1000000)⟩⟩, ⟨.polynomial 41, [22, 34, 18], ⟨58, true, (147729/250000)⟩⟩, ⟨.polynomial 85, [20, 70, 64], ⟨123, true, (291169/1000000)⟩⟩, ⟨.polynomial 47, [71, 70, 12], ⟨129, true, (75707/200000)⟩⟩, ⟨.polynomial 48, [7, 65, 62], ⟨349, true, (380733/1000000)⟩⟩]
def state94 : List Endpoint := [⟨349, true, (380733/1000000)⟩, ⟨129, true, (75707/200000)⟩, ⟨123, true, (291169/1000000)⟩, ⟨58, true, (147729/250000)⟩, ⟨38, true, (423069/1000000)⟩, ⟨168, true, (241753/1000000)⟩, ⟨157, true, (155587/1000000)⟩, ⟨178, true, (1959/12500)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 110, [69, 19, 6], ⟨135, true, (104461/200000)⟩⟩, ⟨.polynomial 49, [26, 65, 7], ⟨145, true, (357821/1000000)⟩⟩, ⟨.polynomial 103, [27, 45, 44], ⟨456, true, (362267/1000000)⟩⟩, ⟨.polynomial 52, [45, 25, 40], ⟨568, true, (112679/250000)⟩⟩, ⟨.polynomial 93, [8, 43], ⟨378, true, (95683/500000)⟩⟩, ⟨.polynomial 56, [3], ⟨134, false, (642179/1000000)⟩⟩, ⟨.polynomial 86, [22], ⟨135, false, (96387/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [67, 18, 37, 88, 84, 8, 69], ⟨169, true, (48381/250000)⟩⟩]
def state95 : List Endpoint := [⟨169, true, (48381/250000)⟩, ⟨135, false, (96387/125000)⟩, ⟨134, false, (642179/1000000)⟩, ⟨378, true, (95683/500000)⟩, ⟨568, true, (112679/250000)⟩, ⟨456, true, (362267/1000000)⟩, ⟨145, true, (357821/1000000)⟩, ⟨135, true, (104461/200000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 28, 84, 89, 17, 18, 48], ⟨467, true, (71751/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [67, 81, 27, 90, 45, 54, 77], ⟨356, true, (20907/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [68, 82, 28, 91, 36, 84, 71], ⟨567, true, (112221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [67, 1, 41, 90, 67], ⟨56, false, (169049/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 2, 42, 91, 33, 82, 77], ⟨468, true, (72847/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [68, 37, 89, 92, 49, 16], ⟨56, true, (218099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [69, 38, 90, 93, 70, 43], ⟨356, false, (33453/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [67, 40, 89, 25, 16, 49, 77], ⟨179, true, (43487/250000)⟩⟩]
def state96 : List Endpoint := [⟨179, true, (43487/250000)⟩, ⟨356, false, (33453/62500)⟩, ⟨56, true, (218099/1000000)⟩, ⟨468, true, (72847/500000)⟩, ⟨56, false, (169049/500000)⟩, ⟨567, true, (112221/1000000)⟩, ⟨356, true, (20907/50000)⟩, ⟨467, true, (71751/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [1, 5, 28, 85, 52, 2], ⟨57, true, (192413/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [2, 6, 29, 86, 21, 70, 93], ⟨78, false, (15697/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [3, 7, 30, 87, 3], ⟨367, false, (330027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [4, 8, 31, 88, 35, 16], ⟨457, true, (13867/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [68, 26, 84, 0, 41, 23, 52], ⟨78, true, (279337/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [69, 27, 85, 1, 8, 17, 26], ⟨678, true, (217733/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [69, 29, 44, 28, 8, 100, 98], ⟨67, true, (29737/250000)⟩⟩, ⟨.polynomial 57, [0, 12], ⟨35, true, (738019/1000000)⟩⟩]
def state97 : List Endpoint := [⟨35, true, (738019/1000000)⟩, ⟨67, true, (29737/250000)⟩, ⟨678, true, (217733/1000000)⟩, ⟨78, true, (279337/1000000)⟩, ⟨457, true, (13867/125000)⟩, ⟨367, false, (330027/1000000)⟩, ⟨78, false, (15697/40000)⟩, ⟨57, true, (192413/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨35, true, (738019/1000000)⟩, ⟨67, true, (29737/250000)⟩, ⟨678, true, (217733/1000000)⟩, ⟨78, true, (279337/1000000)⟩, ⟨457, true, (13867/125000)⟩, ⟨367, false, (330027/1000000)⟩, ⟨78, false, (15697/40000)⟩, ⟨57, true, (192413/1000000)⟩, ⟨179, true, (43487/250000)⟩, ⟨356, false, (33453/62500)⟩, ⟨56, false, (169049/500000)⟩, ⟨567, true, (112221/1000000)⟩, ⟨356, true, (20907/50000)⟩, ⟨467, true, (71751/500000)⟩, ⟨169, true, (48381/250000)⟩, ⟨135, false, (96387/125000)⟩, ⟨134, false, (642179/1000000)⟩, ⟨378, true, (95683/500000)⟩, ⟨135, true, (104461/200000)⟩, ⟨349, true, (380733/1000000)⟩, ⟨123, true, (291169/1000000)⟩, ⟨38, true, (423069/1000000)⟩, ⟨347, true, (194733/1000000)⟩, ⟨47, true, (160541/1000000)⟩, ⟨256, true, (27711/200000)⟩, ⟨367, true, (13197/62500)⟩, ⟨89, true, (487011/1000000)⟩, ⟨345, true, (28613/125000)⟩, ⟨46, true, (108123/1000000)⟩, ⟨578, true, (124213/1000000)⟩, ⟨59, true, (34181/250000)⟩, ⟨15, true, (135233/1000000)⟩, ⟨156, false, (7669/15625)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨124, false, (415414871401/500000000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 26, 28, 32, 33, 35, 36, 37, 40, 41, 46, 51, 55, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 58, [62, 1, 25], ⟨37, true, (4231/10000)⟩⟩, ⟨.polynomial 59, [8, 4, 30], ⟨58, true, (595963/1000000)⟩⟩, ⟨.polynomial 65, [58, 57, 16], ⟨129, true, (94881/250000)⟩⟩, ⟨.polynomial 94, [7, 16, 14], ⟨456, true, (366659/1000000)⟩⟩, ⟨.polynomial 68, [51, 50, 12], ⟨149, true, (89987/250000)⟩⟩, ⟨.polynomial 69, [16, 34, 7], ⟨568, true, (454167/1000000)⟩⟩, ⟨.polynomial 3, [69, 4, 27, 37, 46], ⟨18, true, (263161/1000000)⟩⟩, ⟨.polynomial 4, [7, 67, 70, 37, 45], ⟨15, true, (67951/500000)⟩⟩]
def state98 : List Endpoint := [⟨15, true, (67951/500000)⟩, ⟨18, true, (263161/1000000)⟩, ⟨568, true, (454167/1000000)⟩, ⟨149, true, (89987/250000)⟩, ⟨456, true, (366659/1000000)⟩, ⟨129, true, (94881/250000)⟩, ⟨58, true, (595963/1000000)⟩, ⟨37, true, (4231/10000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 5, [8, 67, 70, 6, 47], ⟨56, true, (219097/1000000)⟩⟩, ⟨.polynomial 8, [9, 62, 30, 36, 50], ⟨358, true, (108897/500000)⟩⟩, ⟨.polynomial 14, [10, 55, 2, 61, 25], ⟨59, true, (138183/1000000)⟩⟩, ⟨.polynomial 71, [11, 22, 2, 63, 20], ⟨57, true, (96401/500000)⟩⟩, ⟨.polynomial 100, [39, 23, 64, 8, 21], ⟨457, true, (111699/1000000)⟩⟩, ⟨.polynomial 72, [33, 8, 10, 67, 49], ⟨139, true, (167749/500000)⟩⟩, ⟨.polynomial 73, [76, 8, 73, 26, 24], ⟨368, true, (239943/1000000)⟩⟩, ⟨.polynomial 74, [39, 65, 71, 27, 47], ⟨236, true, (52741/500000)⟩⟩]
def state99 : List Endpoint := [⟨236, true, (52741/500000)⟩, ⟨368, true, (239943/1000000)⟩, ⟨139, true, (167749/500000)⟩, ⟨457, true, (111699/1000000)⟩, ⟨57, true, (96401/500000)⟩, ⟨59, true, (138183/1000000)⟩, ⟨358, true, (108897/500000)⟩, ⟨56, true, (219097/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 96, [68, 18, 33, 27, 21], ⟨578, true, (126427/1000000)⟩⟩, ⟨.polynomial 75, [38, 65, 15, 70, 51], ⟨48, true, (202271/1000000)⟩⟩, ⟨.polynomial 77, [13, 80, 4, 46, 37, 79, 34], ⟨69, true, (20469/125000)⟩⟩, ⟨.polynomial 78, [67, 18, 9, 42, 72, 7, 25], ⟨345, true, (11753/50000)⟩⟩, ⟨.polynomial 112, [76, 46, 75, 13, 17, 79, 63], ⟨169, true, (12233/62500)⟩⟩, ⟨.polynomial 111, [33, 24, 32, 42, 73, 80, 58], ⟨367, true, (107207/500000)⟩⟩, ⟨.polynomial 25, [22, 77, 73, 86, 11, 6, 60], ⟨256, true, (138927/1000000)⟩⟩, ⟨.polynomial 32, [23, 70, 15, 45, 86, 10, 38], ⟨47, true, (81873/500000)⟩⟩]
def state100 : List Endpoint := [⟨47, true, (81873/500000)⟩, ⟨256, true, (138927/1000000)⟩, ⟨367, true, (107207/500000)⟩, ⟨169, true, (12233/62500)⟩, ⟨345, true, (11753/50000)⟩, ⟨69, true, (20469/125000)⟩, ⟨48, true, (202271/1000000)⟩, ⟨578, true, (126427/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨47, true, (81873/500000)⟩, ⟨256, true, (138927/1000000)⟩, ⟨367, true, (107207/500000)⟩, ⟨169, true, (12233/62500)⟩, ⟨345, true, (11753/50000)⟩, ⟨69, true, (20469/125000)⟩, ⟨48, true, (202271/1000000)⟩, ⟨578, true, (126427/1000000)⟩, ⟨368, true, (239943/1000000)⟩, ⟨457, true, (111699/1000000)⟩, ⟨57, true, (96401/500000)⟩, ⟨358, true, (108897/500000)⟩, ⟨56, true, (219097/1000000)⟩, ⟨15, true, (67951/500000)⟩, ⟨568, true, (454167/1000000)⟩, ⟨149, true, (89987/250000)⟩, ⟨129, true, (94881/250000)⟩, ⟨35, true, (738019/1000000)⟩, ⟨67, true, (29737/250000)⟩, ⟨678, true, (217733/1000000)⟩, ⟨78, true, (279337/1000000)⟩, ⟨567, true, (112221/1000000)⟩, ⟨467, true, (71751/500000)⟩, ⟨135, true, (104461/200000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 15, 16, 18, 19, 21, 24, 25, 26, 27, 35, 37, 42, 57, 59, 63, 64, 66, 68, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 33, [40, 29, 15, 39, 16, 9, 25], ⟨157, true, (31441/200000)⟩⟩, ⟨.polynomial 35, [24, 42, 14, 9, 45, 15, 28], ⟨168, true, (122401/500000)⟩⟩, ⟨.polynomial 114, [47, 14, 3], ⟨25, true, (28189/62500)⟩⟩, ⟨.polynomial 39, [46, 21, 5], ⟨37, true, (213181/500000)⟩⟩, ⟨.polynomial 40, [47, 45, 12], ⟨38, true, (425943/1000000)⟩⟩, ⟨.polynomial 115, [5, 15, 14], ⟨45, true, (468247/1000000)⟩⟩, ⟨.polynomial 41, [16, 26, 13], ⟨58, true, (299283/500000)⟩⟩, ⟨.polynomial 47, [45, 44, 10], ⟨129, true, (11929/31250)⟩⟩]
def state101 : List Endpoint := [⟨129, true, (11929/31250)⟩, ⟨58, true, (299283/500000)⟩, ⟨45, true, (468247/1000000)⟩, ⟨38, true, (425943/1000000)⟩, ⟨37, true, (213181/500000)⟩, ⟨25, true, (28189/62500)⟩, ⟨168, true, (122401/500000)⟩, ⟨157, true, (31441/200000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 116, [43, 10, 29], ⟨356, true, (83927/200000)⟩⟩, ⟨.polynomial 49, [18, 39, 8], ⟨145, true, (22619/62500)⟩⟩, ⟨.polynomial 103, [19, 32, 31], ⟨456, true, (183711/500000)⟩⟩, ⟨.polynomial 52, [32, 18, 30], ⟨568, true, (456381/1000000)⟩⟩, ⟨.polynomial 56, [2], ⟨134, false, (39881/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [41, 50, 18, 58, 23, 52, 42], ⟨567, true, (22487/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [41, 5, 26, 57, 20, 50, 45], ⟨468, true, (73497/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [42, 50, 25, 11, 21, 51, 46], ⟨478, true, (52483/500000)⟩⟩]
def state102 : List Endpoint := [⟨478, true, (52483/500000)⟩, ⟨468, true, (73497/500000)⟩, ⟨567, true, (22487/200000)⟩, ⟨134, false, (39881/62500)⟩, ⟨568, true, (456381/1000000)⟩, ⟨456, true, (183711/500000)⟩, ⟨145, true, (22619/62500)⟩, ⟨356, true, (83927/200000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [42, 24, 57, 59, 33, 9], ⟨56, true, (54881/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [43, 25, 58, 60, 44, 28], ⟨356, false, (106901/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [0, 4, 20, 53, 35, 1], ⟨57, true, (1209/6250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [1, 5, 21, 54, 23, 8], ⟨457, true, (56687/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [44, 19, 50, 0, 5, 8, 18], ⟨678, true, (11029/50000)⟩⟩]
def state103 : List Endpoint := [⟨678, true, (11029/50000)⟩, ⟨457, true, (56687/500000)⟩, ⟨57, true, (1209/6250)⟩, ⟨356, false, (106901/200000)⟩, ⟨56, true, (54881/250000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-28189/62500),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-425943/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-738019/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-202271/1000000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-299283/500000),[])]
def factor7 : Polynomial := [((531753/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor8 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-11929/31250),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((39881/62500),[])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-279/1000),[])]
def factor12 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor13 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((39881/62500),[])]
def factor14 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-89987/250000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-73497/500000),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-52483/500000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-1209/6250),[])]
def factor21 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-11029/50000),[])]
def factor22 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-22487/200000),[])]
def factor23 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-126427/1000000),[])]
def factor31 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5]),(-1,[3])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]
def factor34 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[6]), (-1,[1])]
def factor39 : Polynomial := [(-1,[7]), (1,[0])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation40
def factor40 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨25, true, (28189/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((28189/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (425943/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((425943/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (738019/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((738019/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (202271/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((202271/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (299283/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((299283/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (468247/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((468247/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (11929/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((11929/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (39881/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((39881/62500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (22619/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((22619/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (89987/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((89987/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (73497/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((73497/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (52483/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((52483/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (1209/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((1209/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (11029/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((11029/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (22487/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((22487/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (126427/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((126427/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation40.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation40.rel.index facts true).getD [] = (CoordinateRelation40.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.rel.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((23993/100000),(434719/1000000)), ((41347/200000),(176363/500000)), ((126749/200000),(704821/1000000)), ((123247/200000),(10584/15625)), ((126749/200000),(704821/1000000)), ((60743/100000),(341669/500000)), ((103903/500000),(176363/500000)), ((23993/100000),(365291/1000000)), ((35887/62500),(701687/1000000)), ((340983/500000),(777067/1000000)), ((907417/1000000),1), ((181157/500000),(84691/200000)), ((191617/500000),(231243/500000)), ((236093/250000),1)]

def box0 : Box := [((232101/1000000),(507183/1000000)), ((19259/125000),(187033/500000)), ((620589/1000000),(424619/500000)), ((112917/200000),(401749/500000)), ((65489/125000),(424619/500000)), ((57013/100000),(13058/15625)), ((45437/250000),(187033/500000)), ((232101/1000000),(444163/1000000)), ((452829/1000000),(220/251)), ((34059/62500),(220/251)), ((34733/40000),1), ((181157/500000),(55531/100000)), ((141581/500000),(31657/55000)), ((163349/200000),1)]
def cutGroup0 : List Cut := [⟨0,4,true,(65489/125000)⟩, ⟨1,1,true,(19259/125000)⟩, ⟨2,11,true,(181157/500000)⟩, ⟨3,2,true,(620589/1000000)⟩, ⟨4,0,false,(507183/1000000)⟩, ⟨5,3,true,(112917/200000)⟩, ⟨6,10,true,(34733/40000)⟩, ⟨6,11,false,(55531/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmppmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((232101/1000000),(495623/1000000)), ((19259/125000),(187033/500000)), ((620589/1000000),(197301/250000)), ((60743/100000),(679649/1000000)), ((126749/200000),(424619/500000)), ((57013/100000),(188227/250000)), ((45437/250000),(187033/500000)), ((232101/1000000),(444163/1000000)), ((452829/1000000),(220/251)), ((34059/62500),(220/251)), ((907417/1000000),1), ((181157/500000),(55531/100000)), ((191617/500000),(31657/55000)), ((163349/200000),1)]
def cutGroup1 : List Cut := [⟨7,0,false,(495623/1000000)⟩, ⟨8,12,true,(191617/500000)⟩, ⟨9,2,false,(197301/250000)⟩, ⟨9,3,true,(60743/100000)⟩, ⟨9,10,true,(907417/1000000)⟩, ⟨10,3,false,(679649/1000000)⟩, ⟨10,5,false,(188227/250000)⟩, ⟨11,4,true,(126749/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((232101/1000000),(434719/1000000)), ((19259/125000),(187033/500000)), ((620589/1000000),(197301/250000)), ((60743/100000),(10584/15625)), ((126749/200000),(400199/500000)), ((57013/100000),(341669/500000)), ((45437/250000),(187033/500000)), ((232101/1000000),(444163/1000000)), ((452829/1000000),(220/251)), ((34059/62500),(220/251)), ((907417/1000000),1), ((181157/500000),(497733/1000000)), ((191617/500000),(285119/500000)), ((236093/250000),1)]
def cutGroup2 : List Cut := [⟨11,12,false,(285119/500000)⟩, ⟨12,4,false,(400199/500000)⟩, ⟨12,11,false,(506707/1000000)⟩, ⟨13,3,false,(10584/15625)⟩, ⟨14,5,false,(341669/500000)⟩, ⟨14,13,true,(236093/250000)⟩, ⟨15,11,false,(497733/1000000)⟩, ⟨16,0,false,(434719/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((232101/1000000),(434719/1000000)), ((19259/125000),(187033/500000)), ((620589/1000000),(197301/250000)), ((60743/100000),(10584/15625)), ((126749/200000),(400199/500000)), ((57013/100000),(341669/500000)), ((2061/10000),(187033/500000)), ((232101/1000000),(77409/200000)), ((504989/1000000),(725353/1000000)), ((340983/500000),(777067/1000000)), ((907417/1000000),1), ((181157/500000),(497733/1000000)), ((191617/500000),(285119/500000)), ((236093/250000),1)]
def cutGroup3 : List Cut := [⟨16,6,true,(2061/10000)⟩, ⟨17,7,false,(77409/200000)⟩, ⟨18,8,false,(725353/1000000)⟩, ⟨19,9,false,(777067/1000000)⟩, ⟨20,8,true,(29111/62500)⟩, ⟨21,9,true,(110507/200000)⟩, ⟨22,8,true,(504989/1000000)⟩, ⟨23,9,true,(340983/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((14593/62500),(434719/1000000)), ((19259/125000),(187033/500000)), ((620589/1000000),(197301/250000)), ((60743/100000),(10584/15625)), ((126749/200000),(400199/500000)), ((57013/100000),(341669/500000)), ((103903/500000),(176363/500000)), ((23993/100000),(365291/1000000)), ((523761/1000000),(701687/1000000)), ((340983/500000),(777067/1000000)), ((907417/1000000),1), ((181157/500000),(497733/1000000)), ((191617/500000),(285119/500000)), ((236093/250000),1)]
def cutGroup4 : List Cut := [⟨24,7,true,(23993/100000)⟩, ⟨25,0,true,(14593/62500)⟩, ⟨25,7,false,(365291/1000000)⟩, ⟨26,6,true,(103903/500000)⟩, ⟨27,6,false,(176363/500000)⟩, ⟨28,8,false,(704903/1000000)⟩, ⟨29,8,true,(523761/1000000)⟩, ⟨30,8,false,(701687/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((14593/62500),(434719/1000000)), ((19259/125000),(187033/500000)), ((126749/200000),(704821/1000000)), ((123247/200000),(10584/15625)), ((126749/200000),(704821/1000000)), ((60743/100000),(341669/500000)), ((103903/500000),(176363/500000)), ((23993/100000),(365291/1000000)), ((35887/62500),(701687/1000000)), ((340983/500000),(777067/1000000)), ((907417/1000000),1), ((181157/500000),(84691/200000)), ((191617/500000),(285119/500000)), ((236093/250000),1)]
def cutGroup5 : List Cut := [⟨31,8,true,(35887/62500)⟩, ⟨32,5,true,(60743/100000)⟩, ⟨33,2,true,(126749/200000)⟩, ⟨33,4,false,(197301/250000)⟩, ⟨34,2,false,(704821/1000000)⟩, ⟨34,3,true,(123247/200000)⟩, ⟨34,11,false,(84691/200000)⟩, ⟨35,4,false,(704821/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨36,12,false,(231243/500000)⟩, ⟨37,1,true,(41347/200000)⟩, ⟨38,1,false,(176363/500000)⟩, ⟨39,0,true,(23993/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor40.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor40 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS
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
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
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
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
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
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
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
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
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
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  exact coordinate_false p hbox hs hstate103


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmmppm
