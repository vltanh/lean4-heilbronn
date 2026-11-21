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

/-! The scalar contradiction of the AB/EF route Rmppmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmmppp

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb21 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: tb13
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht13 (by rfl)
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
  exact ht22

def seeds : List Endpoint := [⟨589, false, (244027714101/500000000000)⟩, ⟨459, false, (34550786811/100000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨138, false, (470939904959/687500000000)⟩, ⟨359, false, (141519/250000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨135, false, (424619/500000)⟩, ⟨345, false, (243745311553/500000000000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨259, false, (141519/250000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (697681/1000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨56, false, (210497923361/500000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨13, false, (256304699209/500000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨139, true, (110267192099/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93820853121/500000000000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨345, true, (75381/500000)⟩, ⟨289, true, (5332608766999/24200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8700651963/25000000000)⟩, ⟨249, true, (1921209993739/5500000000000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨245, true, (279/1000)⟩, ⟨237, true, (1748010057/15625000000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (3429549192871/11000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (244027714101/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((244027714101/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (34550786811/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((34550786811/100000000000))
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
    cap_seed hs (3,1,8) false (470939904959/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((470939904959/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (141519/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((141519/250000))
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
    cap_seed hs (2,5,9) true (141519/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((141519/250000))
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
    cap_seed hs (0,5,6) false (210497923361/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((210497923361/500000000000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (110267192099/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-110267192099/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1991520581/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1991520581/3906250000))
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
    floor_seed hs (2,8,9) true (5332608766999/24200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-5332608766999/24200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (1748010057/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmm.Stage1.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-1748010057/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,6,8,9⟩
def clause : Clause := [[(-1,[26, 289]), (-1,[28, 269]), (1,[29, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,7,9⟩
def clause : Clause := [[(-1,[245, 479]), (1,[247, 459]), (-1,[249, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,8,9⟩
def clause : Clause := [[(-1,[35, 589]), (1,[58, 359]), (-1,[59, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,4,6,9⟩
def clause : Clause := [[(1,[45, 569]), (-1,[56, 459]), (-1,[59, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,2,7,8,9⟩
def clause : Clause := [[(-1,[257, 589]), (1,[258, 579]), (-1,[259, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,4,1,7,9⟩
def clause : Clause := [[(1,[145, 579]), (-1,[457, 159]), (-1,[459, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(1,[47, 579]), (-1,[57, 479]), (-1,[79, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨7,4,5,8,9⟩
def clause : Clause := [[(1,[457, 789]), (-1,[478, 579]), (-1,[479, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [[(1,[125, 39]), (-1,[159, 23]), (-1,[129, 35]), (-1,[259, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [[(-1,[126, 59]), (1,[169, 25]), (-1,[269, 15]), (-1,[129, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 1 4 5 7 9
def clause : Clause := [[(-1,[457, 19]), (-1,[579, 14]), (-1,[479, 15]), (1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 6 2 5 1 9
def clause : Clause := [[(1,[125, 69]), (-1,[159, 26]), (-1,[129, 56]), (-1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 6 3 5 8 9
def clause : Clause := [[(-1,[358, 69]), (-1,[589, 36]), (1,[389, 56]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 6 4 5 7 9
def clause : Clause := [[(-1,[457, 69]), (-1,[579, 46]), (-1,[479, 56]), (1,[459, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 1 0 4 5 9
def clause : Clause := [[(-1,[45, 129]), (-1,[459, 12]), (-1,[59, 124]), (1,[49, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 9 0 5 1 6
def clause : Clause := [[(-1,[15, 269]), (1,[156, 29]), (-1,[16, 259]), (-1,[56, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(1,[47, 359]), (-1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 1 4 5 7 9
def clause : Clause := [[(-1,[457, 139]), (-1,[579, 134]), (-1,[479, 135]), (1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 4 6 0 2 5 9
def clause : Clause := [[(1,[25, 469]), (-1,[259, 46]), (-1,[59, 246]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (-1,[578, 49]), (1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (-1,[578, 249]), (1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 4 9 3 5 6 7
def clause : Clause := [[(-1,[356, 479]), (-1,[567, 349]), (1,[367, 459]), (-1,[357, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 5 7 2 3 1 9
def clause : Clause := [[(-1,[123, 579]), (-1,[139, 257]), (-1,[129, 357]), (1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 5 8 2 4 1 9
def clause : Clause := [[(-1,[124, 589]), (-1,[149, 258]), (-1,[129, 458]), (1,[249, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 5 9 0 3 6 8
def clause : Clause := [[(-1,[36, 589]), (-1,[368, 59]), (-1,[68, 359]), (1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 1 8 4 5 7 9
def clause : Clause := [[(-1,[457, 189]), (-1,[579, 148]), (-1,[479, 158]), (1,[459, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 1 9 2 3 5 7
def clause : Clause := [[(1,[235, 179]), (-1,[357, 129]), (-1,[257, 139]), (-1,[237, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [[(-1,[23, 569]), (-1,[235, 69]), (-1,[35, 269]), (1,[25, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 8 9 0 3 5 1
def clause : Clause := [[(-1,[35, 189]), (1,[135, 89]), (-1,[15, 389]), (-1,[13, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C80

namespace C81
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C81

namespace C82
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C82

namespace C83
def terms : SignedPoly := earSupportTerms (5,9,1,0,3) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C83

namespace C84
def terms : SignedPoly := earSupportTerms (3,5,9,6,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C84

namespace C85
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨4,5,1,6,9⟩
def clause : Clause := [[(1,[145, 469]), (-1,[456, 149]), (-1,[459, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨4,5,1,7,9⟩
def clause : Clause := [[(-1,[145, 479]), (-1,[457, 149]), (1,[459, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨4,5,6,7,9⟩
def clause : Clause := [[(-1,[456, 479]), (-1,[457, 469]), (1,[459, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨4,1,7,8,9⟩
def clause : Clause := [[(1,[147, 489]), (-1,[148, 479]), (-1,[149, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨5,3,6,7,8⟩
def clause : Clause := [[(1,[356, 578]), (-1,[357, 568]), (-1,[358, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(-1,[37, 479]), (1,[47, 379]), (-1,[79, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(-1,[47, 179]), (-1,[17, 479]), (1,[79, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(1,[237, 157]), (-1,[257, 137]), (-1,[127, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(1,[247, 157]), (-1,[257, 147]), (-1,[127, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (-1,[137, 479]), (1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [[(-1,[457, 179]), (1,[147, 579]), (-1,[479, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(1,[147, 679]), (-1,[467, 179]), (-1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,4,1,8,9⟩
def clause : Clause := [[(1,[147, 789]), (-1,[478, 179]), (-1,[479, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,5,1,8,9⟩
def clause : Clause := [[(-1,[157, 789]), (-1,[578, 179]), (1,[579, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨8,3,4,5,6⟩
def clause : Clause := [[(-1,[348, 568]), (1,[358, 468]), (-1,[368, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 3 5 7 8 9
def clause : Clause := [[(-1,[578, 39]), (-1,[789, 35]), (1,[589, 37]), (-1,[579, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 0 6 3 4 7 8
def clause : Clause := [[(-1,[347, 68]), (-1,[478, 36]), (1,[378, 46]), (-1,[348, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 0 6 3 1 7 8
def clause : Clause := [[(-1,[137, 68]), (-1,[178, 36]), (-1,[378, 16]), (1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 0 6 3 7 8 9
def clause : Clause := [[(-1,[378, 69]), (-1,[789, 36]), (1,[389, 67]), (-1,[379, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 0 8 2 5 1 9
def clause : Clause := [[(1,[125, 89]), (-1,[159, 28]), (-1,[129, 58]), (-1,[259, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (1,[137, 246]), (-1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 2 6 3 1 7 8
def clause : Clause := [[(1,[137, 268]), (-1,[178, 236]), (-1,[378, 126]), (-1,[138, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 2 6 4 5 7 9
def clause : Clause := [[(-1,[457, 269]), (-1,[579, 246]), (-1,[479, 256]), (1,[459, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 2 6 5 1 8 9
def clause : Clause := [[(-1,[158, 269]), (1,[189, 256]), (-1,[589, 126]), (-1,[159, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [[(-1,[14, 359]), (-1,[149, 35]), (-1,[19, 345]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 3 5 0 1 8 9
def clause : Clause := [[(-1,[18, 359]), (-1,[189, 35]), (1,[89, 135]), (-1,[19, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(1,[247, 359]), (-1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 3 5 4 1 6 9
def clause : Clause := [[(-1,[146, 359]), (-1,[169, 345]), (1,[469, 135]), (-1,[149, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 3 5 4 6 7 9
def clause : Clause := [[(1,[467, 359]), (-1,[679, 345]), (-1,[479, 356]), (-1,[469, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 3 6 0 4 7 8
def clause : Clause := [[(-1,[47, 368]), (-1,[478, 36]), (1,[78, 346]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 3 6 0 1 7 8
def clause : Clause := [[(-1,[17, 368]), (-1,[178, 36]), (-1,[78, 136]), (1,[18, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 3 6 4 5 7 9
def clause : Clause := [[(-1,[457, 369]), (-1,[579, 346]), (-1,[479, 356]), (1,[459, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 3 7 0 1 6 8
def clause : Clause := [[(-1,[16, 378]), (1,[168, 37]), (-1,[68, 137]), (-1,[18, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 3 8 4 5 7 9
def clause : Clause := [[(-1,[457, 389]), (-1,[579, 348]), (-1,[479, 358]), (1,[459, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 3 9 0 4 7 8
def clause : Clause := [[(-1,[47, 389]), (-1,[478, 39]), (1,[78, 349]), (-1,[48, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 4 7 0 5 1 9
def clause : Clause := [[(-1,[15, 479]), (-1,[159, 47]), (-1,[19, 457]), (1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [[(-1,[125, 479]), (-1,[159, 247]), (-1,[129, 457]), (1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 4 7 3 5 8 9
def clause : Clause := [[(-1,[358, 479]), (1,[589, 347]), (-1,[389, 457]), (-1,[359, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 4 7 5 1 6 9
def clause : Clause := [[(-1,[156, 479]), (-1,[169, 457]), (1,[569, 147]), (-1,[159, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 4 9 0 3 5 7
def clause : Clause := [[(-1,[35, 479]), (-1,[357, 49]), (-1,[57, 349]), (1,[37, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 4 9 0 3 7 8
def clause : Clause := [[(-1,[37, 489]), (-1,[378, 49]), (1,[78, 349]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 4 9 2 3 5 7
def clause : Clause := [[(-1,[235, 479]), (-1,[357, 249]), (-1,[257, 349]), (1,[237, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 4 9 3 5 1 7
def clause : Clause := [[(-1,[135, 479]), (-1,[157, 349]), (1,[137, 459]), (-1,[357, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 4 9 3 5 6 8
def clause : Clause := [[(-1,[356, 489]), (1,[568, 349]), (-1,[368, 459]), (-1,[358, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 4 9 5 1 6 8
def clause : Clause := [[(-1,[156, 489]), (-1,[168, 459]), (-1,[568, 149]), (1,[158, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 5 1 4 6 7 9
def clause : Clause := [[(-1,[467, 159]), (1,[679, 145]), (-1,[479, 156]), (-1,[469, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 5 6 3 4 7 9
def clause : Clause := [[(-1,[347, 569]), (-1,[479, 356]), (1,[379, 456]), (-1,[349, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 5 6 3 4 8 9
def clause : Clause := [[(-1,[348, 569]), (-1,[489, 356]), (-1,[389, 456]), (1,[349, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 5 7 0 2 6 9
def clause : Clause := [[(-1,[26, 579]), (-1,[269, 57]), (-1,[69, 257]), (1,[29, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 5 7 3 4 8 9
def clause : Clause := [[(-1,[348, 579]), (-1,[489, 357]), (-1,[389, 457]), (1,[349, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 5 7 3 1 6 9
def clause : Clause := [[(-1,[136, 579]), (-1,[169, 357]), (1,[369, 157]), (-1,[139, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 5 8 4 1 7 9
def clause : Clause := [[(1,[147, 589]), (-1,[179, 458]), (-1,[479, 158]), (-1,[149, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 5 8 4 6 7 9
def clause : Clause := [[(1,[467, 589]), (-1,[679, 458]), (-1,[479, 568]), (-1,[469, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.six 1 8 3 4 5 9
def clause : Clause := [[(-1,[345, 189]), (-1,[459, 138]), (-1,[359, 148]), (1,[349, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.six 6 7 3 4 8 9
def clause : Clause := [[(-1,[348, 679]), (-1,[489, 367]), (-1,[389, 467]), (1,[349, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.six 6 8 0 3 5 9
def clause : Clause := [[(1,[35, 689]), (-1,[359, 68]), (-1,[59, 368]), (-1,[39, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.six 6 8 0 3 1 7
def clause : Clause := [[(-1,[13, 678]), (-1,[137, 68]), (-1,[17, 368]), (1,[37, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.six 6 8 3 4 5 9
def clause : Clause := [[(-1,[345, 689]), (-1,[459, 368]), (-1,[359, 468]), (1,[349, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.six 6 8 3 5 1 9
def clause : Clause := [[(1,[135, 689]), (-1,[159, 368]), (-1,[139, 568]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.six 6 9 3 4 1 7
def clause : Clause := [[(-1,[134, 679]), (-1,[147, 369]), (1,[137, 469]), (-1,[347, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.six 7 9 4 5 1 8
def clause : Clause := [[(1,[145, 789]), (-1,[158, 479]), (-1,[148, 579]), (-1,[458, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.six 8 9 2 3 6 7
def clause : Clause := [[(-1,[236, 789]), (1,[367, 289]), (-1,[267, 389]), (-1,[237, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.affine (0,2,3,7)
def clause : Clause := [[(1,[23]), (1,[37]), (-1,[27]), (-1,[237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(1,[236]), (-1,[267]), (-1,[237]), (1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (1,[279]), (-1,[259]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(1,[267]), (-1,[279]), (-1,[269]), (1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.supportPent (2,8,4,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C192

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C80.terms (by
      have h := p.upper_area.2
      norm_num [C80.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C81.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C81.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C82.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C82.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 9 1 0 3 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 3 5 9 6 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,5,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,6) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,6,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,6,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel false (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel false (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel false (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel true (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel true (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel true (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel true (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel true (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel true (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel true (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel true (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,8,4,7,9) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 67, 61], ⟨368, false, (76047/200000)⟩⟩, ⟨.polynomial 1, [58, 53, 42], ⟨235, true, (18617/62500)⟩⟩, ⟨.polynomial 2, [3, 33, 29], ⟨457, false, (39877/250000)⟩⟩, ⟨.polynomial 2, [4, 39, 34], ⟨579, false, (39877/250000)⟩⟩, ⟨.polynomial 3, [73, 66, 72, 68, 21], ⟨15, true, (57583/500000)⟩⟩, ⟨.polynomial 4, [74, 66, 72, 70, 23], ⟨56, true, (165191/1000000)⟩⟩, ⟨.polynomial 5, [78, 54, 77, 55, 28], ⟨268, true, (24311/250000)⟩⟩, ⟨.polynomial 6, [62, 56, 61, 58, 15], ⟨246, true, (149181/1000000)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (149181/1000000)⟩, ⟨268, true, (24311/250000)⟩, ⟨56, true, (165191/1000000)⟩, ⟨15, true, (57583/500000)⟩, ⟨579, false, (39877/250000)⟩, ⟨457, false, (39877/250000)⟩, ⟨235, true, (18617/62500)⟩, ⟨368, false, (76047/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [77, 52, 74, 55, 29], ⟨358, true, (35077/250000)⟩⟩, ⟨.polynomial 8, [65, 40, 63, 45, 10], ⟨247, true, (169121/1000000)⟩⟩, ⟨.polynomial 9, [56, 45, 54, 48, 17], ⟨148, true, (140657/1000000)⟩⟩, ⟨.polynomial 10, [58, 44, 57, 45, 13], ⟨349, true, (26193/100000)⟩⟩, ⟨.polynomial 11, [56, 46, 0, 47, 19], ⟨489, true, (51597/500000)⟩⟩, ⟨.polynomial 12, [87, 54, 82, 65, 26], ⟨57, true, (129699/1000000)⟩⟩, ⟨.polynomial 13, [83, 48, 78, 61, 18], ⟨45, true, (366817/1000000)⟩⟩, ⟨.polynomial 13, [84, 49, 79, 62, 31], ⟨359, true, (39001/125000)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (39001/125000)⟩, ⟨45, true, (366817/1000000)⟩, ⟨57, true, (129699/1000000)⟩, ⟨489, true, (51597/500000)⟩, ⟨349, true, (26193/100000)⟩, ⟨148, true, (140657/1000000)⟩, ⟨247, true, (169121/1000000)⟩, ⟨358, true, (35077/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [85, 46, 11, 0, 22], ⟨59, true, (118311/1000000)⟩⟩, ⟨.polynomial 15, [86, 43, 0, 8, 21], ⟨58, true, (185687/500000)⟩⟩, ⟨.polynomial 16, [3, 48, 13, 52, 20], ⟨59, true, (30573/250000)⟩⟩, ⟨.polynomial 17, [13, 53, 0, 56, 35], ⟨569, true, (120519/1000000)⟩⟩, ⟨.polynomial 18, [76, 50, 73, 54, 22], ⟨259, true, (227149/1000000)⟩⟩, ⟨.polynomial 19, [73, 47, 0, 49, 17], ⟨258, true, (147553/500000)⟩⟩, ⟨.polynomial 20, [24, 18, 58, 52, 56], ⟨157, false, (34837/125000)⟩⟩, ⟨.polynomial 21, [91, 61, 18, 69, 29], ⟨14, true, (15381/100000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (15381/100000)⟩, ⟨157, false, (34837/125000)⟩, ⟨258, true, (147553/500000)⟩, ⟨259, true, (227149/1000000)⟩, ⟨569, true, (120519/1000000)⟩, ⟨59, true, (30573/250000)⟩, ⟨58, true, (185687/500000)⟩, ⟨59, true, (118311/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [10, 55, 84, 60, 20], ⟨47, true, (129843/1000000)⟩⟩, ⟨.polynomial 23, [57, 52, 56, 53, 22], ⟨789, true, (21689/200000)⟩⟩, ⟨.polynomial 24, [92, 61, 8, 70, 31], ⟨48, true, (25819/200000)⟩⟩, ⟨.polynomial 25, [81, 57, 77, 61, 36], ⟨149, true, (194897/1000000)⟩⟩, ⟨.polynomial 26, [78, 54, 76, 58, 37], ⟨189, true, (173711/1000000)⟩⟩, ⟨.polynomial 27, [59, 104, 79, 98, 8, 97, 39], ⟨39, true, (172237/500000)⟩⟩, ⟨.polynomial 28, [10, 105, 79, 99, 9, 97, 47], ⟨256, true, (61647/500000)⟩⟩, ⟨.polynomial 29, [82, 12, 80, 26, 81, 25, 55], ⟨169, true, (110291/1000000)⟩⟩]
def state3 : List Endpoint := [⟨169, true, (110291/1000000)⟩, ⟨256, true, (61647/500000)⟩, ⟨39, true, (172237/500000)⟩, ⟨189, true, (173711/1000000)⟩, ⟨149, true, (194897/1000000)⟩, ⟨48, true, (25819/200000)⟩, ⟨789, true, (21689/200000)⟩, ⟨47, true, (129843/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [68, 94, 59, 8, 63, 27, 33], ⟨17, true, (12179/125000)⟩⟩, ⟨.polynomial 31, [63, 105, 83, 27, 12, 96, 43], ⟨69, true, (24593/250000)⟩⟩, ⟨.polynomial 32, [80, 95, 23, 101, 78, 97, 37], ⟨46, true, (11743/125000)⟩⟩, ⟨.polynomial 33, [26, 1, 61, 102, 19, 96, 50], ⟨389, true, (163341/1000000)⟩⟩, ⟨.polynomial 34, [72, 2, 63, 1, 67, 30, 37], ⟨67, true, (96229/1000000)⟩⟩, ⟨.polynomial 35, [67, 12, 9, 23, 71, 4, 39], ⟨79, true, (59569/500000)⟩⟩, ⟨.polynomial 36, [105, 16, 99, 36, 104, 7, 62], ⟨368, true, (144871/1000000)⟩⟩, ⟨.polynomial 37, [24, 89, 73, 112, 20, 94, 49], ⟨49, true, (49791/200000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (49791/200000)⟩, ⟨368, true, (144871/1000000)⟩, ⟨79, true, (59569/500000)⟩, ⟨67, true, (96229/1000000)⟩, ⟨389, true, (163341/1000000)⟩, ⟨46, true, (11743/125000)⟩, ⟨69, true, (24593/250000)⟩, ⟨17, true, (12179/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [109, 89, 24, 112, 21, 98, 57], ⟨256, true, (33387/250000)⟩⟩, ⟨.polynomial 39, [36, 90, 104, 20, 35, 91, 63], ⟨156, true, (16317/100000)⟩⟩, ⟨.polynomial 40, [73, 111, 4, 89, 2, 83, 46], ⟨47, true, (93323/500000)⟩⟩, ⟨.polynomial 41, [68, 90, 74, 86, 15, 84, 47], ⟨147, true, (140547/1000000)⟩⟩, ⟨.polynomial 42, [80, 83, 71, 90, 75, 87, 45], ⟨137, true, (19997/62500)⟩⟩, ⟨.polynomial 43, [43, 1, 86, 100, 97, 91, 47], ⟨237, true, (15337/62500)⟩⟩, ⟨.polynomial 44, [25, 11, 27, 38, 116, 83, 70], ⟨469, true, (94987/500000)⟩⟩, ⟨.polynomial 45, [116, 79, 38, 4, 113, 83, 61], ⟨347, true, (36167/250000)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (36167/250000)⟩, ⟨469, true, (94987/500000)⟩, ⟨237, true, (15337/62500)⟩, ⟨137, true, (19997/62500)⟩, ⟨147, true, (140547/1000000)⟩, ⟨47, true, (93323/500000)⟩, ⟨156, true, (16317/100000)⟩, ⟨256, true, (33387/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨347, true, (36167/250000)⟩, ⟨469, true, (94987/500000)⟩, ⟨237, true, (15337/62500)⟩, ⟨137, true, (19997/62500)⟩, ⟨156, true, (16317/100000)⟩, ⟨256, true, (33387/250000)⟩, ⟨368, true, (144871/1000000)⟩, ⟨67, true, (96229/1000000)⟩, ⟨389, true, (163341/1000000)⟩, ⟨46, true, (11743/125000)⟩, ⟨69, true, (24593/250000)⟩, ⟨169, true, (110291/1000000)⟩, ⟨39, true, (172237/500000)⟩, ⟨189, true, (173711/1000000)⟩, ⟨149, true, (194897/1000000)⟩, ⟨48, true, (25819/200000)⟩, ⟨789, true, (21689/200000)⟩, ⟨14, true, (15381/100000)⟩, ⟨157, false, (34837/125000)⟩, ⟨258, true, (147553/500000)⟩, ⟨59, true, (30573/250000)⟩, ⟨58, true, (185687/500000)⟩, ⟨359, true, (39001/125000)⟩, ⟨57, true, (129699/1000000)⟩, ⟨489, true, (51597/500000)⟩, ⟨349, true, (26193/100000)⟩, ⟨148, true, (140657/1000000)⟩, ⟨247, true, (169121/1000000)⟩, ⟨358, true, (35077/250000)⟩, ⟨246, true, (149181/1000000)⟩, ⟨268, true, (24311/250000)⟩, ⟨56, true, (165191/1000000)⟩, ⟨15, true, (57583/500000)⟩, ⟨579, false, (39877/250000)⟩, ⟨235, true, (18617/62500)⟩, ⟨368, false, (76047/200000)⟩, ⟨589, false, (244027714101/500000000000)⟩, ⟨459, false, (34550786811/100000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨359, false, (141519/250000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨135, false, (424619/500000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨249, false, (3162963151/4000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (697681/1000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨13, false, (256304699209/500000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (110267192099/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (1991520581/3906250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93820853121/500000000000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨345, true, (75381/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (1921209993739/5500000000000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 6, 7, 9, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 24, 25, 26, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 52, 53, 54, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 82, 83, 84, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102, 103, 107, 109, 110, 111, 115, 116, 117, 120, 123] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [87, 62, 20, 0, 12, 65, 39], ⟨47, true, (201863/1000000)⟩⟩, ⟨.polynomial 47, [71, 63, 62, 1, 67, 66, 40], ⟨147, true, (143757/1000000)⟩⟩, ⟨.polynomial 48, [89, 16, 34, 27, 88, 65, 43], ⟨49, true, (5729/20000)⟩⟩, ⟨.polynomial 49, [26, 27, 62, 0, 24, 65, 40], ⟨78, true, (215803/1000000)⟩⟩, ⟨.polynomial 50, [82, 28, 63, 83, 23, 66, 41], ⟨278, true, (201233/1000000)⟩⟩, ⟨.polynomial 51, [74, 67, 65, 30, 73, 6, 42], ⟨367, true, (3074/15625)⟩⟩, ⟨.polynomial 52, [87, 64, 72, 84, 82, 74, 24], ⟨239, true, (129897/500000)⟩⟩, ⟨.polynomial 53, [87, 65, 21, 85, 83, 72, 51], ⟨157, true, (29249/250000)⟩⟩]
def state6 : List Endpoint := [⟨157, true, (29249/250000)⟩, ⟨239, true, (129897/500000)⟩, ⟨367, true, (3074/15625)⟩, ⟨278, true, (201233/1000000)⟩, ⟨78, true, (215803/1000000)⟩, ⟨49, true, (5729/20000)⟩, ⟨147, true, (143757/1000000)⟩, ⟨47, true, (201863/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [88, 65, 22, 27, 84, 72, 52], ⟨158, true, (289331/1000000)⟩⟩, ⟨.polynomial 55, [94, 66, 15, 29, 91, 31, 59], ⟨569, true, (128357/1000000)⟩⟩, ⟨.polynomial 56, [75, 23, 68, 36, 72, 1, 47], ⟨178, true, (162497/1000000)⟩⟩, ⟨.polynomial 57, [79, 87, 89, 77, 13, 72, 57], ⟨179, true, (99297/1000000)⟩⟩, ⟨.polynomial 58, [101, 2, 46, 22, 99, 87, 68], ⟨369, true, (85569/500000)⟩⟩, ⟨.polynomial 59, [87, 1, 83, 75, 86, 71, 51], ⟨379, true, (96923/500000)⟩⟩, ⟨.polynomial 60, [101, 27, 46, 22, 100, 71, 55], ⟨89, true, (255767/1000000)⟩⟩, ⟨.polynomial 61, [103, 97, 45], ⟨28, true, (70811/250000)⟩⟩]
def state7 : List Endpoint := [⟨28, true, (70811/250000)⟩, ⟨89, true, (255767/1000000)⟩, ⟨379, true, (96923/500000)⟩, ⟨369, true, (85569/500000)⟩, ⟨179, true, (99297/1000000)⟩, ⟨178, true, (162497/1000000)⟩, ⟨569, true, (128357/1000000)⟩, ⟨158, true, (289331/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [104, 26, 91], ⟨29, true, (71093/250000)⟩⟩, ⟨.polynomial 63, [102, 26, 89], ⟨34, true, (74917/200000)⟩⟩, ⟨.polynomial 64, [103, 25, 12], ⟨37, true, (77193/200000)⟩⟩, ⟨.polynomial 65, [104, 101, 25], ⟨38, true, (330871/1000000)⟩⟩, ⟨.polynomial 66, [105, 30, 7], ⟨39, true, (36251/100000)⟩⟩, ⟨.polynomial 67, [20, 44, 86], ⟨45, true, (212281/500000)⟩⟩, ⟨.polynomial 68, [45, 18, 81], ⟨58, true, (219251/500000)⟩⟩, ⟨.polynomial 69, [25, 101, 91], ⟨235, true, (13481/31250)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (13481/31250)⟩, ⟨58, true, (219251/500000)⟩, ⟨45, true, (212281/500000)⟩, ⟨39, true, (36251/100000)⟩, ⟨38, true, (330871/1000000)⟩, ⟨37, true, (77193/200000)⟩, ⟨34, true, (74917/200000)⟩, ⟨29, true, (71093/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 70, [51, 102, 89], ⟨245, true, (355121/1000000)⟩⟩, ⟨.polynomial 71, [30, 102, 29], ⟨125, true, (194859/500000)⟩⟩, ⟨.polynomial 72, [104, 21, 85], ⟨258, true, (387233/1000000)⟩⟩, ⟨.polynomial 73, [104, 102, 38], ⟨129, true, (296291/1000000)⟩⟩, ⟨.polynomial 74, [96, 31, 20], ⟨135, true, (132487/250000)⟩⟩, ⟨.polynomial 75, [97, 15, 87], ⟨359, true, (189923/500000)⟩⟩, ⟨.polynomial 76, [95, 28, 22], ⟨145, true, (353753/1000000)⟩⟩, ⟨.polynomial 77, [23, 90, 20], ⟨158, true, (372493/1000000)⟩⟩]
def state9 : List Endpoint := [⟨158, true, (372493/1000000)⟩, ⟨145, true, (353753/1000000)⟩, ⟨359, true, (189923/500000)⟩, ⟨135, true, (132487/250000)⟩, ⟨129, true, (296291/1000000)⟩, ⟨258, true, (387233/1000000)⟩, ⟨125, true, (194859/500000)⟩, ⟨245, true, (355121/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨158, true, (372493/1000000)⟩, ⟨145, true, (353753/1000000)⟩, ⟨359, true, (189923/500000)⟩, ⟨135, true, (132487/250000)⟩, ⟨129, true, (296291/1000000)⟩, ⟨258, true, (387233/1000000)⟩, ⟨125, true, (194859/500000)⟩, ⟨245, true, (355121/1000000)⟩, ⟨235, true, (13481/31250)⟩, ⟨58, true, (219251/500000)⟩, ⟨45, true, (212281/500000)⟩, ⟨39, true, (36251/100000)⟩, ⟨38, true, (330871/1000000)⟩, ⟨37, true, (77193/200000)⟩, ⟨34, true, (74917/200000)⟩, ⟨29, true, (71093/250000)⟩, ⟨28, true, (70811/250000)⟩, ⟨89, true, (255767/1000000)⟩, ⟨379, true, (96923/500000)⟩, ⟨369, true, (85569/500000)⟩, ⟨239, true, (129897/500000)⟩, ⟨147, true, (143757/1000000)⟩, ⟨47, true, (201863/1000000)⟩, ⟨347, true, (36167/250000)⟩, ⟨237, true, (15337/62500)⟩, ⟨137, true, (19997/62500)⟩, ⟨256, true, (33387/250000)⟩, ⟨389, true, (163341/1000000)⟩, ⟨46, true, (11743/125000)⟩, ⟨69, true, (24593/250000)⟩, ⟨189, true, (173711/1000000)⟩, ⟨149, true, (194897/1000000)⟩, ⟨48, true, (25819/200000)⟩, ⟨789, true, (21689/200000)⟩, ⟨14, true, (15381/100000)⟩, ⟨59, true, (30573/250000)⟩, ⟨57, true, (129699/1000000)⟩, ⟨349, true, (26193/100000)⟩, ⟨148, true, (140657/1000000)⟩, ⟨358, true, (35077/250000)⟩, ⟨246, true, (149181/1000000)⟩, ⟨56, true, (165191/1000000)⟩, ⟨15, true, (57583/500000)⟩, ⟨579, false, (39877/250000)⟩, ⟨368, false, (76047/200000)⟩, ⟨589, false, (244027714101/500000000000)⟩, ⟨459, false, (34550786811/100000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨359, false, (141519/250000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨135, false, (424619/500000)⟩, ⟨129, false, (46618961421/85937500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (697681/1000000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨45, false, (665516673811/1000000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨13, false, (256304699209/500000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨25, false, (7726310447/12500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (110267192099/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨345, true, (75381/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (1921209993739/5500000000000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 30, 31, 32, 34, 35, 37, 40, 41, 42, 45, 46, 47, 48, 49, 52, 55, 57, 58, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 96, 97, 98, 99, 100, 103, 105, 106, 107, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 78, [66, 65, 33], ⟨589, true, (58889/200000)⟩⟩, ⟨.polynomial 79, [9, 54], ⟨234, true, (140423/1000000)⟩⟩, ⟨.polynomial 80, [5], ⟨345, false, (117513/250000)⟩⟩, ⟨.polynomial 81, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 82, [], ⟨238, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,8, false⟩, [69, 31, 46, 93, 21, 10], ⟨268, true, (5973/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [70, 32, 47, 94, 89, 10, 73], ⟨169, true, (14733/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,3, true⟩, [70, 1, 89, 95, 3, 2], ⟨236, false, (205859/1000000)⟩⟩]
def state10 : List Endpoint := [⟨236, false, (205859/1000000)⟩, ⟨169, true, (14733/100000)⟩, ⟨268, true, (5973/50000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (117513/250000)⟩, ⟨234, true, (140423/1000000)⟩, ⟨589, true, (58889/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 2, 90, 96, 42, 89, 46], ⟨146, true, (209459/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [71, 86, 38, 97, 96, 17, 11], ⟨356, true, (225821/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [72, 87, 39, 98, 23, 34, 28], ⟨367, true, (241877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [73, 88, 40, 99, 47, 90, 76], ⟨567, true, (50073/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [74, 89, 41, 100, 21, 17, 11], ⟨568, true, (341611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [73, 3, 54, 98, 73], ⟨36, false, (46481/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [74, 4, 55, 99, 75, 24], ⟨46, false, (11301/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [75, 5, 56, 100, 75], ⟨56, false, (76149/250000)⟩⟩]
def state11 : List Endpoint := [⟨56, false, (76149/250000)⟩, ⟨46, false, (11301/50000)⟩, ⟨36, false, (46481/200000)⟩, ⟨568, true, (341611/1000000)⟩, ⟨567, true, (50073/500000)⟩, ⟨367, true, (241877/1000000)⟩, ⟨356, true, (225821/500000)⟩, ⟨146, true, (209459/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [76, 6, 57, 101, 28, 55], ⟨368, true, (191329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 7, 58, 102, 49, 91, 86], ⟨468, true, (28049/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [77, 90, 102, 103, 40, 41, 39], ⟨467, true, (4827/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 91, 103, 104, 36, 46, 49], ⟨689, true, (18199/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [78, 3, 102, 105, 107, 29], ⟨56, true, (37201/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [79, 4, 103, 106, 32, 38], ⟨69, true, (101547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [80, 5, 104, 107, 86, 30, 27], ⟨256, false, (280613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [81, 6, 105, 108, 83, 62], ⟨356, false, (547231/1000000)⟩⟩]
def state12 : List Endpoint := [⟨356, false, (547231/1000000)⟩, ⟨256, false, (280613/1000000)⟩, ⟨69, true, (101547/1000000)⟩, ⟨56, true, (37201/200000)⟩, ⟨689, true, (18199/100000)⟩, ⟨467, true, (4827/31250)⟩, ⟨468, true, (28049/250000)⟩, ⟨368, true, (191329/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [82, 7, 106, 109, 66, 27, 24], ⟨156, true, (45111/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [83, 8, 107, 110, 60, 27, 24], ⟨569, true, (48217/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [82, 96, 62, 48, 38, 100, 65], ⟨378, true, (140589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [81, 100, 106, 51, 42, 38, 62], ⟨79, true, (175917/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [82, 101, 107, 52, 34, 31], ⟨157, true, (12259/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [83, 102, 108, 53, 33, 100, 96], ⟨179, true, (68549/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [81, 23, 107, 108, 28, 105, 67], ⟨346, true, (215749/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [82, 24, 108, 109, 83, 98], ⟨156, false, (7669/15625)⟩⟩]
def state13 : List Endpoint := [⟨156, false, (7669/15625)⟩, ⟨346, true, (215749/1000000)⟩, ⟨179, true, (68549/500000)⟩, ⟨157, true, (12259/100000)⟩, ⟨79, true, (175917/1000000)⟩, ⟨378, true, (140589/1000000)⟩, ⟨569, true, (48217/250000)⟩, ⟨156, true, (45111/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [82, 3, 57, 105, 106, 101, 70], ⟨478, true, (49109/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [9, 21, 22, 106, 93, 19], ⟨37, false, (117799/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [10, 22, 23, 107, 48, 90, 62], ⟨47, false, (173053/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 23, 24, 108, 122, 14], ⟨57, true, (19827/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [12, 24, 25, 109, 122, 78, 120], ⟨17, true, (34209/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [13, 25, 26, 110, 122, 21], ⟨67, false, (180069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [14, 26, 27, 111, 50, 93, 120], ⟨78, false, (445497/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [15, 27, 28, 112, 89, 111], ⟨137, false, (266847/500000)⟩⟩]
def state14 : List Endpoint := [⟨137, false, (266847/500000)⟩, ⟨78, false, (445497/1000000)⟩, ⟨67, false, (180069/1000000)⟩, ⟨17, true, (34209/250000)⟩, ⟨57, true, (19827/125000)⟩, ⟨47, false, (173053/500000)⟩, ⟨37, false, (117799/200000)⟩, ⟨478, true, (49109/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨137, false, (266847/500000)⟩, ⟨78, false, (445497/1000000)⟩, ⟨67, false, (180069/1000000)⟩, ⟨17, true, (34209/250000)⟩, ⟨57, true, (19827/125000)⟩, ⟨47, false, (173053/500000)⟩, ⟨37, false, (117799/200000)⟩, ⟨478, true, (49109/500000)⟩, ⟨156, false, (7669/15625)⟩, ⟨346, true, (215749/1000000)⟩, ⟨179, true, (68549/500000)⟩, ⟨79, true, (175917/1000000)⟩, ⟨378, true, (140589/1000000)⟩, ⟨569, true, (48217/250000)⟩, ⟨156, true, (45111/200000)⟩, ⟨356, false, (547231/1000000)⟩, ⟨256, false, (280613/1000000)⟩, ⟨69, true, (101547/1000000)⟩, ⟨56, true, (37201/200000)⟩, ⟨689, true, (18199/100000)⟩, ⟨467, true, (4827/31250)⟩, ⟨468, true, (28049/250000)⟩, ⟨368, true, (191329/1000000)⟩, ⟨56, false, (76149/250000)⟩, ⟨46, false, (11301/50000)⟩, ⟨568, true, (341611/1000000)⟩, ⟨567, true, (50073/500000)⟩, ⟨367, true, (241877/1000000)⟩, ⟨356, true, (225821/500000)⟩, ⟨146, true, (209459/1000000)⟩, ⟨236, false, (205859/1000000)⟩, ⟨169, true, (14733/100000)⟩, ⟨268, true, (5973/50000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (117513/250000)⟩, ⟨234, true, (140423/1000000)⟩, ⟨158, true, (372493/1000000)⟩, ⟨145, true, (353753/1000000)⟩, ⟨359, true, (189923/500000)⟩, ⟨135, true, (132487/250000)⟩, ⟨245, true, (355121/1000000)⟩, ⟨235, true, (13481/31250)⟩, ⟨58, true, (219251/500000)⟩, ⟨89, true, (255767/1000000)⟩, ⟨379, true, (96923/500000)⟩, ⟨369, true, (85569/500000)⟩, ⟨239, true, (129897/500000)⟩, ⟨47, true, (201863/1000000)⟩, ⟨256, true, (33387/250000)⟩, ⟨46, true, (11743/125000)⟩, ⟨189, true, (173711/1000000)⟩, ⟨149, true, (194897/1000000)⟩, ⟨48, true, (25819/200000)⟩, ⟨148, true, (140657/1000000)⟩, ⟨246, true, (149181/1000000)⟩, ⟨15, true, (57583/500000)⟩, ⟨579, false, (39877/250000)⟩, ⟨368, false, (76047/200000)⟩, ⟨589, false, (244027714101/500000000000)⟩, ⟨459, false, (34550786811/100000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨359, false, (141519/250000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨135, false, (424619/500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (110267192099/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨345, true, (75381/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (1921209993739/5500000000000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 40, 41, 42, 43, 47, 48, 49, 57, 58, 59, 60, 62, 66, 68, 70, 71, 72, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 95, 97, 98, 100, 101, 102, 103, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [15, 26, 27, 79, 15], ⟨367, false, (70817/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,8, true⟩, [16, 27, 28, 80, 63, 58], ⟨378, false, (367781/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,9, false⟩, [17, 28, 29, 81, 63, 47], ⟨379, false, (67439/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [18, 29, 30, 82, 84, 63, 32], ⟨147, false, (231037/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [19, 30, 31, 83, 43, 18], ⟨157, true, (27063/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [20, 31, 32, 84, 43, 18], ⟨579, true, (10229/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [65, 0, 80, 82, 55, 24, 23], ⟨67, true, (12077/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [66, 1, 81, 83, 59, 49, 50], ⟨78, true, (246473/1000000)⟩⟩]
def state15 : List Endpoint := [⟨78, true, (246473/1000000)⟩, ⟨67, true, (12077/100000)⟩, ⟨579, true, (10229/100000)⟩, ⟨157, true, (27063/200000)⟩, ⟨147, false, (231037/1000000)⟩, ⟨379, false, (67439/200000)⟩, ⟨378, false, (367781/1000000)⟩, ⟨367, false, (70817/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [67, 2, 82, 84, 43, 49, 54], ⟨237, true, (250873/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [68, 3, 83, 85, 49, 95], ⟨247, true, (189611/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [69, 4, 84, 86, 64, 58, 93], ⟨267, true, (120547/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [70, 5, 85, 87, 92, 50, 88], ⟨137, true, (374211/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [71, 6, 86, 88, 21, 40, 57], ⟨367, true, (32481/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [72, 7, 87, 89, 50, 64], ⟨147, true, (147679/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,1, true⟩, [73, 8, 88, 90, 74, 87], ⟨157, false, (225049/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [74, 9, 89, 91, 44, 29, 46], ⟨167, true, (186779/1000000)⟩⟩]
def state16 : List Endpoint := [⟨167, true, (186779/1000000)⟩, ⟨157, false, (225049/1000000)⟩, ⟨147, true, (147679/1000000)⟩, ⟨367, true, (32481/125000)⟩, ⟨137, true, (374211/1000000)⟩, ⟨267, true, (120547/1000000)⟩, ⟨247, true, (189611/1000000)⟩, ⟨237, true, (250873/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [75, 10, 90, 92, 69, 52, 66], ⟨178, true, (211957/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [76, 11, 91, 93, 38, 42, 36], ⟨678, true, (192733/1000000)⟩⟩, ⟨.polynomial 83, [56, 86], ⟨59, true, (3247/25000)⟩⟩, ⟨.polynomial 84, [34, 49], ⟨235, false, (651093/1000000)⟩⟩, ⟨.polynomial 85, [113, 108, 52], ⟨28, true, (15273/50000)⟩⟩, ⟨.polynomial 86, [112, 70, 30], ⟨34, true, (402693/1000000)⟩⟩, ⟨.polynomial 87, [113, 40, 50], ⟨35, true, (730647/1000000)⟩⟩, ⟨.polynomial 88, [114, 16, 10], ⟨37, true, (236809/500000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (236809/500000)⟩, ⟨35, true, (730647/1000000)⟩, ⟨34, true, (402693/1000000)⟩, ⟨28, true, (15273/50000)⟩, ⟨235, false, (651093/1000000)⟩, ⟨59, true, (3247/25000)⟩, ⟨678, true, (192733/1000000)⟩, ⟨178, true, (211957/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 0, [115, 112, 46], ⟨38, true, (377329/1000000)⟩⟩, ⟨.polynomial 89, [72, 29, 101], ⟨45, true, (453479/1000000)⟩⟩, ⟨.polynomial 90, [30, 18, 98], ⟨58, true, (498089/1000000)⟩⟩, ⟨.polynomial 1, [18, 112, 106], ⟨235, true, (436873/1000000)⟩⟩, ⟨.polynomial 91, [18, 113, 104], ⟨245, true, (375611/1000000)⟩⟩, ⟨.polynomial 92, [77, 113, 43], ⟨125, true, (452103/1000000)⟩⟩, ⟨.polynomial 93, [114, 19, 14], ⟨127, true, (200163/500000)⟩⟩, ⟨.polynomial 94, [115, 114, 62], ⟨129, true, (33333/100000)⟩⟩]
def state18 : List Endpoint := [⟨129, true, (33333/100000)⟩, ⟨127, true, (200163/500000)⟩, ⟨125, true, (452103/1000000)⟩, ⟨245, true, (375611/1000000)⟩, ⟨235, true, (436873/1000000)⟩, ⟨58, true, (498089/1000000)⟩, ⟨45, true, (453479/1000000)⟩, ⟨38, true, (377329/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨129, true, (33333/100000)⟩, ⟨127, true, (200163/500000)⟩, ⟨125, true, (452103/1000000)⟩, ⟨245, true, (375611/1000000)⟩, ⟨235, true, (436873/1000000)⟩, ⟨58, true, (498089/1000000)⟩, ⟨45, true, (453479/1000000)⟩, ⟨38, true, (377329/1000000)⟩, ⟨37, true, (236809/500000)⟩, ⟨35, true, (730647/1000000)⟩, ⟨34, true, (402693/1000000)⟩, ⟨28, true, (15273/50000)⟩, ⟨235, false, (651093/1000000)⟩, ⟨59, true, (3247/25000)⟩, ⟨678, true, (192733/1000000)⟩, ⟨178, true, (211957/1000000)⟩, ⟨167, true, (186779/1000000)⟩, ⟨157, false, (225049/1000000)⟩, ⟨147, true, (147679/1000000)⟩, ⟨367, true, (32481/125000)⟩, ⟨137, true, (374211/1000000)⟩, ⟨267, true, (120547/1000000)⟩, ⟨67, true, (12077/100000)⟩, ⟨579, true, (10229/100000)⟩, ⟨157, true, (27063/200000)⟩, ⟨147, false, (231037/1000000)⟩, ⟨379, false, (67439/200000)⟩, ⟨378, false, (367781/1000000)⟩, ⟨367, false, (70817/200000)⟩, ⟨137, false, (266847/500000)⟩, ⟨78, false, (445497/1000000)⟩, ⟨67, false, (180069/1000000)⟩, ⟨17, true, (34209/250000)⟩, ⟨47, false, (173053/500000)⟩, ⟨37, false, (117799/200000)⟩, ⟨478, true, (49109/500000)⟩, ⟨156, false, (7669/15625)⟩, ⟨179, true, (68549/500000)⟩, ⟨79, true, (175917/1000000)⟩, ⟨378, true, (140589/1000000)⟩, ⟨356, false, (547231/1000000)⟩, ⟨256, false, (280613/1000000)⟩, ⟨467, true, (4827/31250)⟩, ⟨56, false, (76149/250000)⟩, ⟨46, false, (11301/50000)⟩, ⟨567, true, (50073/500000)⟩, ⟨146, true, (209459/1000000)⟩, ⟨236, false, (205859/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (117513/250000)⟩, ⟨379, true, (96923/500000)⟩, ⟨47, true, (201863/1000000)⟩, ⟨256, true, (33387/250000)⟩, ⟨149, true, (194897/1000000)⟩, ⟨15, true, (57583/500000)⟩, ⟨579, false, (39877/250000)⟩, ⟨368, false, (76047/200000)⟩, ⟨589, false, (244027714101/500000000000)⟩, ⟨459, false, (34550786811/100000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨359, false, (141519/250000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨135, false, (424619/500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨58, false, (100814019173/125000000000)⟩, ⟨39, false, (4321471695991/5500000000000)⟩, ⟨38, false, (155714432519/275000000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨34, false, (189947345621/250000000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨345, true, (75381/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 47, 48, 52, 55, 56, 58, 61, 62, 65, 66, 76, 79, 80, 83, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 95, [77, 20, 24], ⟨135, true, (301263/500000)⟩⟩, ⟨.polynomial 96, [78, 20, 46], ⟨356, true, (226497/500000)⟩⟩, ⟨.polynomial 97, [79, 52, 25], ⟨359, true, (24321/62500)⟩⟩, ⟨.polynomial 98, [78, 21, 27], ⟨145, true, (187997/500000)⟩⟩, ⟨.polynomial 99, [79, 46, 49], ⟨456, true, (34761/100000)⟩⟩, ⟨.polynomial 2, [80, 78, 28], ⟨459, true, (28829/100000)⟩⟩, ⟨.polynomial 100, [30, 77, 21], ⟨158, true, (27517/62500)⟩⟩, ⟨.polynomial 101, [52, 78, 21], ⟨568, true, (385879/1000000)⟩⟩]
def state19 : List Endpoint := [⟨568, true, (385879/1000000)⟩, ⟨158, true, (27517/62500)⟩, ⟨459, true, (28829/100000)⟩, ⟨456, true, (34761/100000)⟩, ⟨145, true, (187997/500000)⟩, ⟨359, true, (24321/62500)⟩, ⟨356, true, (226497/500000)⟩, ⟨135, true, (301263/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 102, [18, 62, 97, 14, 75], ⟨14, true, (20359/100000)⟩⟩, ⟨.polynomial 103, [98, 14, 16, 63, 76], ⟨18, true, (214807/1000000)⟩⟩, ⟨.polynomial 3, [19, 96, 99, 23, 75], ⟨15, true, (132599/1000000)⟩⟩, ⟨.polynomial 4, [20, 96, 99, 16, 77], ⟨56, true, (201811/1000000)⟩⟩, ⟨.polynomial 7, [21, 90, 19, 92, 80], ⟨358, true, (10269/62500)⟩⟩, ⟨.polynomial 9, [92, 87, 91, 9, 62], ⟨148, true, (33013/200000)⟩⟩, ⟨.polynomial 104, [9, 67, 8, 60, 73], ⟨469, true, (236539/1000000)⟩⟩, ⟨.polynomial 105, [11, 88, 90, 68, 73], ⟨147, true, (76833/500000)⟩⟩]
def state20 : List Endpoint := [⟨147, true, (76833/500000)⟩, ⟨469, true, (236539/1000000)⟩, ⟨148, true, (33013/200000)⟩, ⟨358, true, (10269/62500)⟩, ⟨56, true, (201811/1000000)⟩, ⟨15, true, (132599/1000000)⟩, ⟨18, true, (214807/1000000)⟩, ⟨14, true, (20359/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 105, [74, 41, 12, 89, 91], ⟨149, false, (482341/1000000)⟩⟩, ⟨.polynomial 106, [12, 90, 92, 2, 75], ⟨467, true, (78617/500000)⟩⟩, ⟨.polynomial 107, [4, 91, 71, 53, 43], ⟨489, true, (74649/500000)⟩⟩, ⟨.polynomial 108, [28, 93, 25, 6, 83], ⟨345, true, (35327/200000)⟩⟩, ⟨.polynomial 109, [29, 65, 8, 97, 60], ⟨57, true, (168009/1000000)⟩⟩, ⟨.polynomial 18, [24, 93, 23, 15, 80], ⟨259, true, (305093/1000000)⟩⟩, ⟨.polynomial 110, [99, 14, 9, 67, 62], ⟨578, true, (95647/1000000)⟩⟩, ⟨.polynomial 111, [111, 15, 108, 21, 79], ⟨56, true, (25647/125000)⟩⟩]
def state21 : List Endpoint := [⟨56, true, (25647/125000)⟩, ⟨578, true, (95647/1000000)⟩, ⟨259, true, (305093/1000000)⟩, ⟨57, true, (168009/1000000)⟩, ⟨345, true, (35327/200000)⟩, ⟨489, true, (74649/500000)⟩, ⟨467, true, (78617/500000)⟩, ⟨149, false, (482341/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 111, [112, 16, 109, 22, 67], ⟨368, true, (128063/500000)⟩⟩, ⟨.polynomial 112, [77, 101, 107, 23, 61], ⟨236, true, (55569/500000)⟩⟩, ⟨.polynomial 112, [78, 102, 108, 24, 73], ⟨156, true, (264979/1000000)⟩⟩, ⟨.polynomial 113, [35, 62, 78, 66, 57], ⟨347, true, (168121/1000000)⟩⟩, ⟨.polynomial 114, [36, 101, 66, 0, 54], ⟨47, true, (6823/31250)⟩⟩, ⟨.polynomial 115, [0, 66, 61, 102, 54], ⟨79, true, (92321/500000)⟩⟩, ⟨.polynomial 116, [113, 50, 31, 107, 47], ⟨237, true, (40009/125000)⟩⟩, ⟨.polynomial 117, [114, 15, 32, 106, 48], ⟨247, true, (228933/1000000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (228933/1000000)⟩, ⟨237, true, (40009/125000)⟩, ⟨79, true, (92321/500000)⟩, ⟨47, true, (6823/31250)⟩, ⟨347, true, (168121/1000000)⟩, ⟨156, true, (264979/1000000)⟩, ⟨236, true, (55569/500000)⟩, ⟨368, true, (128063/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 118, [4, 69, 52, 105, 57], ⟨379, true, (50079/200000)⟩⟩, ⟨.polynomial 118, [5, 70, 53, 106, 59], ⟨147, true, (42891/250000)⟩⟩, ⟨.polynomial 119, [111, 50, 54, 79, 62], ⟨157, true, (30979/200000)⟩⟩, ⟨.polynomial 120, [110, 72, 108, 0, 60], ⟨579, true, (3673/31250)⟩⟩, ⟨.polynomial 121, [18, 73, 109, 52, 61], ⟨679, true, (168487/1000000)⟩⟩, ⟨.polynomial 122, [72, 74, 110, 52, 62], ⟨789, true, (71801/500000)⟩⟩, ⟨.polynomial 123, [3, 0, 15, 75, 93], ⟨178, true, (110829/500000)⟩⟩, ⟨.polynomial 24, [46, 113, 44, 117, 100], ⟨48, true, (43441/250000)⟩⟩]
def state23 : List Endpoint := [⟨48, true, (43441/250000)⟩, ⟨178, true, (110829/500000)⟩, ⟨789, true, (71801/500000)⟩, ⟨679, true, (168487/1000000)⟩, ⟨579, true, (3673/31250)⟩, ⟨157, true, (30979/200000)⟩, ⟨147, true, (42891/250000)⟩, ⟨379, true, (50079/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨48, true, (43441/250000)⟩, ⟨178, true, (110829/500000)⟩, ⟨789, true, (71801/500000)⟩, ⟨679, true, (168487/1000000)⟩, ⟨579, true, (3673/31250)⟩, ⟨157, true, (30979/200000)⟩, ⟨147, true, (42891/250000)⟩, ⟨379, true, (50079/200000)⟩, ⟨247, true, (228933/1000000)⟩, ⟨237, true, (40009/125000)⟩, ⟨79, true, (92321/500000)⟩, ⟨47, true, (6823/31250)⟩, ⟨347, true, (168121/1000000)⟩, ⟨156, true, (264979/1000000)⟩, ⟨236, true, (55569/500000)⟩, ⟨368, true, (128063/500000)⟩, ⟨56, true, (25647/125000)⟩, ⟨578, true, (95647/1000000)⟩, ⟨259, true, (305093/1000000)⟩, ⟨57, true, (168009/1000000)⟩, ⟨345, true, (35327/200000)⟩, ⟨489, true, (74649/500000)⟩, ⟨149, false, (482341/1000000)⟩, ⟨148, true, (33013/200000)⟩, ⟨15, true, (132599/1000000)⟩, ⟨18, true, (214807/1000000)⟩, ⟨14, true, (20359/100000)⟩, ⟨568, true, (385879/1000000)⟩, ⟨158, true, (27517/62500)⟩, ⟨459, true, (28829/100000)⟩, ⟨456, true, (34761/100000)⟩, ⟨145, true, (187997/500000)⟩, ⟨359, true, (24321/62500)⟩, ⟨356, true, (226497/500000)⟩, ⟨135, true, (301263/500000)⟩, ⟨129, true, (33333/100000)⟩, ⟨127, true, (200163/500000)⟩, ⟨125, true, (452103/1000000)⟩, ⟨235, true, (436873/1000000)⟩, ⟨58, true, (498089/1000000)⟩, ⟨38, true, (377329/1000000)⟩, ⟨37, true, (236809/500000)⟩, ⟨35, true, (730647/1000000)⟩, ⟨28, true, (15273/50000)⟩, ⟨235, false, (651093/1000000)⟩, ⟨157, false, (225049/1000000)⟩, ⟨367, true, (32481/125000)⟩, ⟨137, true, (374211/1000000)⟩, ⟨267, true, (120547/1000000)⟩, ⟨67, true, (12077/100000)⟩, ⟨147, false, (231037/1000000)⟩, ⟨379, false, (67439/200000)⟩, ⟨378, false, (367781/1000000)⟩, ⟨367, false, (70817/200000)⟩, ⟨137, false, (266847/500000)⟩, ⟨78, false, (445497/1000000)⟩, ⟨67, false, (180069/1000000)⟩, ⟨17, true, (34209/250000)⟩, ⟨47, false, (173053/500000)⟩, ⟨37, false, (117799/200000)⟩, ⟨478, true, (49109/500000)⟩, ⟨179, true, (68549/500000)⟩, ⟨256, false, (280613/1000000)⟩, ⟨46, false, (11301/50000)⟩, ⟨567, true, (50073/500000)⟩, ⟨146, true, (209459/1000000)⟩, ⟨236, false, (205859/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨579, false, (39877/250000)⟩, ⟨589, false, (244027714101/500000000000)⟩, ⟨459, false, (34550786811/100000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨359, false, (141519/250000)⟩, ⟨358, false, (25769077429/55000000000)⟩, ⟨135, false, (424619/500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 47, 48, 49, 51, 52, 57, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 81, 84, 85, 86, 87, 88, 95, 97, 98, 99, 100, 101, 102, 103, 107, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 124, [85, 27, 15, 81, 73], ⟨468, true, (127433/1000000)⟩⟩, ⟨.polynomial 27, [80, 98, 36, 43, 19, 96, 76], ⟨39, true, (437407/1000000)⟩⟩, ⟨.polynomial 125, [19, 0, 4, 44, 6, 42, 61], ⟨589, true, (64893/200000)⟩⟩, ⟨.polynomial 31, [82, 99, 38, 19, 21, 96, 78], ⟨69, true, (136693/1000000)⟩⟩, ⟨.polynomial 126, [24, 95, 85, 98, 89, 20, 67], ⟨358, true, (195369/1000000)⟩⟩, ⟨.polynomial 127, [17, 96, 65, 99, 90, 54, 68], ⟨378, true, (79641/500000)⟩⟩, ⟨.polynomial 127, [18, 97, 66, 100, 91, 55, 58], ⟨46, true, (97887/1000000)⟩⟩, ⟨.polynomial 128, [54, 98, 8, 101, 1, 100, 63], ⟨138, true, (390011/1000000)⟩⟩]
def state24 : List Endpoint := [⟨138, true, (390011/1000000)⟩, ⟨46, true, (97887/1000000)⟩, ⟨378, true, (79641/500000)⟩, ⟨358, true, (195369/1000000)⟩, ⟨69, true, (136693/1000000)⟩, ⟨589, true, (64893/200000)⟩, ⟨39, true, (437407/1000000)⟩, ⟨468, true, (127433/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 129, [2, 4, 10, 102, 15, 99, 64], ⟨389, true, (811/2500)⟩⟩, ⟨.polynomial 34, [91, 5, 13, 2, 89, 25, 79], ⟨67, true, (3133/25000)⟩⟩, ⟨.polynomial 130, [91, 51, 5, 21, 95, 29, 65], ⟨345, true, (57423/250000)⟩⟩, ⟨.polynomial 131, [90, 54, 46, 50, 29, 36, 86], ⟨89, true, (42139/125000)⟩⟩, ⟨.polynomial 132, [100, 0, 99, 37, 47, 103, 90], ⟨169, true, (4793/31250)⟩⟩, ⟨.polynomial 133, [99, 61, 19, 27, 25, 101, 67], ⟨246, true, (168541/1000000)⟩⟩, ⟨.polynomial 134, [48, 101, 93, 28, 46, 102, 76], ⟨139, true, (182743/500000)⟩⟩, ⟨.polynomial 135, [16, 29, 9, 103, 7, 63, 69], ⟨268, true, (162007/1000000)⟩⟩]
def state25 : List Endpoint := [⟨268, true, (162007/1000000)⟩, ⟨139, true, (182743/500000)⟩, ⟨246, true, (168541/1000000)⟩, ⟨169, true, (4793/31250)⟩, ⟨89, true, (42139/125000)⟩, ⟨345, true, (57423/250000)⟩, ⟨67, true, (3133/25000)⟩, ⟨389, true, (811/2500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 136, [47, 103, 95, 2, 45, 104, 78], ⟨149, true, (69003/250000)⟩⟩, ⟨.polynomial 136, [48, 104, 96, 3, 46, 105, 39], ⟨256, true, (2509/15625)⟩⟩, ⟨.polynomial 137, [100, 105, 22, 4, 98, 0, 88], ⟨267, true, (125589/1000000)⟩⟩, ⟨.polynomial 138, [47, 106, 16, 107, 98, 3, 81], ⟨189, true, (153569/500000)⟩⟩, ⟨.polynomial 139, [99, 28, 3, 109, 49, 56, 91], ⟨279, true, (149871/500000)⟩⟩, ⟨.polynomial 140, [47, 53, 4, 63, 113, 10, 95], ⟨49, true, (35591/100000)⟩⟩, ⟨.polynomial 40, [102, 64, 32, 11, 0, 106, 94], ⟨47, true, (253429/1000000)⟩⟩, ⟨.polynomial 40, [103, 65, 33, 12, 1, 107, 81], ⟨359, true, (414499/1000000)⟩⟩]
def state26 : List Endpoint := [⟨359, true, (414499/1000000)⟩, ⟨47, true, (253429/1000000)⟩, ⟨49, true, (35591/100000)⟩, ⟨279, true, (149871/500000)⟩, ⟨189, true, (153569/500000)⟩, ⟨267, true, (125589/1000000)⟩, ⟨256, true, (2509/15625)⟩, ⟨149, true, (69003/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨359, true, (414499/1000000)⟩, ⟨47, true, (253429/1000000)⟩, ⟨279, true, (149871/500000)⟩, ⟨189, true, (153569/500000)⟩, ⟨267, true, (125589/1000000)⟩, ⟨149, true, (69003/250000)⟩, ⟨268, true, (162007/1000000)⟩, ⟨139, true, (182743/500000)⟩, ⟨169, true, (4793/31250)⟩, ⟨345, true, (57423/250000)⟩, ⟨67, true, (3133/25000)⟩, ⟨389, true, (811/2500)⟩, ⟨138, true, (390011/1000000)⟩, ⟨46, true, (97887/1000000)⟩, ⟨378, true, (79641/500000)⟩, ⟨358, true, (195369/1000000)⟩, ⟨69, true, (136693/1000000)⟩, ⟨39, true, (437407/1000000)⟩, ⟨468, true, (127433/1000000)⟩, ⟨48, true, (43441/250000)⟩, ⟨789, true, (71801/500000)⟩, ⟨679, true, (168487/1000000)⟩, ⟨579, true, (3673/31250)⟩, ⟨157, true, (30979/200000)⟩, ⟨379, true, (50079/200000)⟩, ⟨237, true, (40009/125000)⟩, ⟨79, true, (92321/500000)⟩, ⟨347, true, (168121/1000000)⟩, ⟨156, true, (264979/1000000)⟩, ⟨236, true, (55569/500000)⟩, ⟨368, true, (128063/500000)⟩, ⟨259, true, (305093/1000000)⟩, ⟨57, true, (168009/1000000)⟩, ⟨489, true, (74649/500000)⟩, ⟨148, true, (33013/200000)⟩, ⟨15, true, (132599/1000000)⟩, ⟨18, true, (214807/1000000)⟩, ⟨459, true, (28829/100000)⟩, ⟨456, true, (34761/100000)⟩, ⟨356, true, (226497/500000)⟩, ⟨135, true, (301263/500000)⟩, ⟨129, true, (33333/100000)⟩, ⟨125, true, (452103/1000000)⟩, ⟨235, true, (436873/1000000)⟩, ⟨38, true, (377329/1000000)⟩, ⟨35, true, (730647/1000000)⟩, ⟨235, false, (651093/1000000)⟩, ⟨157, false, (225049/1000000)⟩, ⟨367, true, (32481/125000)⟩, ⟨147, false, (231037/1000000)⟩, ⟨379, false, (67439/200000)⟩, ⟨367, false, (70817/200000)⟩, ⟨137, false, (266847/500000)⟩, ⟨78, false, (445497/1000000)⟩, ⟨17, true, (34209/250000)⟩, ⟨37, false, (117799/200000)⟩, ⟨478, true, (49109/500000)⟩, ⟨179, true, (68549/500000)⟩, ⟨567, true, (50073/500000)⟩, ⟨146, true, (209459/1000000)⟩, ⟨236, false, (205859/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨579, false, (39877/250000)⟩, ⟨589, false, (244027714101/500000000000)⟩, ⟨459, false, (34550786811/100000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨359, false, (141519/250000)⟩, ⟨135, false, (424619/500000)⟩, ⟨125, false, (6024788613/7812500000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1627728091/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 3, 4, 5, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 29, 31, 33, 34, 36, 37, 38, 39, 42, 43, 45, 47, 48, 49, 53, 54, 57, 58, 59, 61, 62, 64, 66, 68, 69, 70, 74, 75, 77, 78, 79, 81, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 141, [36, 0, 3, 45, 84, 15, 67], ⟨89, true, (195243/500000)⟩⟩, ⟨.polynomial 142, [21, 46, 0, 78, 27, 16, 67], ⟨78, true, (78307/250000)⟩⟩, ⟨.polynomial 143, [84, 2, 7, 45, 43, 11, 69], ⟨249, true, (486373/1000000)⟩⟩, ⟨.polynomial 144, [76, 46, 5, 12, 0, 80, 69], ⟨247, true, (136651/500000)⟩⟩, ⟨.polynomial 145, [63, 4, 12, 13, 9, 43, 71], ⟨469, true, (58189/200000)⟩⟩, ⟨.polynomial 41, [62, 14, 78, 45, 10, 82, 71], ⟨147, true, (199963/1000000)⟩⟩, ⟨.polynomial 41, [63, 15, 79, 46, 11, 83, 55], ⟨359, true, (24497/50000)⟩⟩, ⟨.polynomial 41, [56, 73, 64, 16, 12, 84, 80], ⟨135, false, (197917/250000)⟩⟩]
def state27 : List Endpoint := [⟨135, false, (197917/250000)⟩, ⟨359, true, (24497/50000)⟩, ⟨147, true, (199963/1000000)⟩, ⟨469, true, (58189/200000)⟩, ⟨247, true, (136651/500000)⟩, ⟨249, true, (486373/1000000)⟩, ⟨78, true, (78307/250000)⟩, ⟨89, true, (195243/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 146, [29, 17, 81, 47, 3, 85, 74], ⟨467, true, (95293/500000)⟩⟩, ⟨.polynomial 147, [29, 49, 12, 86, 66, 24, 75], ⟨178, true, (3916/15625)⟩⟩, ⟨.polynomial 42, [85, 17, 32, 89, 83, 50, 74], ⟨137, true, (83293/200000)⟩⟩, ⟨.polynomial 148, [12, 41, 67, 97, 30, 59, 64], ⟨346, true, (267557/1000000)⟩⟩, ⟨.polynomial 149, [66, 42, 2, 98, 10, 88, 63], ⟨18, true, (123537/500000)⟩⟩, ⟨.polynomial 150, [85, 42, 54, 52, 44, 89, 81], ⟨369, true, (61499/250000)⟩⟩, ⟨.polynomial 151, [89, 0, 36, 2, 87, 53, 78], ⟨367, true, (69791/250000)⟩⟩, ⟨.polynomial 152, [100, 29, 98, 4, 2, 0, 70], ⟨168, true, (208013/1000000)⟩⟩]
def state28 : List Endpoint := [⟨168, true, (208013/1000000)⟩, ⟨367, true, (69791/250000)⟩, ⟨369, true, (61499/250000)⟩, ⟨18, true, (123537/500000)⟩, ⟨346, true, (267557/1000000)⟩, ⟨137, true, (83293/200000)⟩, ⟨178, true, (3916/15625)⟩, ⟨467, true, (95293/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 153, [98, 40, 21, 41, 57, 43, 68], ⟨249, true, (102983/200000)⟩⟩, ⟨.polynomial 154, [92, 28, 39, 95, 90, 32, 81], ⟨378, true, (85771/500000)⟩⟩, ⟨.polynomial 155, [19, 29, 74, 35, 37, 42, 71], ⟨349, true, (4733/12500)⟩⟩, ⟨.polynomial 156, [59, 32, 54, 7, 106, 57, 88], ⟨146, true, (112713/500000)⟩⟩, ⟨.polynomial 157, [92, 8, 27, 58, 13, 0, 12], ⟨469, true, (331419/1000000)⟩⟩, ⟨.polynomial 158, [56, 94, 93, 22, 105, 96, 70], ⟨59, true, (24103/125000)⟩⟩, ⟨.polynomial 159, [64, 95, 94, 18, 63, 97, 71], ⟨259, true, (17047/40000)⟩⟩, ⟨.polynomial 160, [38, 96, 34, 98, 16, 79, 86], ⟨347, true, (4941/25000)⟩⟩]
def state29 : List Endpoint := [⟨347, true, (4941/25000)⟩, ⟨259, true, (17047/40000)⟩, ⟨59, true, (24103/125000)⟩, ⟨469, true, (331419/1000000)⟩, ⟨146, true, (112713/500000)⟩, ⟨349, true, (4733/12500)⟩, ⟨378, true, (85771/500000)⟩, ⟨249, true, (102983/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨347, true, (4941/25000)⟩, ⟨259, true, (17047/40000)⟩, ⟨59, true, (24103/125000)⟩, ⟨469, true, (331419/1000000)⟩, ⟨349, true, (4733/12500)⟩, ⟨378, true, (85771/500000)⟩, ⟨249, true, (102983/200000)⟩, ⟨168, true, (208013/1000000)⟩, ⟨467, true, (95293/500000)⟩, ⟨135, false, (197917/250000)⟩, ⟨359, true, (24497/50000)⟩, ⟨147, true, (199963/1000000)⟩, ⟨189, true, (153569/500000)⟩, ⟨267, true, (125589/1000000)⟩, ⟨149, true, (69003/250000)⟩, ⟨268, true, (162007/1000000)⟩, ⟨139, true, (182743/500000)⟩, ⟨169, true, (4793/31250)⟩, ⟨345, true, (57423/250000)⟩, ⟨67, true, (3133/25000)⟩, ⟨389, true, (811/2500)⟩, ⟨138, true, (390011/1000000)⟩, ⟨358, true, (195369/1000000)⟩, ⟨69, true, (136693/1000000)⟩, ⟨468, true, (127433/1000000)⟩, ⟨579, true, (3673/31250)⟩, ⟨157, true, (30979/200000)⟩, ⟨156, true, (264979/1000000)⟩, ⟨236, true, (55569/500000)⟩, ⟨368, true, (128063/500000)⟩, ⟨57, true, (168009/1000000)⟩, ⟨489, true, (74649/500000)⟩, ⟨148, true, (33013/200000)⟩, ⟨15, true, (132599/1000000)⟩, ⟨459, true, (28829/100000)⟩, ⟨356, true, (226497/500000)⟩, ⟨135, true, (301263/500000)⟩, ⟨129, true, (33333/100000)⟩, ⟨235, true, (436873/1000000)⟩, ⟨38, true, (377329/1000000)⟩, ⟨35, true, (730647/1000000)⟩, ⟨235, false, (651093/1000000)⟩, ⟨157, false, (225049/1000000)⟩, ⟨147, false, (231037/1000000)⟩, ⟨379, false, (67439/200000)⟩, ⟨367, false, (70817/200000)⟩, ⟨137, false, (266847/500000)⟩, ⟨78, false, (445497/1000000)⟩, ⟨17, true, (34209/250000)⟩, ⟨37, false, (117799/200000)⟩, ⟨179, true, (68549/500000)⟩, ⟨567, true, (50073/500000)⟩, ⟨236, false, (205859/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨579, false, (39877/250000)⟩, ⟨589, false, (244027714101/500000000000)⟩, ⟨459, false, (34550786811/100000000000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 5, 6, 7, 8, 15, 16, 17, 18, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 40, 42, 46, 47, 52, 53, 54, 56, 57, 58, 59, 61, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 111, 112] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 161, [27, 62, 17, 64, 61, 8, 43], ⟨569, true, (122559/500000)⟩⟩, ⟨.polynomial 48, [41, 15, 34, 5, 74, 35, 10], ⟨49, true, (104939/250000)⟩⟩, ⟨.polynomial 162, [42, 64, 68, 0, 32, 6, 58], ⟨37, true, (123443/250000)⟩⟩, ⟨.polynomial 163, [0, 34, 8, 1, 42, 65, 50], ⟨349, true, (101469/250000)⟩⟩, ⟨.polynomial 164, [42, 66, 70, 10, 74, 0, 60], ⟨237, true, (365441/1000000)⟩⟩, ⟨.polynomial 165, [41, 67, 31, 1, 71, 19, 61], ⟨137, true, (418433/1000000)⟩⟩, ⟨.polynomial 51, [51, 62, 57, 2, 72, 9, 68], ⟨356, false, (546993/1000000)⟩⟩, ⟨.polynomial 51, [52, 63, 42, 69, 73, 10, 3], ⟨567, false, (24337/200000)⟩⟩]
def state30 : List Endpoint := [⟨567, false, (24337/200000)⟩, ⟨356, false, (546993/1000000)⟩, ⟨137, true, (418433/1000000)⟩, ⟨237, true, (365441/1000000)⟩, ⟨349, true, (101469/250000)⟩, ⟨37, true, (123443/250000)⟩, ⟨49, true, (104939/250000)⟩, ⟨569, true, (122559/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [53, 64, 43, 70, 74, 11, 59], ⟨349, false, (30823/62500)⟩⟩, ⟨.polynomial 51, [44, 71, 60, 5, 75, 12, 65], ⟨367, true, (328783/1000000)⟩⟩, ⟨.polynomial 51, [45, 72, 61, 6, 76, 13, 55], ⟨459, true, (320819/1000000)⟩⟩, ⟨.polynomial 51, [56, 67, 46, 73, 62, 7, 77], ⟨469, false, (212709/500000)⟩⟩, ⟨.polynomial 166, [47, 43, 41, 1, 34, 15, 3], ⟨568, true, (108761/250000)⟩⟩, ⟨.polynomial 167, [40, 44, 20, 2, 0, 27, 1], ⟨158, true, (266059/500000)⟩⟩, ⟨.polynomial 168, [22, 75, 76, 41, 17, 40, 71], ⟨679, true, (172979/1000000)⟩⟩, ⟨.polynomial 169, [15, 14, 77, 50, 11, 66, 59], ⟨456, true, (12161/31250)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (12161/31250)⟩, ⟨679, true, (172979/1000000)⟩, ⟨158, true, (266059/500000)⟩, ⟨568, true, (108761/250000)⟩, ⟨469, false, (212709/500000)⟩, ⟨459, true, (320819/1000000)⟩, ⟨367, true, (328783/1000000)⟩, ⟨349, false, (30823/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 170, [83, 15, 47, 51, 36, 0, 7], ⟨568, true, (439339/1000000)⟩⟩, ⟨.polynomial 171, [91, 42, 86, 47, 40, 87, 9], ⟨29, true, (322703/1000000)⟩⟩, ⟨.polynomial 172, [91, 43, 34, 48, 90, 84, 60], ⟨39, true, (91399/200000)⟩⟩, ⟨.polynomial 173, [86, 44, 50, 85, 39, 83, 10], ⟨578, true, (27873/250000)⟩⟩, ⟨.polynomial 174, [85, 45, 37, 86, 36, 71, 62], ⟨369, true, (8581/31250)⟩⟩, ⟨.polynomial 175, [71, 84, 83, 7, 35, 1, 64], ⟨589, true, (402577/1000000)⟩⟩, ⟨.polynomial 176, [7, 85, 84, 5, 25, 2, 77], ⟨467, true, (48097/250000)⟩⟩, ⟨.polynomial 177, [41, 35, 12, 44, 33, 55, 14], ⟨158, true, (280373/500000)⟩⟩]
def state32 : List Endpoint := [⟨158, true, (280373/500000)⟩, ⟨467, true, (48097/250000)⟩, ⟨589, true, (402577/1000000)⟩, ⟨369, true, (8581/31250)⟩, ⟨578, true, (27873/250000)⟩, ⟨39, true, (91399/200000)⟩, ⟨29, true, (322703/1000000)⟩, ⟨568, true, (439339/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨158, true, (280373/500000)⟩, ⟨467, true, (48097/250000)⟩, ⟨589, true, (402577/1000000)⟩, ⟨369, true, (8581/31250)⟩, ⟨39, true, (91399/200000)⟩, ⟨29, true, (322703/1000000)⟩, ⟨568, true, (439339/1000000)⟩, ⟨469, false, (212709/500000)⟩, ⟨459, true, (320819/1000000)⟩, ⟨367, true, (328783/1000000)⟩, ⟨349, false, (30823/62500)⟩, ⟨356, false, (546993/1000000)⟩, ⟨137, true, (418433/1000000)⟩, ⟨237, true, (365441/1000000)⟩, ⟨37, true, (123443/250000)⟩, ⟨347, true, (4941/25000)⟩, ⟨259, true, (17047/40000)⟩, ⟨59, true, (24103/125000)⟩, ⟨135, false, (197917/250000)⟩, ⟨359, true, (24497/50000)⟩, ⟨147, true, (199963/1000000)⟩, ⟨189, true, (153569/500000)⟩, ⟨267, true, (125589/1000000)⟩, ⟨268, true, (162007/1000000)⟩, ⟨139, true, (182743/500000)⟩, ⟨169, true, (4793/31250)⟩, ⟨345, true, (57423/250000)⟩, ⟨67, true, (3133/25000)⟩, ⟨389, true, (811/2500)⟩, ⟨468, true, (127433/1000000)⟩, ⟨579, true, (3673/31250)⟩, ⟨236, true, (55569/500000)⟩, ⟨368, true, (128063/500000)⟩, ⟨57, true, (168009/1000000)⟩, ⟨489, true, (74649/500000)⟩, ⟨148, true, (33013/200000)⟩, ⟨15, true, (132599/1000000)⟩, ⟨129, true, (33333/100000)⟩, ⟨35, true, (730647/1000000)⟩, ⟨235, false, (651093/1000000)⟩, ⟨367, false, (70817/200000)⟩, ⟨137, false, (266847/500000)⟩, ⟨17, true, (34209/250000)⟩, ⟨37, false, (117799/200000)⟩, ⟨567, true, (50073/500000)⟩, ⟨236, false, (205859/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨579, false, (39877/250000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨35, false, (424619/500000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1432194813/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 5, 6, 7, 12, 13, 14, 15, 17, 18, 19, 21, 24, 25, 26, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 48, 49, 52, 53, 54, 55, 56, 57, 61, 64, 65, 69, 70, 72, 73, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 97, 98] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 57, [55, 37, 59, 24, 13, 52, 39], ⟨179, true, (76007/500000)⟩⟩, ⟨.polynomial 178, [20, 28, 18, 10, 5, 45, 50], ⟨679, true, (100421/500000)⟩⟩, ⟨.polynomial 179, [58, 0, 36, 11, 30, 3, 12], ⟨678, true, (263957/1000000)⟩⟩, ⟨.polynomial 180, [22, 63, 20, 35, 7, 9, 52], ⟨689, true, (174113/500000)⟩⟩, ⟨.polynomial 181, [65, 1, 16, 64, 46, 36, 47], ⟨168, true, (50121/200000)⟩⟩, ⟨.polynomial 182, [31, 1, 13, 37, 24, 34, 15], ⟨568, true, (455401/1000000)⟩⟩, ⟨.polynomial 183, [58, 38, 30, 0, 25, 1, 24], ⟨689, true, (395423/1000000)⟩⟩, ⟨.polynomial 184, [48, 14, 27, 10, 22, 32, 64], ⟨679, false, (6189/20000)⟩⟩]
def state33 : List Endpoint := [⟨679, false, (6189/20000)⟩, ⟨689, true, (395423/1000000)⟩, ⟨568, true, (455401/1000000)⟩, ⟨168, true, (50121/200000)⟩, ⟨689, true, (174113/500000)⟩, ⟨678, true, (263957/1000000)⟩, ⟨679, true, (100421/500000)⟩, ⟨179, true, (76007/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨679, false, (6189/20000)⟩, ⟨689, true, (395423/1000000)⟩, ⟨179, true, (76007/500000)⟩, ⟨158, true, (280373/500000)⟩, ⟨589, true, (402577/1000000)⟩, ⟨29, true, (322703/1000000)⟩, ⟨356, false, (546993/1000000)⟩, ⟨237, true, (365441/1000000)⟩, ⟨37, true, (123443/250000)⟩, ⟨259, true, (17047/40000)⟩, ⟨135, false, (197917/250000)⟩, ⟨359, true, (24497/50000)⟩, ⟨189, true, (153569/500000)⟩, ⟨267, true, (125589/1000000)⟩, ⟨268, true, (162007/1000000)⟩, ⟨67, true, (3133/25000)⟩, ⟨389, true, (811/2500)⟩, ⟨579, true, (3673/31250)⟩, ⟨236, true, (55569/500000)⟩, ⟨57, true, (168009/1000000)⟩, ⟨148, true, (33013/200000)⟩, ⟨15, true, (132599/1000000)⟩, ⟨35, true, (730647/1000000)⟩, ⟨367, false, (70817/200000)⟩, ⟨37, false, (117799/200000)⟩, ⟨236, false, (205859/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨579, false, (39877/250000)⟩, ⟨145, false, (1692805187/3125000000)⟩, ⟨29, false, (131329135823/275000000000)⟩, ⟨28, false, (13419319303/25000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 7, 8, 10, 13, 19, 21, 22, 24, 26, 27, 29, 30, 31, 35, 36, 38, 39, 41, 43, 44, 46, 48, 51, 53, 54, 55, 56, 58, 59, 61, 62, 63, 66, 67, 68, 69, 70] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 185, [3, 31, 20, 17, 32, 2, 28], ⟨789, true, (158183/1000000)⟩⟩, ⟨.polynomial 60, [23, 13, 22, 17, 38, 5, 11], ⟨89, true, (19187/40000)⟩⟩, ⟨.polynomial 186, [20, 1, 15, 18, 9, 3, 25], ⟨289, true, (286407/500000)⟩⟩, ⟨.polynomial 187, [29, 27, 10], ⟨27, false, (236277/500000)⟩⟩, ⟨.polynomial 61, [42, 40, 18], ⟨28, true, (348007/1000000)⟩⟩, ⟨.polynomial 188, [13, 24, 38], ⟨35, true, (754781/1000000)⟩⟩, ⟨.polynomial 69, [13, 41, 39], ⟨235, true, (551441/1000000)⟩⟩, ⟨.polynomial 189, [32, 14, 30], ⟨267, false, (194503/1000000)⟩⟩]
def state34 : List Endpoint := [⟨267, false, (194503/1000000)⟩, ⟨235, true, (551441/1000000)⟩, ⟨35, true, (754781/1000000)⟩, ⟨28, true, (348007/1000000)⟩, ⟨27, false, (236277/500000)⟩, ⟨289, true, (286407/500000)⟩, ⟨89, true, (19187/40000)⟩, ⟨789, true, (158183/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 190, [43, 17, 35], ⟨279, true, (359667/1000000)⟩⟩, ⟨.polynomial 191, [43, 0, 9], ⟨267, true, (143217/1000000)⟩⟩, ⟨.polynomial 191, [2, 44, 10], ⟨279, false, (410953/1000000)⟩⟩, ⟨.polynomial 192, [8, 0], ⟨278, true, (171353/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 2,8, false⟩, [8, 2, 27, 50, 7, 0], ⟨268, true, (43229/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, true⟩, [43, 0, 49, 51, 18, 11], ⟨69, true, (69509/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [43, 48, 0, 52, 8, 7, 25], ⟨356, true, (279709/500000)⟩⟩]
def state35 : List Endpoint := [⟨356, true, (279709/500000)⟩, ⟨69, true, (69509/500000)⟩, ⟨268, true, (43229/250000)⟩, ⟨278, true, (171353/500000)⟩, ⟨279, false, (410953/1000000)⟩, ⟨267, true, (143217/1000000)⟩, ⟨279, true, (359667/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS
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
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  exact false_of_endpoints (index := areaIndex (3,5,6))
    (l := 0) (u := 21) (low := (279709/500000)) (high := (546993/1000000))
    hstate35 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmppmmppp
