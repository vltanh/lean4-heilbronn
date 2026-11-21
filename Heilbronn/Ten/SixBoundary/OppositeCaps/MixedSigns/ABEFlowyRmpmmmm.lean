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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyBoundsRmpmmm

/-! The scalar contradiction of the AB/EF route Rmpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmpmmmm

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,3) true, Bracket.fact (7,2,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-7011833231/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((5614255231/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2061273929/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-38810476587/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-811061057/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((51326350139/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-34284212099/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-78560724237/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-66274170041/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((7020707219/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-4419891447/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-3488060667/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-63374568043/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,1,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-217644435423/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-252781282857/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((48580538667/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-12840770601/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-37318756029/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb20 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,2,5) false) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht18 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb21 := (Bracket.fact (0,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨489, false, (451800466817/1000000000000)⟩, ⟨149, false, (12943801957/31250000000)⟩, ⟨458, false, (144626383933/500000000000)⟩, ⟨145, false, (114968874201/250000000000)⟩, ⟨139, false, (32129185579/50000000000)⟩, ⟨358, false, (15639935539/40000000000)⟩, ⟨135, false, (417357/500000)⟩, ⟨134, false, (376029637393/500000000000)⟩, ⟨345, false, (2034355643/5000000000)⟩, ⟨129, false, (52088085133/100000000000)⟩, ⟨128, false, (147362433547/200000000000)⟩, ⟨258, false, (753402968001/1000000000000)⟩, ⟨125, false, (75721883547/100000000000)⟩, ⟨248, false, (91053741647/200000000000)⟩, ⟨124, false, (80539282521/100000000000)⟩, ⟨245, false, (38074234793/62500000000)⟩, ⟨123, false, (266836135711/500000000000)⟩, ⟨234, false, (56806153421/125000000000)⟩, ⟨18, false, (470109/1000000)⟩, ⟨58, false, (205298417243/250000000000)⟩, ⟨49, false, (596123575403/1000000000000)⟩, ⟨48, false, (562661/1000000)⟩, ⟨45, false, (275690213107/500000000000)⟩, ⟨39, false, (73241819503/100000000000)⟩, ⟨13, false, (196203281913/500000000000)⟩, ⟨35, false, (417357/500000)⟩, ⟨34, false, (335948317741/500000000000)⟩, ⟨29, false, (93160710893/200000000000)⟩, ⟨26, false, (94167929883/500000000000)⟩, ⟨25, false, (121703307387/200000000000)⟩, ⟨24, false, (578917563737/1000000000000)⟩, ⟨169, true, (97453777243/1000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (11753866287/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (55888226321/500000000000)⟩, ⟨346, true, (259325378459/1000000000000)⟩, ⟨134, true, (135031125799/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (436509677311/1000000000000)⟩, ⟨124, true, (306333568043/500000000000)⟩, ⟨245, true, (7462609783/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (12123/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (498813822663/1000000000000)⟩, ⟨49, true, (17770328763/62500000000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (164051682259/500000000000)⟩, ⟨38, true, (112039595133/1000000000000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (24087942927/40000000000)⟩, ⟨34, true, (455461353611/1000000000000)⟩, ⟨28, true, (211791151653/1000000000000)⟩, ⟨24, true, (77665996067/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (451800466817/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((451800466817/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (12943801957/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((12943801957/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (144626383933/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((144626383933/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (114968874201/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((114968874201/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (32129185579/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((32129185579/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (15639935539/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((15639935539/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (417357/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((417357/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (376029637393/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((376029637393/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (2034355643/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((2034355643/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (52088085133/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((52088085133/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (147362433547/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((147362433547/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (753402968001/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((753402968001/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (75721883547/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((75721883547/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (91053741647/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((91053741647/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (80539282521/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((80539282521/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (38074234793/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((38074234793/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (266836135711/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((266836135711/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (56806153421/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((56806153421/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (470109/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((470109/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (205298417243/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((205298417243/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (596123575403/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((596123575403/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (562661/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((562661/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (275690213107/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((275690213107/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (73241819503/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((73241819503/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (196203281913/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((196203281913/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (417357/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((417357/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (335948317741/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((335948317741/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (93160710893/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((93160710893/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (94167929883/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((94167929883/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (121703307387/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((121703307387/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (578917563737/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((578917563737/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    floor_seed hs (1,6,9) true (97453777243/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-97453777243/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (11753866287/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-11753866287/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (55888226321/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-55888226321/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (259325378459/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-259325378459/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (135031125799/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-135031125799/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (436509677311/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-436509677311/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (306333568043/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-306333568043/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (7462609783/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-7462609783/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (12123/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-12123/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (498813822663/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-498813822663/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,9) true (17770328763/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-17770328763/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (164051682259/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-164051682259/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (112039595133/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-112039595133/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (24087942927/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-24087942927/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (455461353611/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-455461353611/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (211791151653/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-211791151653/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (77665996067/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-77665996067/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,4,6,8⟩
def clause : Clause := [[(-1,[24, 68]), (1,[26, 48]), (-1,[28, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [[(-1,[34, 68]), (1,[36, 48]), (-1,[38, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(-1,[135, 579]), (-1,[357, 159]), (1,[359, 157])]]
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
def rel : Relation := Relation.plucker ⟨1,0,3,6,8⟩
def clause : Clause := [[(1,[13, 168]), (-1,[16, 138]), (-1,[18, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [[(-1,[123, 68]), (-1,[136, 28]), (-1,[126, 38]), (1,[236, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportQuad (5,3,8,4) [7] true 0
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportQuad (5,4,8,3) [7] false 0
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportQuad (4,1,9,5) [7] false 0
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨0,2,6,7,8⟩
def clause : Clause := [[(1,[26, 78]), (-1,[27, 68]), (-1,[28, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨0,3,6,7,8⟩
def clause : Clause := [[(1,[36, 78]), (-1,[37, 68]), (-1,[38, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(-1,[235, 145]), (1,[245, 135]), (-1,[125, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,2,3,4,7⟩
def clause : Clause := [[(-1,[235, 457]), (-1,[245, 357]), (1,[257, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(-1,[125, 579]), (-1,[257, 159]), (1,[259, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [[(1,[134, 158]), (-1,[135, 148]), (-1,[138, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,3,5,6,8⟩
def clause : Clause := [[(1,[135, 168]), (-1,[136, 158]), (-1,[138, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(-1,[46, 168]), (1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨8,0,2,3,7⟩
def clause : Clause := [[(-1,[28, 378]), (1,[38, 278]), (-1,[78, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 4 2 5 1 9
def clause : Clause := [[(1,[125, 49]), (-1,[159, 24]), (-1,[129, 45]), (-1,[259, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 1 3 4 5 7
def clause : Clause := [[(1,[345, 17]), (-1,[457, 13]), (-1,[357, 14]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 6 4 5 1 7
def clause : Clause := [[(1,[145, 67]), (-1,[157, 46]), (-1,[147, 56]), (-1,[457, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 3 4 5 1 7
def clause : Clause := [[(1,[145, 237]), (-1,[157, 234]), (-1,[147, 235]), (-1,[457, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [[(-1,[14, 359]), (-1,[149, 35]), (-1,[19, 345]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 7 0 4 5 1
def clause : Clause := [[(1,[45, 137]), (-1,[145, 37]), (-1,[15, 347]), (-1,[14, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 7 2 4 5 1
def clause : Clause := [[(1,[245, 137]), (-1,[145, 237]), (-1,[125, 347]), (-1,[124, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 7 2 4 5 6
def clause : Clause := [[(1,[245, 367]), (-1,[456, 237]), (-1,[256, 347]), (-1,[246, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 4 5 2 3 1 6
def clause : Clause := [[(1,[123, 456]), (-1,[136, 245]), (-1,[126, 345]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(-1,[357, 149]), (-1,[579, 134]), (1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 5 1 0 3 6 7
def clause : Clause := [[(-1,[36, 157]), (-1,[367, 15]), (-1,[67, 135]), (1,[37, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 5 1 3 6 7 9
def clause : Clause := [[(-1,[367, 159]), (1,[679, 135]), (-1,[379, 156]), (-1,[369, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 1 7 2 3 4 5
def clause : Clause := [[(-1,[234, 157]), (-1,[345, 127]), (1,[245, 137]), (-1,[235, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 6 9 2 3 1 7
def clause : Clause := [[(-1,[123, 679]), (-1,[137, 269]), (1,[127, 369]), (-1,[237, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,3,5,1)
def clause : Clause := [[(1,[35]), (1,[15]), (-1,[13]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(-1,[35]), (1,[57]), (1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,3,1,7)
def clause : Clause := [[(-1,[13]), (1,[17]), (1,[37]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(-1,[135]), (1,[137]), (-1,[357]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.supportPent (6,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C106

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (5,3,8,4) [7] true 0 (by decide +kernel) (by decide +kernel),
    support_quad_clause p.domain hs (5,4,8,3) [7] false 0 (by decide +kernel) (by decide +kernel),
    support_quad_clause p.domain hs (4,1,9,5) [7] false 0 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.2
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 60, 53], ⟨468, false, (376661/1000000)⟩⟩, ⟨.polynomial 1, [47, 46, 32], ⟨129, true, (283453/1000000)⟩⟩, ⟨.polynomial 2, [44, 41, 39], ⟨345, true, (18611/62500)⟩⟩, ⟨.polynomial 2, [11, 42, 40], ⟨347, false, (27609/125000)⟩⟩, ⟨.polynomial 3, [7, 41, 39], ⟨157, false, (68469/250000)⟩⟩, ⟨.polynomial 4, [72, 58, 71, 65, 26], ⟨26, true, (99191/1000000)⟩⟩, ⟨.polynomial 4, [73, 59, 72, 66, 34], ⟨48, true, (296339/1000000)⟩⟩, ⟨.polynomial 5, [72, 60, 69, 67, 28], ⟨36, true, (93799/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (93799/1000000)⟩, ⟨48, true, (296339/1000000)⟩, ⟨26, true, (99191/1000000)⟩, ⟨157, false, (68469/250000)⟩, ⟨347, false, (27609/125000)⟩, ⟨345, true, (18611/62500)⟩, ⟨129, true, (283453/1000000)⟩, ⟨468, false, (376661/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [72, 62, 71, 65, 31], ⟨15, true, (111891/1000000)⟩⟩, ⟨.polynomial 7, [57, 54, 56, 55, 18], ⟨246, true, (187323/1000000)⟩⟩, ⟨.polynomial 8, [78, 51, 75, 60, 27], ⟨38, true, (56119/500000)⟩⟩, ⟨.polynomial 9, [62, 52, 61, 55, 28], ⟨138, true, (41907/250000)⟩⟩, ⟨.polynomial 10, [61, 47, 60, 49, 15], ⟨247, true, (23033/125000)⟩⟩, ⟨.polynomial 11, [10, 48, 57, 50, 16], ⟨347, true, (169447/1000000)⟩⟩, ⟨.polynomial 11, [11, 49, 58, 51, 10], ⟨145, true, (70561/200000)⟩⟩, ⟨.polynomial 12, [59, 49, 56, 50, 11], ⟨148, true, (133291/500000)⟩⟩]
def state1 : List Endpoint := [⟨148, true, (133291/500000)⟩, ⟨145, true, (70561/200000)⟩, ⟨347, true, (169447/1000000)⟩, ⟨247, true, (23033/125000)⟩, ⟨138, true, (41907/250000)⟩, ⟨38, true, (56119/500000)⟩, ⟨246, true, (187323/1000000)⟩, ⟨15, true, (111891/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 13, [80, 53, 77, 55, 24], ⟨57, true, (106321/500000)⟩⟩, ⟨.polynomial 14, [57, 54, 56, 2, 12], ⟨345, true, (79841/250000)⟩⟩, ⟨.polynomial 14, [58, 55, 57, 3, 26], ⟨157, true, (214973/1000000)⟩⟩, ⟨.polynomial 15, [59, 51, 58, 52, 14], ⟨359, true, (115571/500000)⟩⟩, ⟨.polynomial 16, [83, 5, 11, 64, 26], ⟨14, true, (7613/40000)⟩⟩, ⟨.polynomial 17, [84, 54, 75, 61, 25], ⟨15, true, (62717/500000)⟩⟩, ⟨.polynomial 18, [78, 10, 77, 60, 46], ⟨168, true, (2117/20000)⟩⟩, ⟨.polynomial 19, [71, 56, 21, 8, 35], ⟨149, true, (207313/1000000)⟩⟩]
def state2 : List Endpoint := [⟨149, true, (207313/1000000)⟩, ⟨168, true, (2117/20000)⟩, ⟨15, true, (62717/500000)⟩, ⟨14, true, (7613/40000)⟩, ⟨359, true, (115571/500000)⟩, ⟨157, true, (214973/1000000)⟩, ⟨345, true, (79841/250000)⟩, ⟨57, true, (106321/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 20, [70, 83, 69, 3, 22, 84, 54], ⟨169, true, (24357/200000)⟩⟩, ⟨.polynomial 21, [1, 19, 23, 85, 72, 81, 39], ⟨69, true, (108667/1000000)⟩⟩, ⟨.polynomial 22, [8, 82, 11, 18, 66, 86, 33], ⟨56, true, (156169/1000000)⟩⟩, ⟨.polynomial 23, [78, 80, 65, 93, 73, 16, 45], ⟨236, true, (23859/200000)⟩⟩, ⟨.polynomial 24, [13, 73, 61, 18, 64, 74, 29], ⟨256, true, (28431/200000)⟩⟩, ⟨.polynomial 25, [89, 17, 82, 73, 22, 67, 53], ⟨468, true, (14873/62500)⟩⟩, ⟨.polynomial 26, [3, 18, 83, 70, 88, 68, 54], ⟨568, true, (324213/1000000)⟩⟩, ⟨.polynomial 27, [95, 66, 9, 17, 94, 68, 37], ⟨47, true, (61821/500000)⟩⟩]
def state3 : List Endpoint := [⟨47, true, (61821/500000)⟩, ⟨568, true, (324213/1000000)⟩, ⟨468, true, (14873/62500)⟩, ⟨256, true, (28431/200000)⟩, ⟨236, true, (23859/200000)⟩, ⟨56, true, (156169/1000000)⟩, ⟨69, true, (108667/1000000)⟩, ⟨169, true, (24357/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 28, [24, 88, 70], ⟨13, true, (279799/1000000)⟩⟩, ⟨.polynomial 29, [1, 16, 70], ⟨45, true, (107321/250000)⟩⟩, ⟨.polynomial 30, [94, 87, 4], ⟨48, true, (13249/31250)⟩⟩, ⟨.polynomial 31, [8, 88, 4], ⟨58, true, (286691/500000)⟩⟩, ⟨.polynomial 32, [92, 89, 13], ⟨18, true, (5837/20000)⟩⟩, ⟨.polynomial 33, [9, 83, 75], ⟨123, true, (61059/200000)⟩⟩, ⟨.polynomial 34, [84, 83, 13], ⟨129, true, (61557/200000)⟩⟩, ⟨.polynomial 35, [25, 78, 76], ⟨345, true, (355447/1000000)⟩⟩]
def state4 : List Endpoint := [⟨345, true, (355447/1000000)⟩, ⟨129, true, (61557/200000)⟩, ⟨123, true, (61059/200000)⟩, ⟨18, true, (5837/20000)⟩, ⟨58, true, (286691/500000)⟩, ⟨48, true, (13249/31250)⟩, ⟨45, true, (107321/250000)⟩, ⟨13, true, (279799/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨345, true, (355447/1000000)⟩, ⟨129, true, (61557/200000)⟩, ⟨123, true, (61059/200000)⟩, ⟨18, true, (5837/20000)⟩, ⟨58, true, (286691/500000)⟩, ⟨48, true, (13249/31250)⟩, ⟨45, true, (107321/250000)⟩, ⟨13, true, (279799/1000000)⟩, ⟨568, true, (324213/1000000)⟩, ⟨468, true, (14873/62500)⟩, ⟨256, true, (28431/200000)⟩, ⟨56, true, (156169/1000000)⟩, ⟨69, true, (108667/1000000)⟩, ⟨15, true, (62717/500000)⟩, ⟨14, true, (7613/40000)⟩, ⟨359, true, (115571/500000)⟩, ⟨157, true, (214973/1000000)⟩, ⟨148, true, (133291/500000)⟩, ⟨347, true, (169447/1000000)⟩, ⟨247, true, (23033/125000)⟩, ⟨138, true, (41907/250000)⟩, ⟨38, true, (56119/500000)⟩, ⟨246, true, (187323/1000000)⟩, ⟨36, true, (93799/1000000)⟩, ⟨26, true, (99191/1000000)⟩, ⟨157, false, (68469/250000)⟩, ⟨468, false, (376661/1000000)⟩, ⟨489, false, (451800466817/1000000000000)⟩, ⟨149, false, (12943801957/31250000000)⟩, ⟨458, false, (144626383933/500000000000)⟩, ⟨145, false, (114968874201/250000000000)⟩, ⟨358, false, (15639935539/40000000000)⟩, ⟨345, false, (2034355643/5000000000)⟩, ⟨128, false, (147362433547/200000000000)⟩, ⟨258, false, (753402968001/1000000000000)⟩, ⟨125, false, (75721883547/100000000000)⟩, ⟨248, false, (91053741647/200000000000)⟩, ⟨245, false, (38074234793/62500000000)⟩, ⟨123, false, (266836135711/500000000000)⟩, ⟨234, false, (56806153421/125000000000)⟩, ⟨18, false, (470109/1000000)⟩, ⟨58, false, (205298417243/250000000000)⟩, ⟨49, false, (596123575403/1000000000000)⟩, ⟨48, false, (562661/1000000)⟩, ⟨45, false, (275690213107/500000000000)⟩, ⟨13, false, (196203281913/500000000000)⟩, ⟨35, false, (417357/500000)⟩, ⟨34, false, (335948317741/500000000000)⟩, ⟨29, false, (93160710893/200000000000)⟩, ⟨25, false, (121703307387/200000000000)⟩, ⟨24, false, (578917563737/1000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (11753866287/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (259325378459/1000000000000)⟩, ⟨134, true, (135031125799/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (306333568043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (12123/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (24087942927/40000000000)⟩, ⟨34, true, (455461353611/1000000000000)⟩, ⟨28, true, (211791151653/1000000000000)⟩, ⟨24, true, (77665996067/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 18, 19, 20, 21, 24, 26, 27, 28, 29, 30, 32, 34, 35, 39, 40, 41, 42, 43, 45, 48, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 69, 70, 72, 73, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 90, 92, 93, 94, 96, 100, 104, 105, 106, 107, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 36, [54, 53, 16], ⟨145, true, (400973/1000000)⟩⟩, ⟨.polynomial 37, [1, 32], ⟨458, true, (97791/1000000)⟩⟩, ⟨.polynomial 38, [2, 31], ⟨358, true, (82419/500000)⟩⟩, ⟨.polynomial 39, [2, 31], ⟨459, true, (23267/250000)⟩⟩, ⟨.polynomial 40, [9, 54], ⟨248, true, (184043/1000000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (599027/1000000)⟩⟩, ⟨.polynomial 42, [6], ⟨135, false, (644553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [56, 17, 18, 31, 74, 8, 59], ⟨169, true, (74061/500000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (74061/500000)⟩, ⟨135, false, (644553/1000000)⟩, ⟨134, false, (599027/1000000)⟩, ⟨248, true, (184043/1000000)⟩, ⟨459, true, (23267/250000)⟩, ⟨358, true, (82419/500000)⟩, ⟨458, true, (97791/1000000)⟩, ⟨145, true, (400973/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [56, 69, 20, 32, 78, 73, 23], ⟨356, true, (61573/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 68, 78, 32, 22, 66, 8], ⟨156, true, (227883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [55, 65, 78, 33, 16, 10, 9], ⟨456, true, (95957/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 1,8, true⟩, [56, 66, 79, 34, 14, 31], ⟨168, true, (21779/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [55, 21, 78, 81, 83, 33], ⟨36, true, (11729/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [56, 22, 79, 82, 19, 17], ⟨56, true, (82863/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [57, 23, 80, 83, 60, 14, 11], ⟨356, false, (236393/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [58, 24, 81, 84, 59, 44], ⟨456, false, (416919/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, false, (416919/1000000)⟩, ⟨356, false, (236393/500000)⟩, ⟨56, true, (82863/500000)⟩, ⟨36, true, (11729/125000)⟩, ⟨168, true, (21779/200000)⟩, ⟨456, true, (95957/250000)⟩, ⟨156, true, (227883/1000000)⟩, ⟨356, true, (61573/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 4,9, true⟩, [59, 25, 82, 85, 58, 43], ⟨469, false, (473739/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [60, 26, 83, 86, 58, 15], ⟨568, false, (533567/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,8, false⟩, [61, 27, 84, 87, 58, 35], ⟨168, false, (135321/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [59, 7, 85, 87, 93, 21, 83], ⟨236, true, (134997/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [58, 75, 82, 0, 39, 38, 73], ⟨467, true, (61113/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [56, 11, 83, 31, 85, 18, 41], ⟨368, true, (115833/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,4, true⟩, [54, 76, 78, 40, 93, 66], ⟨47, false, (48803/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [55, 77, 79, 41, 93, 29], ⟨57, true, (235769/1000000)⟩⟩]
def state7 : List Endpoint := [⟨57, true, (235769/1000000)⟩, ⟨47, false, (48803/250000)⟩, ⟨368, true, (115833/1000000)⟩, ⟨467, true, (61113/500000)⟩, ⟨236, true, (134997/1000000)⟩, ⟨168, false, (135321/500000)⟩, ⟨568, false, (533567/1000000)⟩, ⟨469, false, (473739/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,8, true⟩, [56, 78, 80, 42, 45, 67, 65], ⟨78, false, (548743/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [57, 79, 81, 43, 5, 47, 35], ⟨267, true, (74969/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,8, true⟩, [58, 80, 82, 44, 90, 62, 60], ⟨278, false, (30737/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [59, 81, 83, 45, 84, 26], ⟨157, true, (225983/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,6, false⟩, [60, 82, 84, 46, 19, 17], ⟨567, true, (79051/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 1, 82, 83, 100, 99, 36], ⟨37, true, (431317/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, false⟩, [60, 2, 83, 84, 36, 44], ⟨47, true, (62651/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,5, false⟩, [61, 3, 84, 85, 75, 44], ⟨57, false, (60601/200000)⟩⟩]
def state8 : List Endpoint := [⟨57, false, (60601/200000)⟩, ⟨47, true, (62651/500000)⟩, ⟨37, true, (431317/1000000)⟩, ⟨567, true, (79051/500000)⟩, ⟨157, true, (225983/1000000)⟩, ⟨278, false, (30737/62500)⟩, ⟨267, true, (74969/500000)⟩, ⟨78, false, (548743/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨57, false, (60601/200000)⟩, ⟨47, true, (62651/500000)⟩, ⟨37, true, (431317/1000000)⟩, ⟨567, true, (79051/500000)⟩, ⟨157, true, (225983/1000000)⟩, ⟨278, false, (30737/62500)⟩, ⟨267, true, (74969/500000)⟩, ⟨78, false, (548743/1000000)⟩, ⟨57, true, (235769/1000000)⟩, ⟨47, false, (48803/250000)⟩, ⟨368, true, (115833/1000000)⟩, ⟨467, true, (61113/500000)⟩, ⟨236, true, (134997/1000000)⟩, ⟨168, false, (135321/500000)⟩, ⟨568, false, (533567/1000000)⟩, ⟨469, false, (473739/1000000)⟩, ⟨456, false, (416919/1000000)⟩, ⟨356, false, (236393/500000)⟩, ⟨56, true, (82863/500000)⟩, ⟨36, true, (11729/125000)⟩, ⟨168, true, (21779/200000)⟩, ⟨456, true, (95957/250000)⟩, ⟨156, true, (227883/1000000)⟩, ⟨169, true, (74061/500000)⟩, ⟨135, false, (644553/1000000)⟩, ⟨134, false, (599027/1000000)⟩, ⟨248, true, (184043/1000000)⟩, ⟨459, true, (23267/250000)⟩, ⟨358, true, (82419/500000)⟩, ⟨458, true, (97791/1000000)⟩, ⟨345, true, (355447/1000000)⟩, ⟨48, true, (13249/31250)⟩, ⟨568, true, (324213/1000000)⟩, ⟨468, true, (14873/62500)⟩, ⟨256, true, (28431/200000)⟩, ⟨15, true, (62717/500000)⟩, ⟨359, true, (115571/500000)⟩, ⟨138, true, (41907/250000)⟩, ⟨38, true, (56119/500000)⟩, ⟨26, true, (99191/1000000)⟩, ⟨157, false, (68469/250000)⟩, ⟨468, false, (376661/1000000)⟩, ⟨149, false, (12943801957/31250000000)⟩, ⟨145, false, (114968874201/250000000000)⟩, ⟨358, false, (15639935539/40000000000)⟩, ⟨345, false, (2034355643/5000000000)⟩, ⟨128, false, (147362433547/200000000000)⟩, ⟨245, false, (38074234793/62500000000)⟩, ⟨234, false, (56806153421/125000000000)⟩, ⟨58, false, (205298417243/250000000000)⟩, ⟨49, false, (596123575403/1000000000000)⟩, ⟨45, false, (275690213107/500000000000)⟩, ⟨29, false, (93160710893/200000000000)⟩, ⟨24, false, (578917563737/1000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (11753866287/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (259325378459/1000000000000)⟩, ⟨134, true, (135031125799/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (306333568043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (455461353611/1000000000000)⟩, ⟨28, true, (211791151653/1000000000000)⟩, ⟨24, true, (77665996067/200000000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 37, 40, 41, 42, 45, 47, 52, 53, 56, 57, 58, 60, 62, 63, 64, 65, 69, 71, 73, 74, 76, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 103, 104, 105] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 4, 56, 57, 71, 18, 70], ⟨67, true, (107707/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [44, 5, 57, 58, 31, 64], ⟨347, true, (18111/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [45, 6, 58, 59, 63, 30, 39], ⟨378, true, (122619/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [46, 7, 59, 60, 36, 35, 23], ⟨678, true, (26983/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,1, false⟩, [20, 7, 15, 61, 29, 28, 62], ⟨137, false, (462767/1000000)⟩⟩, ⟨.polynomial 43, [44, 4, 11], ⟨27, true, (89209/250000)⟩⟩, ⟨.polynomial 44, [25, 76, 64], ⟨13, true, (34979/125000)⟩⟩, ⟨.polynomial 45, [8, 15, 64], ⟨45, true, (454071/1000000)⟩⟩]
def state9 : List Endpoint := [⟨45, true, (454071/1000000)⟩, ⟨13, true, (34979/125000)⟩, ⟨27, true, (89209/250000)⟩, ⟨137, false, (462767/1000000)⟩, ⟨678, true, (26983/125000)⟩, ⟨378, true, (122619/1000000)⟩, ⟨347, true, (18111/100000)⟩, ⟨67, true, (107707/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 46, [78, 76, 28], ⟨18, true, (58979/200000)⟩⟩, ⟨.polynomial 47, [8, 77, 5], ⟨78, true, (416571/1000000)⟩⟩, ⟨.polynomial 48, [22, 75, 68], ⟨123, true, (320997/1000000)⟩⟩, ⟨.polynomial 49, [45, 76, 33], ⟨125, true, (231519/500000)⟩⟩, ⟨.polynomial 1, [77, 76, 35], ⟨129, true, (167061/500000)⟩⟩, ⟨.polynomial 2, [11, 72, 70], ⟨345, true, (36711/100000)⟩⟩, ⟨.polynomial 3, [71, 70, 18], ⟨145, true, (411983/1000000)⟩⟩, ⟨.polynomial 50, [9, 83, 88, 14, 22], ⟨26, true, (51023/500000)⟩⟩]
def state10 : List Endpoint := [⟨26, true, (51023/500000)⟩, ⟨145, true, (411983/1000000)⟩, ⟨345, true, (36711/100000)⟩, ⟨129, true, (167061/500000)⟩, ⟨125, true, (231519/500000)⟩, ⟨123, true, (320997/1000000)⟩, ⟨78, true, (416571/1000000)⟩, ⟨18, true, (58979/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 51, [18, 84, 54, 15, 23], ⟨36, true, (11891/125000)⟩⟩, ⟨.polynomial 52, [9, 8, 48, 52, 66], ⟨14, true, (113909/500000)⟩⟩, ⟨.polynomial 53, [7, 44, 85, 84, 64], ⟨234, true, (15751/100000)⟩⟩, ⟨.polynomial 54, [91, 79, 12, 5, 44], ⟨35, true, (618337/1000000)⟩⟩, ⟨.polynomial 55, [1, 80, 9, 6, 45], ⟨235, true, (281/800)⟩⟩, ⟨.polynomial 56, [0, 82, 88, 7, 65], ⟨234, true, (170863/1000000)⟩⟩, ⟨.polynomial 9, [11, 83, 89, 85, 70], ⟨138, true, (88111/500000)⟩⟩, ⟨.polynomial 57, [9, 81, 85, 83, 48], ⟨356, true, (311413/1000000)⟩⟩]
def state11 : List Endpoint := [⟨356, true, (311413/1000000)⟩, ⟨138, true, (88111/500000)⟩, ⟨234, true, (170863/1000000)⟩, ⟨235, true, (281/800)⟩, ⟨35, true, (618337/1000000)⟩, ⟨234, true, (15751/100000)⟩, ⟨14, true, (113909/500000)⟩, ⟨36, true, (11891/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨356, true, (311413/1000000)⟩, ⟨138, true, (88111/500000)⟩, ⟨234, true, (170863/1000000)⟩, ⟨235, true, (281/800)⟩, ⟨35, true, (618337/1000000)⟩, ⟨14, true, (113909/500000)⟩, ⟨36, true, (11891/125000)⟩, ⟨26, true, (51023/500000)⟩, ⟨145, true, (411983/1000000)⟩, ⟨345, true, (36711/100000)⟩, ⟨129, true, (167061/500000)⟩, ⟨125, true, (231519/500000)⟩, ⟨123, true, (320997/1000000)⟩, ⟨78, true, (416571/1000000)⟩, ⟨18, true, (58979/200000)⟩, ⟨13, true, (34979/125000)⟩, ⟨137, false, (462767/1000000)⟩, ⟨378, true, (122619/1000000)⟩, ⟨57, false, (60601/200000)⟩, ⟨278, false, (30737/62500)⟩, ⟨47, false, (48803/250000)⟩, ⟨368, true, (115833/1000000)⟩, ⟨236, true, (134997/1000000)⟩, ⟨168, false, (135321/500000)⟩, ⟨568, false, (533567/1000000)⟩, ⟨469, false, (473739/1000000)⟩, ⟨456, false, (416919/1000000)⟩, ⟨356, false, (236393/500000)⟩, ⟨456, true, (95957/250000)⟩, ⟨156, true, (227883/1000000)⟩, ⟨135, false, (644553/1000000)⟩, ⟨134, false, (599027/1000000)⟩, ⟨459, true, (23267/250000)⟩, ⟨458, true, (97791/1000000)⟩, ⟨48, true, (13249/31250)⟩, ⟨15, true, (62717/500000)⟩, ⟨359, true, (115571/500000)⟩, ⟨157, false, (68469/250000)⟩, ⟨468, false, (376661/1000000)⟩, ⟨149, false, (12943801957/31250000000)⟩, ⟨145, false, (114968874201/250000000000)⟩, ⟨345, false, (2034355643/5000000000)⟩, ⟨245, false, (38074234793/62500000000)⟩, ⟨58, false, (205298417243/250000000000)⟩, ⟨49, false, (596123575403/1000000000000)⟩, ⟨45, false, (275690213107/500000000000)⟩, ⟨29, false, (93160710893/200000000000)⟩, ⟨24, false, (578917563737/1000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (11753866287/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (135031125799/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (306333568043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (455461353611/1000000000000)⟩, ⟨28, true, (211791151653/1000000000000)⟩, ⟨24, true, (77665996067/200000000000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 24, 29, 33, 34, 36, 37, 38, 39, 40, 41, 45, 46, 48, 49, 51, 53, 55, 59, 60, 64, 65, 66, 67, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [9, 1, 55, 54, 31], ⟨358, true, (49809/250000)⟩⟩, ⟨.polynomial 59, [55, 22, 0, 53, 28], ⟨138, true, (22897/125000)⟩⟩, ⟨.polynomial 60, [47, 33, 66, 10, 11], ⟨14, false, (15543/40000)⟩⟩, ⟨.polynomial 61, [8, 36, 37, 11, 48], ⟨148, true, (357187/1000000)⟩⟩, ⟨.polynomial 62, [6, 12, 63, 13, 35], ⟨245, true, (24649/50000)⟩⟩, ⟨.polynomial 63, [7, 1, 64, 60, 36], ⟨248, true, (196999/1000000)⟩⟩, ⟨.polynomial 11, [15, 56, 62, 57, 46], ⟨347, true, (45867/250000)⟩⟩, ⟨.polynomial 64, [11, 15, 42, 16, 37], ⟨45, true, (116667/250000)⟩⟩]
def state12 : List Endpoint := [⟨45, true, (116667/250000)⟩, ⟨347, true, (45867/250000)⟩, ⟨248, true, (196999/1000000)⟩, ⟨245, true, (24649/50000)⟩, ⟨148, true, (357187/1000000)⟩, ⟨14, false, (15543/40000)⟩, ⟨138, true, (22897/125000)⟩, ⟨358, true, (49809/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [53, 38, 43, 17, 16], ⟨35, false, (750871/1000000)⟩⟩, ⟨.polynomial 65, [13, 58, 44, 45, 39], ⟨59, true, (134199/1000000)⟩⟩, ⟨.polynomial 66, [52, 40, 13, 18, 19], ⟨125, false, (675397/1000000)⟩⟩, ⟨.polynomial 67, [14, 62, 6, 64, 52], ⟨257, true, (24121/125000)⟩⟩, ⟨.polynomial 68, [23, 60, 0, 61, 49], ⟨259, true, (222759/1000000)⟩⟩, ⟨.polynomial 14, [67, 64, 66, 21, 54], ⟨157, true, (228499/1000000)⟩⟩, ⟨.polynomial 16, [29, 22, 49, 70, 44], ⟨14, true, (283973/1000000)⟩⟩, ⟨.polynomial 69, [0, 64, 77, 23, 54], ⟨15, true, (156261/1000000)⟩⟩]
def state13 : List Endpoint := [⟨15, true, (156261/1000000)⟩, ⟨14, true, (283973/1000000)⟩, ⟨157, true, (228499/1000000)⟩, ⟨259, true, (222759/1000000)⟩, ⟨257, true, (24121/125000)⟩, ⟨125, false, (675397/1000000)⟩, ⟨59, true, (134199/1000000)⟩, ⟨35, false, (750871/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [28, 65, 26, 70, 5], ⟨139, true, (167467/500000)⟩⟩, ⟨.polynomial 19, [76, 66, 27, 25, 56], ⟨125, true, (469893/1000000)⟩⟩, ⟨.polynomial 71, [74, 47, 70, 26, 48], ⟨146, true, (50081/200000)⟩⟩, ⟨.polynomial 72, [73, 15, 17, 27, 50], ⟨158, true, (59551/125000)⟩⟩, ⟨.polynomial 73, [76, 69, 3, 28, 50], ⟨149, true, (146007/500000)⟩⟩, ⟨.polynomial 74, [73, 1, 19, 50, 51], ⟨168, true, (133501/1000000)⟩⟩, ⟨.polynomial 75, [85, 0, 83, 3, 60], ⟨16, true, (23697/250000)⟩⟩, ⟨.polynomial 76, [88, 40, 36, 83, 42], ⟨38, true, (131581/1000000)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (131581/1000000)⟩, ⟨16, true, (23697/250000)⟩, ⟨168, true, (133501/1000000)⟩, ⟨149, true, (146007/500000)⟩, ⟨158, true, (59551/125000)⟩, ⟨146, true, (50081/200000)⟩, ⟨125, true, (469893/1000000)⟩, ⟨139, true, (167467/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [73, 90, 34, 16, 11, 9, 13], ⟨49, true, (188997/500000)⟩⟩, ⟨.polynomial 20, [83, 0, 82, 10, 35, 88, 72], ⟨169, true, (10001/62500)⟩⟩, ⟨.polynomial 78, [77, 41, 79, 11, 19, 10, 67], ⟨17, true, (49833/250000)⟩⟩, ⟨.polynomial 22, [36, 4, 35, 33, 81, 90, 58], ⟨56, true, (42951/200000)⟩⟩, ⟨.polynomial 79, [14, 91, 78, 0, 79, 5, 68], ⟨67, true, (108807/1000000)⟩⟩, ⟨.polynomial 80, [38, 43, 37, 5, 83, 63, 60], ⟨58, true, (343583/500000)⟩⟩, ⟨.polynomial 81, [39, 91, 58, 6, 30, 64, 73], ⟨346, true, (263853/1000000)⟩⟩, ⟨.polynomial 82, [61, 75, 40, 93, 87, 21, 39], ⟨39, false, (336917/500000)⟩⟩]
def state15 : List Endpoint := [⟨39, false, (336917/500000)⟩, ⟨346, true, (263853/1000000)⟩, ⟨58, true, (343583/500000)⟩, ⟨67, true, (108807/1000000)⟩, ⟨56, true, (42951/200000)⟩, ⟨17, true, (49833/250000)⟩, ⟨169, true, (10001/62500)⟩, ⟨49, true, (188997/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨39, false, (336917/500000)⟩, ⟨346, true, (263853/1000000)⟩, ⟨58, true, (343583/500000)⟩, ⟨67, true, (108807/1000000)⟩, ⟨56, true, (42951/200000)⟩, ⟨17, true, (49833/250000)⟩, ⟨169, true, (10001/62500)⟩, ⟨149, true, (146007/500000)⟩, ⟨125, true, (469893/1000000)⟩, ⟨15, true, (156261/1000000)⟩, ⟨14, true, (283973/1000000)⟩, ⟨157, true, (228499/1000000)⟩, ⟨59, true, (134199/1000000)⟩, ⟨35, false, (750871/1000000)⟩, ⟨347, true, (45867/250000)⟩, ⟨248, true, (196999/1000000)⟩, ⟨14, false, (15543/40000)⟩, ⟨138, true, (22897/125000)⟩, ⟨234, true, (170863/1000000)⟩, ⟨235, true, (281/800)⟩, ⟨35, true, (618337/1000000)⟩, ⟨36, true, (11891/125000)⟩, ⟨26, true, (51023/500000)⟩, ⟨145, true, (411983/1000000)⟩, ⟨345, true, (36711/100000)⟩, ⟨123, true, (320997/1000000)⟩, ⟨137, false, (462767/1000000)⟩, ⟨57, false, (60601/200000)⟩, ⟨47, false, (48803/250000)⟩, ⟨236, true, (134997/1000000)⟩, ⟨168, false, (135321/500000)⟩, ⟨568, false, (533567/1000000)⟩, ⟨469, false, (473739/1000000)⟩, ⟨456, false, (416919/1000000)⟩, ⟨456, true, (95957/250000)⟩, ⟨135, false, (644553/1000000)⟩, ⟨459, true, (23267/250000)⟩, ⟨359, true, (115571/500000)⟩, ⟨149, false, (12943801957/31250000000)⟩, ⟨145, false, (114968874201/250000000000)⟩, ⟨245, false, (38074234793/62500000000)⟩, ⟨45, false, (275690213107/500000000000)⟩, ⟨29, false, (93160710893/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (11753866287/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (135031125799/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (306333568043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (455461353611/1000000000000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 11, 14, 16, 17, 18, 22, 23, 25, 26, 29, 30, 34, 35, 36, 38, 39, 40, 41, 44, 48, 50, 52, 54, 55, 56, 57, 58, 60, 62, 64, 68, 71, 72, 74, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 83, [11, 18, 45, 19, 46, 25, 39], ⟨237, true, (55211/250000)⟩⟩, ⟨.polynomial 84, [21, 53, 38, 23, 13, 30, 1], ⟨256, true, (14723/100000)⟩⟩, ⟨.polynomial 85, [26, 55, 25, 31, 53, 0, 37], ⟨246, true, (262631/1000000)⟩⟩, ⟨.polynomial 24, [26, 55, 47, 0, 39, 56, 41], ⟨256, true, (86183/500000)⟩⟩, ⟨.polynomial 86, [14, 41, 11, 24, 61, 28, 39], ⟨49, true, (21747/50000)⟩⟩, ⟨.polynomial 26, [9, 22, 61, 54, 7, 52, 36], ⟨13, true, (73983/250000)⟩⟩, ⟨.polynomial 87, [13, 27, 63, 7, 1, 53, 22], ⟨369, true, (47747/200000)⟩⟩, ⟨.polynomial 88, [48, 33, 16, 21, 17, 55, 30], ⟨37, false, (485657/1000000)⟩⟩]
def state16 : List Endpoint := [⟨37, false, (485657/1000000)⟩, ⟨369, true, (47747/200000)⟩, ⟨13, true, (73983/250000)⟩, ⟨49, true, (21747/50000)⟩, ⟨256, true, (86183/500000)⟩, ⟨246, true, (262631/1000000)⟩, ⟨256, true, (14723/100000)⟩, ⟨237, true, (55211/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [31, 7, 16, 22, 62, 56, 34], ⟨245, true, (253013/500000)⟩⟩, ⟨.polynomial 90, [43, 8, 5, 23, 6, 57, 49], ⟨367, true, (231151/1000000)⟩⟩, ⟨.polynomial 91, [57, 1, 63, 34, 39, 33, 43], ⟨123, true, (82041/250000)⟩⟩, ⟨.polynomial 92, [59, 18, 54, 62, 48, 56, 50], ⟨379, true, (8601/40000)⟩⟩, ⟨.polynomial 93, [61, 70, 21, 13, 6, 46, 25], ⟨146, true, (69743/250000)⟩⟩, ⟨.polynomial 27, [33, 58, 22, 27, 7, 59, 48], ⟨47, true, (88197/500000)⟩⟩, ⟨.polynomial 27, [49, 42, 34, 59, 8, 60, 28], ⟨15, false, (222369/1000000)⟩⟩, ⟨.polynomial 94, [36, 26, 5, 24, 18, 64, 7], ⟨156, true, (250797/1000000)⟩⟩]
def state17 : List Endpoint := [⟨156, true, (250797/1000000)⟩, ⟨15, false, (222369/1000000)⟩, ⟨47, true, (88197/500000)⟩, ⟨146, true, (69743/250000)⟩, ⟨379, true, (8601/40000)⟩, ⟨123, true, (82041/250000)⟩, ⟨367, true, (231151/1000000)⟩, ⟨245, true, (253013/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 95, [6, 60, 4, 0, 9, 27, 51], ⟨679, true, (201651/1000000)⟩⟩, ⟨.polynomial 96, [67, 70, 32, 64, 72, 4, 47], ⟨234, true, (97757/500000)⟩⟩, ⟨.polynomial 97, [59, 44, 77, 29, 38, 63, 42], ⟨17, false, (127459/500000)⟩⟩, ⟨.polynomial 97, [78, 30, 43, 24, 39, 64, 60], ⟨137, true, (425757/1000000)⟩⟩, ⟨.polynomial 98, [60, 46, 2, 31, 39, 65, 44], ⟨127, false, (8707/15625)⟩⟩, ⟨.polynomial 99, [10, 4, 1, 73, 20, 27, 0], ⟨369, true, (31653/125000)⟩⟩, ⟨.polynomial 100, [57, 54, 46, 28, 45, 0, 73], ⟨569, false, (131713/500000)⟩⟩, ⟨.polynomial 101, [17, 8, 72], ⟨35, true, (82657/125000)⟩⟩]
def state18 : List Endpoint := [⟨35, true, (82657/125000)⟩, ⟨569, false, (131713/500000)⟩, ⟨369, true, (31653/125000)⟩, ⟨127, false, (8707/15625)⟩, ⟨137, true, (425757/1000000)⟩, ⟨17, false, (127459/500000)⟩, ⟨234, true, (97757/500000)⟩, ⟨679, true, (201651/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨35, true, (82657/125000)⟩, ⟨569, false, (131713/500000)⟩, ⟨137, true, (425757/1000000)⟩, ⟨17, false, (127459/500000)⟩, ⟨47, true, (88197/500000)⟩, ⟨37, false, (485657/1000000)⟩, ⟨13, true, (73983/250000)⟩, ⟨56, true, (42951/200000)⟩, ⟨157, true, (228499/1000000)⟩, ⟨347, true, (45867/250000)⟩, ⟨235, true, (281/800)⟩, ⟨36, true, (11891/125000)⟩, ⟨26, true, (51023/500000)⟩, ⟨57, false, (60601/200000)⟩, ⟨456, false, (416919/1000000)⟩, ⟨359, true, (115571/500000)⟩, ⟨45, false, (275690213107/500000000000)⟩, ⟨29, false, (93160710893/200000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (11753866287/20000000000)⟩, ⟨269, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 4, 5, 10, 16, 18, 28, 35, 38, 43, 45, 46, 51, 57, 61, 65, 66, 69, 70, 71, 72, 73, 76] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 102, [5, 13, 21], ⟨35, false, (347831/500000)⟩⟩, ⟨.polynomial 102, [1, 6, 22], ⟨57, true, (268599/1000000)⟩⟩, ⟨.polynomial 103, [7, 5, 4], ⟨13, false, (157409/500000)⟩⟩, ⟨.polynomial 103, [9, 8, 5], ⟨17, true, (3688/15625)⟩⟩, ⟨.polynomial 103, [10, 9, 7], ⟨137, false, (444643/1000000)⟩⟩, ⟨.polynomial 29, [9, 3, 24], ⟨45, true, (537993/1000000)⟩⟩, ⟨.polynomial 29, [22, 10, 25], ⟨57, false, (281987/1000000)⟩⟩, ⟨.polynomial 104, [0, 3, 15], ⟨15, true, (11409/62500)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (11409/62500)⟩, ⟨57, false, (281987/1000000)⟩, ⟨45, true, (537993/1000000)⟩, ⟨137, false, (444643/1000000)⟩, ⟨17, true, (3688/15625)⟩, ⟨13, false, (157409/500000)⟩, ⟨57, true, (268599/1000000)⟩, ⟨35, false, (347831/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 35, [17, 29, 27], ⟨345, true, (92367/250000)⟩⟩, ⟨.polynomial 105, [31, 30, 4], ⟨157, true, (4721/20000)⟩⟩, ⟨.polynomial 36, [29, 28, 0], ⟨145, true, (8441/20000)⟩⟩, ⟨.polynomial 106, [18, 12], ⟨69, true, (79727/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [29, 35, 0, 24, 12, 22, 27], ⟨356, true, (358131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [12, 0, 20, 24, 19, 5], ⟨16, true, (116317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [11, 34, 0, 25, 8, 5, 3], ⟨456, true, (21757/50000)⟩⟩]
def state20 : List Endpoint := [⟨456, true, (21757/50000)⟩, ⟨16, true, (116317/1000000)⟩, ⟨356, true, (358131/1000000)⟩, ⟨69, true, (79727/500000)⟩, ⟨145, true, (8441/20000)⟩, ⟨157, true, (4721/20000)⟩, ⟨345, true, (92367/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  exact false_of_endpoints (index := areaIndex (4,5,6))
    (l := 0) (u := 29) (low := (21757/50000)) (high := (416919/1000000))
    hstate20 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmpmmmm
