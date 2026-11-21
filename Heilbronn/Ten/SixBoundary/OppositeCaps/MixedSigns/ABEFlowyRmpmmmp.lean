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

/-! The scalar contradiction of the AB/EF route Rmpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmpmmmp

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,8,5) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht18 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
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

def seeds : List Endpoint := [⟨569, false, (348490452801/1000000000000)⟩, ⟨158, false, (384558917691/500000000000)⟩, ⟨145, false, (114968874201/250000000000)⟩, ⟨139, false, (32129185579/50000000000)⟩, ⟨135, false, (417357/500000)⟩, ⟨129, false, (52088085133/100000000000)⟩, ⟨258, false, (753402968001/1000000000000)⟩, ⟨125, false, (75721883547/100000000000)⟩, ⟨248, false, (91053741647/200000000000)⟩, ⟨245, false, (38074234793/62500000000)⟩, ⟨123, false, (266836135711/500000000000)⟩, ⟨235, false, (643849/1000000)⟩, ⟨234, false, (56806153421/125000000000)⟩, ⟨89, false, (23741256601/31250000000)⟩, ⟨58, false, (205298417243/250000000000)⟩, ⟨56, false, (309047029869/1000000000000)⟩, ⟨48, false, (562661/1000000)⟩, ⟨45, false, (275690213107/500000000000)⟩, ⟨39, false, (73241819503/100000000000)⟩, ⟨13, false, (196203281913/500000000000)⟩, ⟨35, false, (417357/500000)⟩, ⟨34, false, (335948317741/500000000000)⟩, ⟨29, false, (93160710893/200000000000)⟩, ⟨25, false, (121703307387/200000000000)⟩, ⟨24, false, (578917563737/1000000000000)⟩, ⟨169, true, (97453777243/1000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (11753866287/20000000000)⟩, ⟨349, true, (147415278003/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (135031125799/250000000000)⟩, ⟨345, true, (82643/500000)⟩, ⟨289, true, (335012774231/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (78560724237/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (226583843673/500000000000)⟩, ⟨124, true, (306333568043/500000000000)⟩, ⟨245, true, (7462609783/25000000000)⟩, ⟨239, true, (10882586763/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (92610856569/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (17770328763/62500000000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (34663/200000)⟩, ⟨45, true, (164051682259/500000000000)⟩, ⟨39, true, (15748978647/40000000000)⟩, ⟨38, true, (112039595133/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (455461353611/1000000000000)⟩, ⟨28, true, (211791151653/1000000000000)⟩, ⟨25, true, (330522649861/1000000000000)⟩, ⟨24, true, (77665996067/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (348490452801/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((348490452801/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (384558917691/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((384558917691/500000000000))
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
    cap_seed hs (3,5,1) true (417357/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((417357/500000))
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
    cap_seed hs (2,3,5) true (643849/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((643849/1000000))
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
    cap_seed hs (0,8,9) true (23741256601/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((23741256601/31250000000))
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
    cap_seed hs (0,5,6) false (309047029869/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((309047029869/1000000000000))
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
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (11753866287/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-11753866287/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (147415278003/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-147415278003/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (135031125799/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-135031125799/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (82643/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-82643/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (335012774231/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-335012774231/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (78560724237/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-78560724237/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (226583843673/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-226583843673/500000000000))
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
    floor_seed hs (2,3,9) true (10882586763/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-10882586763/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (92610856569/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-92610856569/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (17770328763/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-17770328763/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (34663/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-34663/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (164051682259/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-164051682259/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (15748978647/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-15748978647/40000000000))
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
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,2,5) true (330522649861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-330522649861/1000000000000))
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
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(1,[34, 56]), (-1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,4,6,8,9⟩
def clause : Clause := [[(-1,[46, 89]), (1,[48, 69]), (-1,[49, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(-1,[125, 579]), (-1,[257, 159]), (1,[259, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 5 2 6 8 9
def clause : Clause := [[(-1,[268, 59]), (1,[689, 25]), (-1,[289, 56]), (-1,[269, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (6,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨0,2,6,7,8⟩
def clause : Clause := [[(1,[26, 78]), (-1,[27, 68]), (-1,[28, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(1,[16, 78]), (-1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (-1,[68, 79]), (1,[69, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨2,3,5,1,9⟩
def clause : Clause := [[(-1,[235, 129]), (-1,[123, 259]), (1,[239, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(1,[57, 678]), (-1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 7 3 1 6 8
def clause : Clause := [[(-1,[136, 78]), (1,[168, 37]), (-1,[368, 17]), (-1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(-1,[67, 138]), (1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(1,[36, 678]), (-1,[67, 368]), (-1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(1,[56, 678]), (-1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(1,[356, 168]), (-1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(1,[37, 678]), (-1,[67, 378]), (-1,[78, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,0,1,6,8⟩
def clause : Clause := [[(-1,[17, 678]), (-1,[67, 178]), (1,[78, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,3,4,6,8⟩
def clause : Clause := [[(1,[347, 678]), (-1,[367, 478]), (-1,[378, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,4,5,6,8⟩
def clause : Clause := [[(1,[457, 678]), (-1,[467, 578]), (-1,[478, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,5,1,6,8⟩
def clause : Clause := [[(1,[157, 678]), (-1,[567, 178]), (-1,[578, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨8,0,4,5,6⟩
def clause : Clause := [[(-1,[48, 568]), (1,[58, 468]), (-1,[68, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨8,0,4,1,7⟩
def clause : Clause := [[(-1,[48, 178]), (-1,[18, 478]), (1,[78, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(1,[18, 678]), (-1,[68, 178]), (-1,[78, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨8,3,1,6,7⟩
def clause : Clause := [[(1,[138, 678]), (-1,[368, 178]), (-1,[378, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(-1,[567, 48]), (1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 0 5 1 6 7 8
def clause : Clause := [[(1,[167, 58]), (-1,[678, 15]), (-1,[178, 56]), (-1,[168, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 0 1 5 6 7 8
def clause : Clause := [[(-1,[567, 18]), (-1,[678, 15]), (-1,[578, 16]), (1,[568, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 0 6 4 5 1 7
def clause : Clause := [[(1,[145, 67]), (-1,[157, 46]), (-1,[147, 56]), (-1,[457, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 7 4 5 6 8
def clause : Clause := [[(1,[456, 78]), (-1,[568, 47]), (-1,[468, 57]), (-1,[458, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 0 8 3 4 5 7
def clause : Clause := [[(-1,[345, 78]), (-1,[457, 38]), (-1,[357, 48]), (1,[347, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 3 4 1 6 7 8
def clause : Clause := [[(-1,[167, 348]), (1,[678, 134]), (-1,[178, 346]), (-1,[168, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 3 5 1 6 7 8
def clause : Clause := [[(-1,[167, 358]), (1,[678, 135]), (-1,[178, 356]), (-1,[168, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 3 6 4 5 1 7
def clause : Clause := [[(1,[145, 367]), (-1,[157, 346]), (-1,[147, 356]), (-1,[457, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 4 5 0 3 6 7
def clause : Clause := [[(-1,[36, 457]), (-1,[367, 45]), (-1,[67, 345]), (1,[37, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 62, 37], ⟨36, false, (206407/1000000)⟩⟩, ⟨.polynomial 1, [17, 67, 59], ⟨468, false, (376661/1000000)⟩⟩, ⟨.polynomial 2, [51, 48, 27], ⟨129, true, (283453/1000000)⟩⟩, ⟨.polynomial 3, [5, 37, 34], ⟨157, false, (68469/250000)⟩⟩, ⟨.polynomial 4, [81, 62, 79, 70, 20], ⟨26, true, (99191/1000000)⟩⟩, ⟨.polynomial 5, [78, 71, 76, 73, 26], ⟨56, true, (141473/1000000)⟩⟩, ⟨.polynomial 6, [79, 66, 78, 69, 24], ⟨15, true, (30887/250000)⟩⟩, ⟨.polynomial 7, [80, 65, 77, 1, 21], ⟨36, true, (97897/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (97897/1000000)⟩, ⟨15, true, (30887/250000)⟩, ⟨56, true, (141473/1000000)⟩, ⟨26, true, (99191/1000000)⟩, ⟨157, false, (68469/250000)⟩, ⟨129, true, (283453/1000000)⟩, ⟨468, false, (376661/1000000)⟩, ⟨36, false, (206407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 66, 74, 72, 23], ⟨48, true, (38447/125000)⟩⟩, ⟨.polynomial 8, [77, 67, 75, 73, 25], ⟨56, true, (168939/1000000)⟩⟩, ⟨.polynomial 9, [76, 67, 75, 68, 26], ⟨69, true, (1691/15625)⟩⟩, ⟨.polynomial 10, [89, 49, 84, 66, 22], ⟨38, true, (113677/1000000)⟩⟩, ⟨.polynomial 11, [85, 54, 0, 56, 33], ⟨358, true, (124023/1000000)⟩⟩, ⟨.polynomial 12, [86, 50, 5, 53, 32], ⟨356, true, (155547/500000)⟩⟩, ⟨.polynomial 13, [70, 56, 69, 57, 26], ⟨138, true, (41907/250000)⟩⟩, ⟨.polynomial 14, [70, 56, 69, 57, 27], ⟨389, true, (26219/250000)⟩⟩]
def state1 : List Endpoint := [⟨389, true, (26219/250000)⟩, ⟨138, true, (41907/250000)⟩, ⟨356, true, (155547/500000)⟩, ⟨358, true, (124023/1000000)⟩, ⟨38, true, (113677/1000000)⟩, ⟨69, true, (1691/15625)⟩, ⟨56, true, (168939/1000000)⟩, ⟨48, true, (38447/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [69, 47, 68, 50, 18], ⟨247, true, (23033/125000)⟩⟩, ⟨.polynomial 16, [61, 48, 60, 51, 19], ⟨347, true, (71327/500000)⟩⟩, ⟨.polynomial 17, [94, 57, 91, 68, 29], ⟨57, true, (29597/200000)⟩⟩, ⟨.polynomial 18, [92, 51, 82, 63, 36], ⟨359, true, (144933/1000000)⟩⟩, ⟨.polynomial 19, [93, 49, 13, 0, 24], ⟨59, true, (49387/500000)⟩⟩, ⟨.polynomial 20, [85, 53, 0, 54, 38], ⟨589, true, (26743/200000)⟩⟩, ⟨.polynomial 21, [15, 0, 86, 51, 23], ⟨59, true, (26349/250000)⟩⟩, ⟨.polynomial 22, [74, 62, 73, 63, 19], ⟨235, true, (88361/250000)⟩⟩]
def state2 : List Endpoint := [⟨235, true, (88361/250000)⟩, ⟨59, true, (26349/250000)⟩, ⟨589, true, (26743/200000)⟩, ⟨59, true, (49387/500000)⟩, ⟨359, true, (144933/1000000)⟩, ⟨57, true, (29597/200000)⟩, ⟨347, true, (71327/500000)⟩, ⟨247, true, (23033/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [75, 63, 74, 64, 35], ⟨157, true, (30069/200000)⟩⟩, ⟨.polynomial 23, [76, 51, 75, 54, 21], ⟨259, true, (92731/500000)⟩⟩, ⟨.polynomial 24, [70, 55, 66, 58, 28], ⟨359, true, (152273/1000000)⟩⟩, ⟨.polynomial 25, [99, 56, 87, 67, 30], ⟨15, true, (62717/500000)⟩⟩, ⟨.polynomial 26, [80, 65, 77, 71, 38], ⟨146, true, (20089/100000)⟩⟩, ⟨.polynomial 27, [81, 58, 26, 64, 36], ⟨149, true, (35937/200000)⟩⟩, ⟨.polynomial 28, [105, 17, 94, 85, 36], ⟨38, true, (120531/1000000)⟩⟩, ⟨.polynomial 29, [0, 64, 95, 73, 47], ⟨358, true, (13463/100000)⟩⟩]
def state3 : List Endpoint := [⟨358, true, (13463/100000)⟩, ⟨38, true, (120531/1000000)⟩, ⟨149, true, (35937/200000)⟩, ⟨146, true, (20089/100000)⟩, ⟨15, true, (62717/500000)⟩, ⟨359, true, (152273/1000000)⟩, ⟨259, true, (92731/500000)⟩, ⟨157, true, (30069/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [81, 97, 78, 99, 29, 98, 56], ⟨169, true, (29763/250000)⟩⟩, ⟨.polynomial 31, [80, 10, 78, 23, 79, 97, 56], ⟨689, true, (45257/200000)⟩⟩, ⟨.polynomial 32, [71, 98, 70, 6, 19, 24, 54], ⟨168, true, (15653/125000)⟩⟩, ⟨.polynomial 33, [62, 110, 81, 99, 9, 93, 48], ⟨256, true, (8349/62500)⟩⟩, ⟨.polynomial 34, [102, 21, 94, 79, 27, 73, 55], ⟨468, true, (240631/1000000)⟩⟩, ⟨.polynomial 34, [35, 56, 103, 22, 28, 74, 80], ⟨68, false, (191827/1000000)⟩⟩, ⟨.polynomial 35, [28, 23, 96, 78, 102, 75, 57], ⟨568, true, (375927/1000000)⟩⟩, ⟨.polynomial 36, [15, 70, 78, 91, 89, 82, 41], ⟨237, true, (304603/1000000)⟩⟩]
def state4 : List Endpoint := [⟨237, true, (304603/1000000)⟩, ⟨568, true, (375927/1000000)⟩, ⟨68, false, (191827/1000000)⟩, ⟨468, true, (240631/1000000)⟩, ⟨256, true, (8349/62500)⟩, ⟨168, true, (15653/125000)⟩, ⟨689, true, (45257/200000)⟩, ⟨169, true, (29763/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨237, true, (304603/1000000)⟩, ⟨568, true, (375927/1000000)⟩, ⟨68, false, (191827/1000000)⟩, ⟨468, true, (240631/1000000)⟩, ⟨256, true, (8349/62500)⟩, ⟨168, true, (15653/125000)⟩, ⟨689, true, (45257/200000)⟩, ⟨169, true, (29763/250000)⟩, ⟨358, true, (13463/100000)⟩, ⟨38, true, (120531/1000000)⟩, ⟨149, true, (35937/200000)⟩, ⟨146, true, (20089/100000)⟩, ⟨15, true, (62717/500000)⟩, ⟨359, true, (152273/1000000)⟩, ⟨259, true, (92731/500000)⟩, ⟨157, true, (30069/200000)⟩, ⟨59, true, (26349/250000)⟩, ⟨57, true, (29597/200000)⟩, ⟨347, true, (71327/500000)⟩, ⟨247, true, (23033/125000)⟩, ⟨389, true, (26219/250000)⟩, ⟨138, true, (41907/250000)⟩, ⟨356, true, (155547/500000)⟩, ⟨69, true, (1691/15625)⟩, ⟨56, true, (168939/1000000)⟩, ⟨36, true, (97897/1000000)⟩, ⟨26, true, (99191/1000000)⟩, ⟨36, false, (206407/1000000)⟩, ⟨569, false, (348490452801/1000000000000)⟩, ⟨158, false, (384558917691/500000000000)⟩, ⟨145, false, (114968874201/250000000000)⟩, ⟨129, false, (52088085133/100000000000)⟩, ⟨125, false, (75721883547/100000000000)⟩, ⟨248, false, (91053741647/200000000000)⟩, ⟨245, false, (38074234793/62500000000)⟩, ⟨123, false, (266836135711/500000000000)⟩, ⟨235, false, (643849/1000000)⟩, ⟨234, false, (56806153421/125000000000)⟩, ⟨89, false, (23741256601/31250000000)⟩, ⟨58, false, (205298417243/250000000000)⟩, ⟨48, false, (562661/1000000)⟩, ⟨45, false, (275690213107/500000000000)⟩, ⟨39, false, (73241819503/100000000000)⟩, ⟨13, false, (196203281913/500000000000)⟩, ⟨35, false, (417357/500000)⟩, ⟨34, false, (335948317741/500000000000)⟩, ⟨29, false, (93160710893/200000000000)⟩, ⟨25, false, (121703307387/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (11753866287/20000000000)⟩, ⟨349, true, (147415278003/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (135031125799/250000000000)⟩, ⟨345, true, (82643/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (306333568043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (17770328763/62500000000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (15748978647/40000000000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (455461353611/1000000000000)⟩, ⟨28, true, (211791151653/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 21, 22, 23, 24, 25, 26, 29, 30, 32, 35, 39, 40, 41, 42, 45, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 66, 68, 69, 70, 71, 72, 73, 74, 77, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 92, 95, 98, 99, 100, 101, 102, 104, 105, 106, 109, 113, 114, 115, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [66, 10, 48, 67, 14, 52, 30], ⟨279, true, (98871/500000)⟩⟩, ⟨.polynomial 38, [23, 53, 50, 62, 58, 12, 31], ⟨367, true, (106383/500000)⟩⟩, ⟨.polynomial 39, [14, 53, 74, 57, 76, 54, 31], ⟨47, true, (6641/50000)⟩⟩, ⟨.polynomial 40, [29, 73, 67], ⟨27, true, (285191/1000000)⟩⟩, ⟨.polynomial 41, [30, 27, 67], ⟨29, true, (60083/200000)⟩⟩, ⟨.polynomial 42, [30, 75, 3], ⟨37, true, (403663/1000000)⟩⟩, ⟨.polynomial 43, [3, 23, 61], ⟨45, true, (74761/200000)⟩⟩, ⟨.polynomial 44, [83, 76, 10], ⟨48, true, (426631/1000000)⟩⟩]
def state5 : List Endpoint := [⟨48, true, (426631/1000000)⟩, ⟨45, true, (74761/200000)⟩, ⟨37, true, (403663/1000000)⟩, ⟨29, true, (60083/200000)⟩, ⟨27, true, (285191/1000000)⟩, ⟨47, true, (6641/50000)⟩, ⟨367, true, (106383/500000)⟩, ⟨279, true, (98871/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [81, 77, 13], ⟨18, true, (38903/125000)⟩⟩, ⟨.polynomial 46, [78, 32, 15], ⟨89, true, (427509/1000000)⟩⟩, ⟨.polynomial 47, [10, 76, 67], ⟨235, true, (490603/1000000)⟩⟩, ⟨.polynomial 48, [30, 77, 66], ⟨245, true, (46283/125000)⟩⟩, ⟨.polynomial 49, [77, 75, 19], ⟨129, true, (76263/250000)⟩⟩, ⟨.polynomial 50, [70, 11, 62], ⟨356, true, (199383/500000)⟩⟩, ⟨.polynomial 51, [69, 66, 29], ⟨145, true, (67269/200000)⟩⟩, ⟨.polynomial 52, [39, 43], ⟨69, true, (111389/1000000)⟩⟩]
def state6 : List Endpoint := [⟨69, true, (111389/1000000)⟩, ⟨145, true, (67269/200000)⟩, ⟨356, true, (199383/500000)⟩, ⟨129, true, (76263/250000)⟩, ⟨245, true, (46283/125000)⟩, ⟨235, true, (490603/1000000)⟩, ⟨89, true, (427509/1000000)⟩, ⟨18, true, (38903/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [5, 50], ⟨234, true, (198453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [64, 21, 41, 43, 88, 4, 67], ⟨169, true, (15187/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,7, false⟩, [64, 81, 2, 44, 14, 17], ⟨267, true, (12381/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [65, 82, 3, 45, 98, 2, 78], ⟨346, true, (270289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [66, 83, 4, 46, 37, 86, 68], ⟨567, true, (51989/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [66, 1, 97, 46, 33, 79, 6], ⟨156, true, (220147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 8, 46, 47, 14, 82, 76], ⟨468, true, (7887/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [67, 80, 40, 17, 15, 83, 77], ⟨478, true, (130171/1000000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (130171/1000000)⟩, ⟨468, true, (7887/31250)⟩, ⟨156, true, (220147/1000000)⟩, ⟨567, true, (51989/500000)⟩, ⟨346, true, (270289/1000000)⟩, ⟨267, true, (12381/125000)⟩, ⟨169, true, (15187/100000)⟩, ⟨234, true, (198453/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [68, 81, 41, 18, 98, 32], ⟨578, true, (10119/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [65, 2, 94, 101, 18, 99], ⟨56, true, (176493/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [66, 3, 95, 102, 101, 16], ⟨69, true, (14707/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [67, 4, 96, 103, 71, 89, 35], ⟨356, false, (509209/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,9, true⟩, [68, 5, 97, 104, 70, 87, 48], ⟨369, false, (106059/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [69, 6, 98, 105, 68, 83], ⟨568, false, (534359/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [69, 31, 99, 4, 108, 39], ⟨36, true, (209/2000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 32, 100, 5, 112, 20, 99], ⟨236, true, (34507/250000)⟩⟩]
def state8 : List Endpoint := [⟨236, true, (34507/250000)⟩, ⟨36, true, (209/2000)⟩, ⟨568, false, (534359/1000000)⟩, ⟨369, false, (106059/250000)⟩, ⟨356, false, (509209/1000000)⟩, ⟨69, true, (14707/125000)⟩, ⟨56, true, (176493/1000000)⟩, ⟨578, true, (10119/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [68, 89, 98, 32, 27, 109, 48], ⟨79, true, (43803/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [68, 89, 98, 1, 52, 51, 85], ⟨467, true, (29389/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [69, 90, 99, 2, 48, 47, 84], ⟨569, true, (119441/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [67, 13, 100, 39, 103, 43, 56], ⟨368, true, (55639/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [67, 18, 99, 101, 19, 97, 95], ⟨346, true, (276663/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [9, 16, 35, 94, 81, 64], ⟨37, false, (274759/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 17, 36, 95, 116, 12], ⟨57, true, (34789/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [11, 18, 37, 96, 48, 78, 41], ⟨78, false, (513953/1000000)⟩⟩]
def state9 : List Endpoint := [⟨78, false, (513953/1000000)⟩, ⟨57, true, (34789/200000)⟩, ⟨37, false, (274759/500000)⟩, ⟨346, true, (276663/1000000)⟩, ⟨368, true, (55639/500000)⟩, ⟨569, true, (119441/1000000)⟩, ⟨467, true, (29389/250000)⟩, ⟨79, true, (43803/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨78, false, (513953/1000000)⟩, ⟨57, true, (34789/200000)⟩, ⟨37, false, (274759/500000)⟩, ⟨346, true, (276663/1000000)⟩, ⟨368, true, (55639/500000)⟩, ⟨569, true, (119441/1000000)⟩, ⟨467, true, (29389/250000)⟩, ⟨79, true, (43803/250000)⟩, ⟨236, true, (34507/250000)⟩, ⟨36, true, (209/2000)⟩, ⟨568, false, (534359/1000000)⟩, ⟨369, false, (106059/250000)⟩, ⟨356, false, (509209/1000000)⟩, ⟨69, true, (14707/125000)⟩, ⟨56, true, (176493/1000000)⟩, ⟨578, true, (10119/100000)⟩, ⟨478, true, (130171/1000000)⟩, ⟨468, true, (7887/31250)⟩, ⟨156, true, (220147/1000000)⟩, ⟨567, true, (51989/500000)⟩, ⟨267, true, (12381/125000)⟩, ⟨169, true, (15187/100000)⟩, ⟨356, true, (199383/500000)⟩, ⟨245, true, (46283/125000)⟩, ⟨235, true, (490603/1000000)⟩, ⟨18, true, (38903/125000)⟩, ⟨48, true, (426631/1000000)⟩, ⟨47, true, (6641/50000)⟩, ⟨367, true, (106383/500000)⟩, ⟨568, true, (375927/1000000)⟩, ⟨168, true, (15653/125000)⟩, ⟨689, true, (45257/200000)⟩, ⟨358, true, (13463/100000)⟩, ⟨15, true, (62717/500000)⟩, ⟨259, true, (92731/500000)⟩, ⟨59, true, (26349/250000)⟩, ⟨347, true, (71327/500000)⟩, ⟨138, true, (41907/250000)⟩, ⟨26, true, (99191/1000000)⟩, ⟨158, false, (384558917691/500000000000)⟩, ⟨145, false, (114968874201/250000000000)⟩, ⟨125, false, (75721883547/100000000000)⟩, ⟨248, false, (91053741647/200000000000)⟩, ⟨123, false, (266836135711/500000000000)⟩, ⟨234, false, (56806153421/125000000000)⟩, ⟨89, false, (23741256601/31250000000)⟩, ⟨58, false, (205298417243/250000000000)⟩, ⟨48, false, (562661/1000000)⟩, ⟨45, false, (275690213107/500000000000)⟩, ⟨39, false, (73241819503/100000000000)⟩, ⟨13, false, (196203281913/500000000000)⟩, ⟨35, false, (417357/500000)⟩, ⟨29, false, (93160710893/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (11753866287/20000000000)⟩, ⟨349, true, (147415278003/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (135031125799/250000000000)⟩, ⟨345, true, (82643/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (306333568043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (211791151653/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 26, 28, 29, 31, 32, 37, 38, 41, 45, 46, 48, 52, 54, 56, 58, 61, 66, 69, 70, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 111, 113, 114, 116, 120, 121] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [12, 19, 28, 60, 12], ⟨367, false, (312231/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [13, 20, 29, 61, 62, 19], ⟨157, true, (16021/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 6,8, true⟩, [14, 21, 30, 62, 6, 12], ⟨678, false, (30493/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 1, 58, 61, 78, 17, 76], ⟨67, true, (27471/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [44, 2, 59, 62, 30, 78, 29], ⟨78, true, (428837/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [45, 3, 60, 63, 28, 74], ⟨247, true, (24847/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [46, 4, 61, 64, 9, 28, 65], ⟨367, true, (109409/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [47, 5, 62, 65, 70, 39, 44], ⟨378, true, (11651/100000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (11651/100000)⟩, ⟨367, true, (109409/500000)⟩, ⟨247, true, (24847/125000)⟩, ⟨78, true, (428837/1000000)⟩, ⟨67, true, (27471/250000)⟩, ⟨678, false, (30493/100000)⟩, ⟨157, true, (16021/100000)⟩, ⟨367, false, (312231/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [48, 6, 63, 66, 25, 37, 38], ⟨678, true, (110111/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [19, 0, 24, 28, 42, 82, 34], ⟨17, true, (148829/1000000)⟩⟩, ⟨.polynomial 54, [6, 29], ⟨35, true, (90089/125000)⟩⟩, ⟨.polynomial 55, [7, 30], ⟨58, true, (90089/125000)⟩⟩, ⟨.polynomial 56, [50, 8, 32], ⟨27, true, (308123/1000000)⟩⟩, ⟨.polynomial 0, [22, 86, 72], ⟨13, true, (581/2000)⟩⟩, ⟨.polynomial 57, [23, 10, 7], ⟨37, true, (216601/500000)⟩⟩, ⟨.polynomial 58, [42, 16, 73], ⟨45, true, (79953/200000)⟩⟩]
def state11 : List Endpoint := [⟨45, true, (79953/200000)⟩, ⟨37, true, (216601/500000)⟩, ⟨13, true, (581/2000)⟩, ⟨27, true, (308123/1000000)⟩, ⟨58, true, (90089/125000)⟩, ⟨35, true, (90089/125000)⟩, ⟨17, true, (148829/1000000)⟩, ⟨678, true, (110111/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [91, 87, 33], ⟨48, true, (27399/62500)⟩⟩, ⟨.polynomial 59, [88, 30, 48], ⟨89, true, (436941/1000000)⟩⟩, ⟨.polynomial 60, [26, 85, 77], ⟨123, true, (81007/250000)⟩⟩, ⟨.polynomial 61, [13, 87, 77], ⟨245, true, (48097/125000)⟩⟩, ⟨.polynomial 2, [87, 86, 41], ⟨129, true, (33787/100000)⟩⟩, ⟨.polynomial 62, [81, 14, 40], ⟨356, true, (103949/250000)⟩⟩, ⟨.polynomial 63, [80, 28, 41], ⟨456, true, (157267/500000)⟩⟩, ⟨.polynomial 64, [10, 94, 99, 19, 23], ⟨26, true, (25259/250000)⟩⟩]
def state12 : List Endpoint := [⟨26, true, (25259/250000)⟩, ⟨456, true, (157267/500000)⟩, ⟨356, true, (103949/250000)⟩, ⟨129, true, (33787/100000)⟩, ⟨245, true, (48097/125000)⟩, ⟨123, true, (81007/250000)⟩, ⟨89, true, (436941/1000000)⟩, ⟨48, true, (27399/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 6, [13, 96, 10, 59, 73], ⟨15, true, (33329/250000)⟩⟩, ⟨.polynomial 65, [26, 96, 13, 21, 25], ⟨56, true, (46391/250000)⟩⟩, ⟨.polynomial 66, [16, 97, 51, 22, 26], ⟨16, true, (9347/100000)⟩⟩, ⟨.polynomial 67, [23, 9, 98, 34, 27], ⟨69, true, (125123/1000000)⟩⟩, ⟨.polynomial 68, [52, 7, 9, 62, 69], ⟨239, true, (298269/1000000)⟩⟩, ⟨.polynomial 13, [10, 92, 99, 93, 73], ⟨138, true, (176843/1000000)⟩⟩, ⟨.polynomial 14, [100, 92, 1, 93, 74], ⟨389, true, (121373/1000000)⟩⟩, ⟨.polynomial 15, [11, 86, 100, 89, 71], ⟨247, true, (201711/1000000)⟩⟩]
def state13 : List Endpoint := [⟨247, true, (201711/1000000)⟩, ⟨389, true, (121373/1000000)⟩, ⟨138, true, (176843/1000000)⟩, ⟨239, true, (298269/1000000)⟩, ⟨69, true, (125123/1000000)⟩, ⟨16, true, (9347/100000)⟩, ⟨56, true, (46391/250000)⟩, ⟨15, true, (33329/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨247, true, (201711/1000000)⟩, ⟨389, true, (121373/1000000)⟩, ⟨138, true, (176843/1000000)⟩, ⟨69, true, (125123/1000000)⟩, ⟨16, true, (9347/100000)⟩, ⟨56, true, (46391/250000)⟩, ⟨15, true, (33329/250000)⟩, ⟨26, true, (25259/250000)⟩, ⟨456, true, (157267/500000)⟩, ⟨356, true, (103949/250000)⟩, ⟨48, true, (27399/62500)⟩, ⟨45, true, (79953/200000)⟩, ⟨37, true, (216601/500000)⟩, ⟨58, true, (90089/125000)⟩, ⟨35, true, (90089/125000)⟩, ⟨17, true, (148829/1000000)⟩, ⟨378, true, (11651/100000)⟩, ⟨78, true, (428837/1000000)⟩, ⟨67, true, (27471/250000)⟩, ⟨678, false, (30493/100000)⟩, ⟨157, true, (16021/100000)⟩, ⟨367, false, (312231/1000000)⟩, ⟨78, false, (513953/1000000)⟩, ⟨37, false, (274759/500000)⟩, ⟨346, true, (276663/1000000)⟩, ⟨368, true, (55639/500000)⟩, ⟨569, true, (119441/1000000)⟩, ⟨568, false, (534359/1000000)⟩, ⟨369, false, (106059/250000)⟩, ⟨356, false, (509209/1000000)⟩, ⟨478, true, (130171/1000000)⟩, ⟨567, true, (51989/500000)⟩, ⟨235, true, (490603/1000000)⟩, ⟨18, true, (38903/125000)⟩, ⟨259, true, (92731/500000)⟩, ⟨347, true, (71327/500000)⟩, ⟨158, false, (384558917691/500000000000)⟩, ⟨145, false, (114968874201/250000000000)⟩, ⟨125, false, (75721883547/100000000000)⟩, ⟨248, false, (91053741647/200000000000)⟩, ⟨123, false, (266836135711/500000000000)⟩, ⟨89, false, (23741256601/31250000000)⟩, ⟨58, false, (205298417243/250000000000)⟩, ⟨48, false, (562661/1000000)⟩, ⟨45, false, (275690213107/500000000000)⟩, ⟨39, false, (73241819503/100000000000)⟩, ⟨13, false, (196203281913/500000000000)⟩, ⟨35, false, (417357/500000)⟩, ⟨29, false, (93160710893/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (147415278003/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (135031125799/250000000000)⟩, ⟨345, true, (82643/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (306333568043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (211791151653/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 20, 21, 22, 24, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 42, 43, 44, 48, 51, 56, 57, 66, 68, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [14, 31, 5, 56, 29], ⟨57, true, (2829/15625)⟩⟩, ⟨.polynomial 70, [12, 51, 7, 53, 38], ⟨59, true, (26951/250000)⟩⟩, ⟨.polynomial 20, [15, 54, 0, 55, 46], ⟨589, true, (139743/1000000)⟩⟩, ⟨.polynomial 21, [9, 0, 16, 53, 39], ⟨59, true, (111369/1000000)⟩⟩, ⟨.polynomial 71, [9, 29, 70, 13, 31], ⟨36, true, (3469/31250)⟩⟩, ⟨.polynomial 72, [4, 21, 22, 61, 28], ⟨578, true, (110963/1000000)⟩⟩, ⟨.polynomial 73, [24, 0, 23, 37, 25], ⟨57, true, (37243/200000)⟩⟩, ⟨.polynomial 74, [76, 65, 17, 72, 46], ⟨38, true, (66407/500000)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (66407/500000)⟩, ⟨57, true, (37243/200000)⟩, ⟨578, true, (110963/1000000)⟩, ⟨36, true, (3469/31250)⟩, ⟨59, true, (111369/1000000)⟩, ⟨589, true, (139743/1000000)⟩, ⟨59, true, (26951/250000)⟩, ⟨57, true, (2829/15625)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 29, [0, 61, 21, 66, 51], ⟨358, true, (5643/40000)⟩⟩, ⟨.polynomial 75, [68, 14, 64, 20, 33, 15, 56], ⟨146, true, (208801/1000000)⟩⟩, ⟨.polynomial 76, [69, 3, 61, 24, 45, 16, 54], ⟨137, true, (169233/500000)⟩⟩, ⟨.polynomial 77, [66, 28, 36, 26, 13, 29, 34], ⟨168, true, (34519/250000)⟩⟩, ⟨.polynomial 33, [38, 81, 73, 25, 46, 78, 53], ⟨256, true, (5769/40000)⟩⟩, ⟨.polynomial 78, [73, 79, 21, 5, 22, 23, 55], ⟨346, true, (72889/250000)⟩⟩, ⟨.polynomial 34, [82, 16, 80, 73, 24, 69, 60], ⟨468, true, (273817/1000000)⟩⟩, ⟨.polynomial 79, [33, 17, 32, 70, 81, 4, 61], ⟨678, true, (23137/100000)⟩⟩]
def state15 : List Endpoint := [⟨678, true, (23137/100000)⟩, ⟨468, true, (273817/1000000)⟩, ⟨346, true, (72889/250000)⟩, ⟨256, true, (5769/40000)⟩, ⟨168, true, (34519/250000)⟩, ⟨137, true, (169233/500000)⟩, ⟨146, true, (208801/1000000)⟩, ⟨358, true, (5643/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [66, 11, 83, 25, 12, 71, 44], ⟨15, true, (69949/500000)⟩⟩, ⟨.polynomial 81, [28, 33, 70, 29, 27, 73, 59], ⟨347, true, (6217/40000)⟩⟩, ⟨.polynomial 36, [50, 69, 74, 82, 81, 77, 55], ⟨237, true, (332341/1000000)⟩⟩, ⟨.polynomial 38, [28, 70, 50, 78, 75, 9, 56], ⟨367, true, (248433/1000000)⟩⟩, ⟨.polynomial 38, [29, 71, 51, 79, 76, 10, 41], ⟨145, true, (36591/100000)⟩⟩, ⟨.polynomial 39, [4, 51, 54, 75, 34, 72, 57], ⟨47, true, (18557/125000)⟩⟩, ⟨.polynomial 82, [75, 37, 35, 73, 32, 42, 66], ⟨178, true, (6851/25000)⟩⟩, ⟨.polynomial 83, [18, 91, 9], ⟨34, true, (123891/250000)⟩⟩]
def state16 : List Endpoint := [⟨34, true, (123891/250000)⟩, ⟨178, true, (6851/25000)⟩, ⟨47, true, (18557/125000)⟩, ⟨145, true, (36591/100000)⟩, ⟨367, true, (248433/1000000)⟩, ⟨237, true, (332341/1000000)⟩, ⟨347, true, (6217/40000)⟩, ⟨15, true, (69949/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [47, 42, 4], ⟨36, false, (191201/1000000)⟩⟩, ⟨.polynomial 42, [20, 43, 5], ⟨37, true, (18773/40000)⟩⟩, ⟨.polynomial 43, [4, 19, 80], ⟨45, true, (427671/1000000)⟩⟩, ⟨.polynomial 44, [95, 93, 12], ⟨48, true, (459817/1000000)⟩⟩, ⟨.polynomial 84, [21, 45, 22], ⟨58, true, (145203/200000)⟩⟩, ⟨.polynomial 45, [33, 95, 17], ⟨18, true, (162273/500000)⟩⟩, ⟨.polynomial 85, [48, 96, 14], ⟨78, true, (217127/500000)⟩⟩, ⟨.polynomial 47, [12, 94, 87], ⟨235, true, (518341/1000000)⟩⟩]
def state17 : List Endpoint := [⟨235, true, (518341/1000000)⟩, ⟨78, true, (217127/500000)⟩, ⟨18, true, (162273/500000)⟩, ⟨58, true, (145203/200000)⟩, ⟨48, true, (459817/1000000)⟩, ⟨45, true, (427671/1000000)⟩, ⟨37, true, (18773/40000)⟩, ⟨36, false, (191201/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 86, [88, 21, 52], ⟨135, true, (147919/250000)⟩⟩, ⟨.polynomial 50, [89, 13, 64], ⟨356, true, (445411/1000000)⟩⟩, ⟨.polynomial 50, [63, 14, 65], ⟨357, false, (78399/500000)⟩⟩, ⟨.polynomial 87, [55, 29, 12], ⟨158, true, (545213/1000000)⟩⟩, ⟨.polynomial 88, [67, 63, 20], ⟨578, false, (199011/1000000)⟩⟩, ⟨.polynomial 88, [68, 31, 21], ⟨568, true, (446311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [86, 99, 41, 45, 31, 101, 87], ⟨567, true, (11161/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [86, 5, 44, 34, 11, 97, 92], ⟨468, true, (9023/31250)⟩⟩]
def state18 : List Endpoint := [⟨468, true, (9023/31250)⟩, ⟨567, true, (11161/100000)⟩, ⟨568, true, (446311/1000000)⟩, ⟨578, false, (199011/1000000)⟩, ⟨158, true, (545213/1000000)⟩, ⟨357, false, (78399/500000)⟩, ⟨356, true, (445411/1000000)⟩, ⟨135, true, (147919/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨468, true, (9023/31250)⟩, ⟨567, true, (11161/100000)⟩, ⟨568, true, (446311/1000000)⟩, ⟨578, false, (199011/1000000)⟩, ⟨158, true, (545213/1000000)⟩, ⟨357, false, (78399/500000)⟩, ⟨135, true, (147919/250000)⟩, ⟨235, true, (518341/1000000)⟩, ⟨78, true, (217127/500000)⟩, ⟨18, true, (162273/500000)⟩, ⟨58, true, (145203/200000)⟩, ⟨48, true, (459817/1000000)⟩, ⟨45, true, (427671/1000000)⟩, ⟨37, true, (18773/40000)⟩, ⟨36, false, (191201/1000000)⟩, ⟨34, true, (123891/250000)⟩, ⟨178, true, (6851/25000)⟩, ⟨47, true, (18557/125000)⟩, ⟨145, true, (36591/100000)⟩, ⟨367, true, (248433/1000000)⟩, ⟨347, true, (6217/40000)⟩, ⟨15, true, (69949/500000)⟩, ⟨256, true, (5769/40000)⟩, ⟨168, true, (34519/250000)⟩, ⟨358, true, (5643/40000)⟩, ⟨38, true, (66407/500000)⟩, ⟨57, true, (37243/200000)⟩, ⟨36, true, (3469/31250)⟩, ⟨59, true, (111369/1000000)⟩, ⟨247, true, (201711/1000000)⟩, ⟨389, true, (121373/1000000)⟩, ⟨138, true, (176843/1000000)⟩, ⟨16, true, (9347/100000)⟩, ⟨456, true, (157267/500000)⟩, ⟨35, true, (90089/125000)⟩, ⟨17, true, (148829/1000000)⟩, ⟨378, true, (11651/100000)⟩, ⟨67, true, (27471/250000)⟩, ⟨78, false, (513953/1000000)⟩, ⟨37, false, (274759/500000)⟩, ⟨158, false, (384558917691/500000000000)⟩, ⟨145, false, (114968874201/250000000000)⟩, ⟨125, false, (75721883547/100000000000)⟩, ⟨248, false, (91053741647/200000000000)⟩, ⟨123, false, (266836135711/500000000000)⟩, ⟨58, false, (205298417243/250000000000)⟩, ⟨48, false, (562661/1000000)⟩, ⟨45, false, (275690213107/500000000000)⟩, ⟨39, false, (73241819503/100000000000)⟩, ⟨13, false, (196203281913/500000000000)⟩, ⟨35, false, (417357/500000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (147415278003/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (135031125799/250000000000)⟩, ⟨345, true, (82643/500000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (211791151653/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 27, 28, 31, 32, 33, 35, 36, 40, 41, 42, 44, 48, 54, 55, 56, 58, 62, 63, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 102, 105, 106, 107, 108, 109, 110] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [50, 56, 26, 13, 11, 58, 54], ⟨478, true, (133869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [50, 56, 33, 28, 9, 37, 17], ⟨678, true, (118189/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [41, 21, 39, 29, 27, 40], ⟨68, false, (152269/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [49, 3, 66, 68, 15, 13], ⟨56, true, (5959/31250)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,9, true⟩, [50, 4, 67, 69, 52, 61, 34], ⟨369, false, (421509/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [51, 5, 68, 70, 26, 23, 9], ⟨156, true, (244247/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [51, 8, 69, 2, 73, 13, 68], ⟨236, true, (141169/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,3, false⟩, [45, 5, 70, 44, 20, 32], ⟨36, true, (2833/25000)⟩⟩]
def state19 : List Endpoint := [⟨36, true, (2833/25000)⟩, ⟨236, true, (141169/1000000)⟩, ⟨156, true, (244247/1000000)⟩, ⟨369, false, (421509/1000000)⟩, ⟨56, true, (5959/31250)⟩, ⟨68, false, (152269/1000000)⟩, ⟨678, true, (118189/500000)⟩, ⟨478, true, (133869/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [46, 6, 71, 45, 43, 17], ⟨16, true, (96319/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [47, 7, 72, 46, 59, 14, 33], ⟨356, false, (25171/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [48, 8, 73, 47, 55, 13], ⟨568, false, (533037/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [55, 66, 72, 4, 40, 31, 63], ⟨467, true, (61411/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [54, 6, 73, 34, 74, 36, 43], ⟨368, true, (114873/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [3, 14, 32, 69, 63, 27], ⟨37, false, (21231/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [4, 15, 33, 70, 29, 61, 79], ⟨47, false, (200229/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 16, 34, 71, 49, 11], ⟨57, true, (195011/1000000)⟩⟩]
def state20 : List Endpoint := [⟨57, true, (195011/1000000)⟩, ⟨47, false, (200229/1000000)⟩, ⟨37, false, (21231/40000)⟩, ⟨368, true, (114873/1000000)⟩, ⟨467, true, (61411/500000)⟩, ⟨568, false, (533037/1000000)⟩, ⟨356, false, (25171/50000)⟩, ⟨16, true, (96319/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 17, 35, 72, 41, 61, 13], ⟨78, false, (486113/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [7, 18, 36, 73, 7], ⟨367, false, (29881/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [8, 19, 37, 74, 78, 51], ⟨457, true, (379/4000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [9, 20, 38, 75, 25, 13], ⟨157, true, (176297/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [10, 21, 39, 76, 44, 22], ⟨578, true, (56863/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,8, true⟩, [11, 22, 40, 77, 52, 61, 44], ⟨178, false, (97951/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [63, 2, 74, 3, 87, 18, 13], ⟨67, true, (113439/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [64, 3, 75, 4, 34, 33, 32], ⟨78, true, (457591/1000000)⟩⟩]
def state21 : List Endpoint := [⟨78, true, (457591/1000000)⟩, ⟨67, true, (113439/1000000)⟩, ⟨178, false, (97951/250000)⟩, ⟨578, true, (56863/500000)⟩, ⟨157, true, (176297/1000000)⟩, ⟨457, true, (379/4000)⟩, ⟨367, false, (29881/100000)⟩, ⟨78, false, (486113/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨78, true, (457591/1000000)⟩, ⟨67, true, (113439/1000000)⟩, ⟨178, false, (97951/250000)⟩, ⟨578, true, (56863/500000)⟩, ⟨157, true, (176297/1000000)⟩, ⟨457, true, (379/4000)⟩, ⟨367, false, (29881/100000)⟩, ⟨78, false, (486113/1000000)⟩, ⟨57, true, (195011/1000000)⟩, ⟨47, false, (200229/1000000)⟩, ⟨37, false, (21231/40000)⟩, ⟨368, true, (114873/1000000)⟩, ⟨467, true, (61411/500000)⟩, ⟨568, false, (533037/1000000)⟩, ⟨356, false, (25171/50000)⟩, ⟨16, true, (96319/1000000)⟩, ⟨36, true, (2833/25000)⟩, ⟨156, true, (244247/1000000)⟩, ⟨369, false, (421509/1000000)⟩, ⟨478, true, (133869/1000000)⟩, ⟨468, true, (9023/31250)⟩, ⟨567, true, (11161/100000)⟩, ⟨568, true, (446311/1000000)⟩, ⟨18, true, (162273/500000)⟩, ⟨37, true, (18773/40000)⟩, ⟨47, true, (18557/125000)⟩, ⟨367, true, (248433/1000000)⟩, ⟨15, true, (69949/500000)⟩, ⟨168, true, (34519/250000)⟩, ⟨358, true, (5643/40000)⟩, ⟨59, true, (111369/1000000)⟩, ⟨138, true, (176843/1000000)⟩, ⟨158, false, (384558917691/500000000000)⟩, ⟨145, false, (114968874201/250000000000)⟩, ⟨248, false, (91053741647/200000000000)⟩, ⟨58, false, (205298417243/250000000000)⟩, ⟨48, false, (562661/1000000)⟩, ⟨45, false, (275690213107/500000000000)⟩, ⟨39, false, (73241819503/100000000000)⟩, ⟨35, false, (417357/500000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (135031125799/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (211791151653/1000000000000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 23, 24, 25, 26, 33, 37, 41, 43, 45, 47, 48, 52, 55, 64, 65, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 82, 83, 86, 87, 88, 89, 90] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [33, 4, 41, 5, 46, 29, 31], ⟨378, true, (29999/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [34, 5, 42, 6, 21, 23, 29], ⟨678, true, (129083/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [15, 0, 5, 23, 29, 17, 25], ⟨17, true, (41303/250000)⟩⟩, ⟨.polynomial 89, [27, 11, 48], ⟨35, true, (94667/125000)⟩⟩, ⟨.polynomial 0, [20, 19, 48], ⟨13, true, (302639/1000000)⟩⟩, ⟨.polynomial 57, [21, 6, 31], ⟨37, true, (59399/125000)⟩⟩, ⟨.polynomial 58, [31, 14, 11], ⟨45, true, (438217/1000000)⟩⟩, ⟨.polynomial 1, [58, 56, 27], ⟨48, true, (29671/62500)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (29671/62500)⟩, ⟨45, true, (438217/1000000)⟩, ⟨37, true, (59399/125000)⟩, ⟨13, true, (302639/1000000)⟩, ⟨35, true, (94667/125000)⟩, ⟨17, true, (41303/250000)⟩, ⟨678, true, (129083/500000)⟩, ⟨378, true, (29999/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 90, [16, 8, 11], ⟨58, true, (95791/125000)⟩⟩, ⟨.polynomial 90, [44, 9, 12], ⟨57, false, (249877/1000000)⟩⟩, ⟨.polynomial 91, [25, 59, 38], ⟨18, true, (65479/200000)⟩⟩, ⟨.polynomial 92, [12, 60, 9], ⟨78, true, (92921/200000)⟩⟩, ⟨.polynomial 92, [19, 13, 61], ⟨678, false, (139837/500000)⟩⟩, ⟨.polynomial 62, [58, 39, 34], ⟨356, true, (453043/1000000)⟩⟩, ⟨.polynomial 93, [35, 17, 12], ⟨568, true, (241751/500000)⟩⟩, ⟨.polynomial 6, [11, 65, 10, 45, 53], ⟨15, true, (71091/500000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (71091/500000)⟩, ⟨568, true, (241751/500000)⟩, ⟨356, true, (453043/1000000)⟩, ⟨678, false, (139837/500000)⟩, ⟨78, true, (92921/200000)⟩, ⟨18, true, (65479/200000)⟩, ⟨57, false, (249877/1000000)⟩, ⟨58, true, (95791/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 66, [13, 65, 5, 17, 23], ⟨16, true, (108007/1000000)⟩⟩, ⟨.polynomial 70, [10, 57, 1, 59, 50], ⟨59, true, (117373/1000000)⟩⟩, ⟨.polynomial 20, [9, 60, 0, 61, 55], ⟨589, true, (149051/1000000)⟩⟩, ⟨.polynomial 21, [3, 0, 10, 59, 51], ⟨59, true, (15027/125000)⟩⟩, ⟨.polynomial 94, [21, 31, 69, 46, 7], ⟨36, true, (25841/200000)⟩⟩, ⟨.polynomial 95, [22, 6, 70, 42, 8], ⟨56, true, (233227/1000000)⟩⟩, ⟨.polynomial 96, [66, 7, 33, 39, 36], ⟨168, true, (145053/1000000)⟩⟩, ⟨.polynomial 97, [17, 44, 24, 68, 29], ⟨57, true, (212797/1000000)⟩⟩]
def state24 : List Endpoint := [⟨57, true, (212797/1000000)⟩, ⟨168, true, (145053/1000000)⟩, ⟨56, true, (233227/1000000)⟩, ⟨36, true, (25841/200000)⟩, ⟨59, true, (15027/125000)⟩, ⟨589, true, (149051/1000000)⟩, ⟨59, true, (117373/1000000)⟩, ⟨16, true, (108007/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 97, [18, 45, 25, 69, 14], ⟨367, true, (254469/1000000)⟩⟩, ⟨.polynomial 72, [1, 24, 13, 70, 35], ⟨578, true, (64757/500000)⟩⟩, ⟨.polynomial 98, [36, 13, 27, 25, 14], ⟨367, false, (9069/31250)⟩⟩, ⟨.polynomial 99, [24, 46, 15, 68, 29], ⟨47, true, (20841/125000)⟩⟩, ⟨.polynomial 99, [25, 47, 16, 69, 37], ⟨178, true, (326251/1000000)⟩⟩, ⟨.polynomial 73, [30, 3, 17, 50, 16], ⟨57, true, (237943/1000000)⟩⟩, ⟨.polynomial 73, [31, 4, 18, 51, 20], ⟨678, true, (266317/1000000)⟩⟩, ⟨.polynomial 100, [28, 0, 32, 2, 38], ⟨167, true, (33329/200000)⟩⟩]
def state25 : List Endpoint := [⟨167, true, (33329/200000)⟩, ⟨678, true, (266317/1000000)⟩, ⟨57, true, (237943/1000000)⟩, ⟨178, true, (326251/1000000)⟩, ⟨47, true, (20841/125000)⟩, ⟨367, false, (9069/31250)⟩, ⟨578, true, (64757/500000)⟩, ⟨367, true, (254469/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨167, true, (33329/200000)⟩, ⟨678, true, (266317/1000000)⟩, ⟨57, true, (237943/1000000)⟩, ⟨178, true, (326251/1000000)⟩, ⟨47, true, (20841/125000)⟩, ⟨367, false, (9069/31250)⟩, ⟨367, true, (254469/1000000)⟩, ⟨168, true, (145053/1000000)⟩, ⟨56, true, (233227/1000000)⟩, ⟨36, true, (25841/200000)⟩, ⟨59, true, (15027/125000)⟩, ⟨16, true, (108007/1000000)⟩, ⟨15, true, (71091/500000)⟩, ⟨568, true, (241751/500000)⟩, ⟨356, true, (453043/1000000)⟩, ⟨678, false, (139837/500000)⟩, ⟨78, true, (92921/200000)⟩, ⟨18, true, (65479/200000)⟩, ⟨58, true, (95791/125000)⟩, ⟨48, true, (29671/62500)⟩, ⟨37, true, (59399/125000)⟩, ⟨35, true, (94667/125000)⟩, ⟨378, true, (29999/250000)⟩, ⟨78, false, (486113/1000000)⟩, ⟨37, false, (21231/40000)⟩, ⟨368, true, (114873/1000000)⟩, ⟨467, true, (61411/500000)⟩, ⟨568, false, (533037/1000000)⟩, ⟨369, false, (421509/1000000)⟩, ⟨478, true, (133869/1000000)⟩, ⟨567, true, (11161/100000)⟩, ⟨145, false, (114968874201/250000000000)⟩, ⟨248, false, (91053741647/200000000000)⟩, ⟨58, false, (205298417243/250000000000)⟩, ⟨48, false, (562661/1000000)⟩, ⟨45, false, (275690213107/500000000000)⟩, ⟨35, false, (417357/500000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (135031125799/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (211791151653/1000000000000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 31, 39, 42, 43, 44, 45, 50, 51, 53, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 101, [6, 29, 22, 26, 15], ⟨347, true, (174501/1000000)⟩⟩, ⟨.polynomial 102, [42, 2, 23, 31, 6], ⟨578, true, (32873/250000)⟩⟩, ⟨.polynomial 103, [28, 0, 31, 32, 17], ⟨457, true, (111169/1000000)⟩⟩, ⟨.polynomial 104, [33, 6, 1, 3, 18], ⟨157, true, (208547/1000000)⟩⟩, ⟨.polynomial 74, [52, 46, 23, 48, 36], ⟨38, true, (1753/12500)⟩⟩, ⟨.polynomial 29, [0, 44, 23, 47, 39], ⟨358, true, (149843/1000000)⟩⟩, ⟨.polynomial 105, [25, 19, 51, 45, 39], ⟨468, true, (290047/1000000)⟩⟩, ⟨.polynomial 106, [26, 10, 24, 36, 30], ⟨148, true, (16351/40000)⟩⟩]
def state26 : List Endpoint := [⟨148, true, (16351/40000)⟩, ⟨468, true, (290047/1000000)⟩, ⟨358, true, (149843/1000000)⟩, ⟨38, true, (1753/12500)⟩, ⟨157, true, (208547/1000000)⟩, ⟨457, true, (111169/1000000)⟩, ⟨578, true, (32873/250000)⟩, ⟨347, true, (174501/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 107, [53, 11, 24, 15, 23], ⟨18, true, (69891/200000)⟩⟩, ⟨.polynomial 108, [34, 12, 31, 16, 24], ⟨138, true, (196239/1000000)⟩⟩, ⟨.polynomial 109, [40, 29, 8, 57, 23, 14, 25], ⟨45, true, (521419/1000000)⟩⟩, ⟨.polynomial 76, [54, 13, 49, 32, 10, 23, 46], ⟨137, true, (405821/1000000)⟩⟩, ⟨.polynomial 32, [52, 30, 37, 24, 2, 20, 48], ⟨168, true, (79889/500000)⟩⟩, ⟨.polynomial 110, [51, 31, 42, 25, 5, 15, 48], ⟨178, true, (340177/1000000)⟩⟩, ⟨.polynomial 111, [15, 26, 0, 22, 1, 16, 47], ⟨167, true, (189019/1000000)⟩⟩, ⟨.polynomial 112, [45, 6, 16, 27, 13, 26, 42], ⟨17, true, (170851/1000000)⟩⟩]
def state27 : List Endpoint := [⟨17, true, (170851/1000000)⟩, ⟨167, true, (189019/1000000)⟩, ⟨178, true, (340177/1000000)⟩, ⟨168, true, (79889/500000)⟩, ⟨137, true, (405821/1000000)⟩, ⟨45, true, (521419/1000000)⟩, ⟨138, true, (196239/1000000)⟩, ⟨18, true, (69891/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 113, [12, 63, 54, 24, 13, 27, 47], ⟨67, true, (14431/125000)⟩⟩, ⟨.polynomial 114, [56, 37, 11, 21, 59, 19, 40], ⟨345, true, (7513/40000)⟩⟩, ⟨.polynomial 77, [58, 34, 43, 2, 8, 1, 42], ⟨168, true, (80533/500000)⟩⟩, ⟨.polynomial 115, [32, 23, 12, 21, 58, 2, 42], ⟨456, true, (329891/1000000)⟩⟩, ⟨.polynomial 78, [2, 65, 0, 15, 34, 39, 53], ⟨346, true, (169757/500000)⟩⟩, ⟨.polynomial 116, [3, 37, 18, 16, 62, 40, 54], ⟨347, true, (89507/500000)⟩⟩, ⟨.polynomial 117, [7, 64, 8, 1, 3, 0, 37], ⟨134, true, (18091/31250)⟩⟩, ⟨.polynomial 118, [8, 17, 9, 37, 4, 64, 38], ⟨135, true, (352941/500000)⟩⟩]
def state28 : List Endpoint := [⟨135, true, (352941/500000)⟩, ⟨134, true, (18091/31250)⟩, ⟨347, true, (89507/500000)⟩, ⟨346, true, (169757/500000)⟩, ⟨456, true, (329891/1000000)⟩, ⟨168, true, (80533/500000)⟩, ⟨345, true, (7513/40000)⟩, ⟨67, true, (14431/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨135, true, (352941/500000)⟩, ⟨134, true, (18091/31250)⟩, ⟨345, true, (7513/40000)⟩, ⟨67, true, (14431/125000)⟩, ⟨137, true, (405821/1000000)⟩, ⟨45, true, (521419/1000000)⟩, ⟨138, true, (196239/1000000)⟩, ⟨157, true, (208547/1000000)⟩, ⟨457, true, (111169/1000000)⟩, ⟨367, false, (9069/31250)⟩, ⟨36, true, (25841/200000)⟩, ⟨59, true, (15027/125000)⟩, ⟨356, true, (453043/1000000)⟩, ⟨678, false, (139837/500000)⟩, ⟨78, true, (92921/200000)⟩, ⟨48, true, (29671/62500)⟩, ⟨37, false, (21231/40000)⟩, ⟨368, true, (114873/1000000)⟩, ⟨369, false, (421509/1000000)⟩, ⟨567, true, (11161/100000)⟩, ⟨145, false, (114968874201/250000000000)⟩, ⟨58, false, (205298417243/250000000000)⟩, ⟨35, false, (417357/500000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 6, 7, 12, 13, 14, 20, 21, 29, 33, 34, 38, 39, 40, 43, 48, 49, 52, 54, 55, 57, 60, 61, 62, 63, 64, 65, 69, 70, 71] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 79, [3, 6, 14, 26, 28, 4, 13], ⟨13, true, (370449/1000000)⟩⟩, ⟨.polynomial 119, [6, 18, 26, 11, 16, 13, 22], ⟨346, true, (349477/1000000)⟩⟩, ⟨.polynomial 80, [25, 12, 31, 14, 13, 28, 20], ⟨15, true, (38747/250000)⟩⟩, ⟨.polynomial 120, [10, 1, 27, 15, 11, 29, 23], ⟨367, true, (136291/500000)⟩⟩, ⟨.polynomial 121, [14, 12, 0, 9, 7, 6, 20], ⟨456, true, (83923/250000)⟩⟩, ⟨.polynomial 38, [14, 25, 17, 29, 24, 6, 32], ⟨146, false, (1149/4000)⟩⟩, ⟨.polynomial 122, [6, 36, 3, 4, 5, 1, 0], ⟨35, true, (850021/1000000)⟩⟩]
def state29 : List Endpoint := [⟨35, true, (850021/1000000)⟩, ⟨146, false, (1149/4000)⟩, ⟨456, true, (83923/250000)⟩, ⟨367, true, (136291/500000)⟩, ⟨15, true, (38747/250000)⟩, ⟨346, true, (349477/1000000)⟩, ⟨13, true, (370449/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  exact false_of_endpoints (index := areaIndex (0,3,5))
    (l := 0) (u := 29) (low := (850021/1000000)) (high := (417357/500000))
    hstate29 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmpmmmp
