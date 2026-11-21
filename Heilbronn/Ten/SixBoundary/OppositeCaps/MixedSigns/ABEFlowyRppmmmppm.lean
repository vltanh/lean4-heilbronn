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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyBoundsRppmmm

/-! The scalar contradiction of the AB/EF route Rppmmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rppmmmppm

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-281982827089/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-6545150189/440000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-12828493183/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-1265602927/27500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((34245267283/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4500057699/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1784188593/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7413618589/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((7154136349/171875000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-41300645467/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-40898229279/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-2624079629/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-244518364239/1375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-202475481893/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((15850579829/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((2278647403/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,7,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-119419024901/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,5) true) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,4,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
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

def seeds : List Endpoint := [⟨589, false, (49731179469/100000000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨145, false, (587037869/1250000000)⟩, ⟨139, false, (92251695021/137500000000)⟩, ⟨138, false, (119879492909/200000000000)⟩, ⟨359, false, (559959/1000000)⟩, ⟨135, false, (10833/12500)⟩, ⟨349, false, (64172863771/100000000000)⟩, ⟨129, false, (1501463849261/2750000000000)⟩, ⟨258, false, (75708973679/100000000000)⟩, ⟨125, false, (197176305021/250000000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨245, false, (151840926829/250000000000)⟩, ⟨123, false, (566077036189/1000000000000)⟩, ⟨235, false, (678817/1000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨89, false, (60361079/78125000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨15, false, (5239477947/12500000000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨45, false, (556280183/1000000000)⟩, ⟨39, false, (105145499711/137500000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨35, false, (10833/12500)⟩, ⟨34, false, (4935604319/6250000000)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨27, false, (258160726297/500000000000)⟩, ⟨12, false, (48050070673/250000000000)⟩, ⟨25, false, (158276956603/250000000000)⟩, ⟨24, false, (79262412171/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (47030782951/500000000000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (166083/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (293751868503/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (119006581469/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (662962131/1250000000)⟩, ⟨345, true, (1667/12500)⟩, ⟨289, true, (2932874672273/11000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (229331435287/500000000000)⟩, ⟨249, true, (134416544391/343750000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (60843237411/500000000000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (396752427683/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (1791789863/4000000000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (164448732717/500000000000)⟩, ⟨24, true, (1519923959/4000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (49731179469/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((49731179469/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2474354111/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2474354111/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (259486942151/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((259486942151/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (697147/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((697147/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (587037869/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((587037869/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (92251695021/137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((92251695021/137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (119879492909/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((119879492909/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (559959/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((559959/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (10833/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((10833/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (64172863771/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((64172863771/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (1501463849261/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1501463849261/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (75708973679/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((75708973679/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (197176305021/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((197176305021/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (93967094517/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((93967094517/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (833917/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((833917/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (151840926829/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((151840926829/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (566077036189/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((566077036189/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (678817/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((678817/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (566077036189/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((566077036189/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (60361079/78125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((60361079/78125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (483659/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((483659/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (1304311313/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((1304311313/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (5239477947/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((5239477947/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2404838927/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2404838927/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (697147/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((697147/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (483659/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((483659/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (556280183/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((556280183/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (105145499711/137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((105145499711/137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (5239477947/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((5239477947/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (10833/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((10833/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (4935604319/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((4935604319/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (1338975766923/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((1338975766923/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (258160726297/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((258160726297/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (48050070673/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((48050070673/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (158276956603/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((158276956603/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (79262412171/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((79262412171/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,9) true (47030782951/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-47030782951/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (166083/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-166083/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (293751868503/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-293751868503/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (119006581469/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-119006581469/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (662962131/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-662962131/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (1667/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-1667/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (2932874672273/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-2932874672273/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (229331435287/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-229331435287/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (134416544391/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-134416544391/343750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (60843237411/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-60843237411/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (396752427683/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-396752427683/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (1791789863/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-1791789863/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (95141016861/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-95141016861/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (164448732717/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-164448732717/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (1519923959/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-1519923959/4000000000))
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
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,2,3,8⟩
def clause : Clause := [[(-1,[25, 358]), (1,[35, 258]), (-1,[58, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,2,1,8,9⟩
def clause : Clause := [[(-1,[125, 589]), (-1,[258, 159]), (1,[259, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(-1,[47, 178]), (1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 4 2 5 7 8
def clause : Clause := [[(-1,[257, 48]), (-1,[578, 24]), (1,[278, 45]), (-1,[258, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 6 2 3 4 8
def clause : Clause := [[(-1,[234, 68]), (-1,[348, 26]), (1,[248, 36]), (-1,[238, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [[(-1,[123, 68]), (-1,[136, 28]), (-1,[126, 38]), (1,[236, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(-1,[26, 138]), (1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 0 5 8 9
def clause : Clause := [[(-1,[58, 139]), (-1,[589, 13]), (1,[89, 135]), (-1,[59, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 1 0 7 8 9
def clause : Clause := [[(-1,[78, 149]), (-1,[789, 14]), (-1,[89, 147]), (1,[79, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 5 9 0 3 1 6
def clause : Clause := [[(1,[13, 569]), (-1,[136, 59]), (-1,[16, 359]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 9 2 4 5 7
def clause : Clause := [[(1,[245, 679]), (-1,[457, 269]), (-1,[257, 469]), (-1,[247, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.supportPent (4,5,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.supportPent (8,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def terms : SignedPoly := earSupportTerms (1,0,2,7,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def terms : SignedPoly := earSupportTerms (8,5,9,1,0) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := earSupportTerms (8,0,1,9,5) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (-1,[47, 127]), (1,[17, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(-1,[47, 179]), (1,[17, 479]), (-1,[79, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (-1,[78, 179]), (1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(-1,[247, 579]), (-1,[257, 479]), (1,[279, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 4 2 5 7 9
def clause : Clause := [[(-1,[257, 49]), (-1,[579, 24]), (1,[279, 45]), (-1,[259, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 6 2 1 7 9
def clause : Clause := [[(1,[127, 69]), (-1,[179, 26]), (-1,[279, 16]), (-1,[129, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 2 6 5 1 8 9
def clause : Clause := [[(-1,[158, 269]), (1,[189, 256]), (-1,[589, 126]), (-1,[159, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [[(-1,[27, 358]), (1,[278, 35]), (-1,[78, 235]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(-1,[67, 138]), (1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 1 7 2 3 4 8
def clause : Clause := [[(-1,[234, 178]), (-1,[348, 127]), (1,[248, 137]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [[(1,[25, 689]), (-1,[258, 69]), (-1,[58, 269]), (-1,[28, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 7 8 0 5 1 9
def clause : Clause := [[(-1,[15, 789]), (-1,[159, 78]), (-1,[19, 578]), (1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 7 8 2 5 1 9
def clause : Clause := [[(-1,[125, 789]), (-1,[159, 278]), (-1,[129, 578]), (1,[259, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (1,[17, 489]), (-1,[47, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(-1,[125]), (1,[127]), (-1,[257]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (1,[267]), (-1,[257]), (1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (1,[246, 127]), (-1,[247, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(1,[124, 169]), (-1,[126, 149]), (-1,[129, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(-1,[27, 579]), (1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (-1,[127, 579]), (1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (-1,[278, 179]), (1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨7,3,5,1,8⟩
def clause : Clause := [[(-1,[357, 178]), (1,[137, 578]), (-1,[378, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 3 5 0 2 6 8
def clause : Clause := [[(-1,[26, 358]), (1,[268, 35]), (-1,[68, 235]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨0,4,1,6,8⟩
def clause : Clause := [[(-1,[14, 68]), (-1,[46, 18]), (1,[48, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨1,3,4,6,8⟩
def clause : Clause := [[(1,[134, 168]), (-1,[136, 148]), (-1,[138, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (-1,[17, 379]), (1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨8,0,2,3,7⟩
def clause : Clause := [[(-1,[28, 378]), (1,[38, 278]), (-1,[78, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 0 4 1 7 8 9
def clause : Clause := [[(1,[178, 49]), (-1,[789, 14]), (-1,[189, 47]), (-1,[179, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 0 6 1 7 8 9
def clause : Clause := [[(1,[178, 69]), (-1,[789, 16]), (-1,[189, 67]), (-1,[179, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 2 6 3 1 7 8
def clause : Clause := [[(1,[137, 268]), (-1,[178, 236]), (-1,[378, 126]), (-1,[138, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 6 9 2 4 1 8
def clause : Clause := [[(1,[124, 689]), (-1,[148, 269]), (-1,[128, 469]), (-1,[248, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (1,[278]), (-1,[248]), (1,[478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(1,[127]), (-1,[279]), (-1,[129]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C161

namespace C162
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨2,4,5,1,9⟩
def clause : Clause := [[(-1,[245, 129]), (-1,[124, 259]), (1,[249, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨4,0,1,7,8⟩
def clause : Clause := [[(1,[14, 478]), (-1,[47, 148]), (-1,[48, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨1,2,3,4,8⟩
def clause : Clause := [[(-1,[123, 148]), (-1,[124, 138]), (1,[128, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨1,2,4,8,9⟩
def clause : Clause := [[(1,[124, 189]), (-1,[128, 149]), (-1,[129, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(-1,[46, 168]), (1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨7,2,3,1,8⟩
def clause : Clause := [[(-1,[237, 178]), (-1,[127, 378]), (1,[278, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (-1,[378, 179]), (1,[379, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.plucker ⟨9,2,3,1,7⟩
def clause : Clause := [[(-1,[239, 179]), (-1,[129, 379]), (1,[279, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 0 4 3 1 7 9
def clause : Clause := [[(1,[137, 49]), (-1,[179, 34]), (-1,[379, 14]), (-1,[139, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 0 6 2 5 7 9
def clause : Clause := [[(-1,[257, 69]), (-1,[579, 26]), (1,[279, 56]), (-1,[259, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.six 2 6 3 1 7 9
def clause : Clause := [[(-1,[137, 269]), (-1,[179, 236]), (-1,[379, 126]), (1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.six 7 8 2 4 6 9
def clause : Clause := [[(-1,[246, 789]), (-1,[469, 278]), (-1,[269, 478]), (1,[249, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.six 7 9 0 4 1 8
def clause : Clause := [[(-1,[14, 789]), (1,[148, 79]), (-1,[18, 479]), (-1,[48, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [[(-1,[234, 789]), (-1,[348, 279]), (1,[248, 379]), (-1,[238, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(-1,[234]), (-1,[247]), (1,[237]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(1,[127]), (1,[278]), (-1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.plucker ⟨2,3,5,1,9⟩
def clause : Clause := [[(-1,[235, 129]), (-1,[123, 259]), (1,[239, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.plucker ⟨2,3,1,6,7⟩
def clause : Clause := [[(-1,[123, 267]), (1,[236, 127]), (-1,[237, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.plucker ⟨1,2,4,5,6⟩
def clause : Clause := [[(1,[124, 156]), (-1,[125, 146]), (-1,[126, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [[(-1,[47, 167]), (1,[17, 467]), (-1,[67, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (1,[278, 379]), (-1,[279, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.plucker ⟨7,5,1,8,9⟩
def clause : Clause := [[(-1,[157, 789]), (-1,[578, 179]), (1,[579, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.plucker ⟨8,2,3,1,7⟩
def clause : Clause := [[(-1,[238, 178]), (-1,[128, 378]), (1,[278, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.plucker ⟨8,3,4,1,9⟩
def clause : Clause := [[(-1,[348, 189]), (-1,[138, 489]), (1,[389, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.six 2 3 5 1 7 8
def clause : Clause := [[(-1,[157, 238]), (-1,[178, 235]), (-1,[578, 123]), (1,[158, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.six 2 1 4 7 8 9
def clause : Clause := [[(-1,[478, 129]), (-1,[789, 124]), (1,[489, 127]), (-1,[479, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.six 2 6 1 7 8 9
def clause : Clause := [[(-1,[178, 269]), (-1,[789, 126]), (1,[189, 267]), (-1,[179, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(1,[134, 278]), (-1,[148, 237]), (-1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.six 2 7 4 5 8 9
def clause : Clause := [[(1,[458, 279]), (-1,[589, 247]), (-1,[489, 257]), (1,[459, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C203

namespace C204
def rel : Relation := Relation.six 2 7 5 1 8 9
def clause : Clause := [[(1,[158, 279]), (-1,[189, 257]), (-1,[589, 127]), (-1,[159, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C204

namespace C205
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (1,[167, 249]), (-1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C205

namespace C206
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (1,[568, 134]), (-1,[468, 135]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C206

namespace C207
def rel : Relation := Relation.six 3 1 5 7 8 9
def clause : Clause := [[(-1,[578, 139]), (-1,[789, 135]), (1,[589, 137]), (-1,[579, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C207

namespace C208
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C208

namespace C209
def rel : Relation := Relation.six 3 6 5 7 8 9
def clause : Clause := [[(-1,[578, 369]), (-1,[789, 356]), (1,[589, 367]), (-1,[579, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C209

namespace C210
def rel : Relation := Relation.six 3 7 5 1 6 9
def clause : Clause := [[(-1,[156, 379]), (-1,[169, 357]), (1,[569, 137]), (-1,[159, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C210

namespace C211
def rel : Relation := Relation.six 3 8 2 4 1 7
def clause : Clause := [[(1,[124, 378]), (-1,[147, 238]), (-1,[127, 348]), (-1,[247, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C211

namespace C212
def rel : Relation := Relation.six 5 6 3 7 8 9
def clause : Clause := [[(-1,[378, 569]), (-1,[789, 356]), (-1,[389, 567]), (1,[379, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C212

namespace C213
def rel : Relation := Relation.six 5 7 2 3 4 8
def clause : Clause := [[(1,[234, 578]), (-1,[348, 257]), (-1,[248, 357]), (-1,[238, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C213

namespace C214
def rel : Relation := Relation.six 1 6 2 3 7 8
def clause : Clause := [[(1,[237, 168]), (-1,[378, 126]), (-1,[278, 136]), (-1,[238, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C214

namespace C215
def rel : Relation := Relation.six 7 9 2 4 6 8
def clause : Clause := [[(-1,[246, 789]), (1,[468, 279]), (-1,[268, 479]), (-1,[248, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C215

namespace C216
def rel : Relation := Relation.six 7 9 2 1 6 8
def clause : Clause := [[(-1,[126, 789]), (-1,[168, 279]), (-1,[268, 179]), (1,[128, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C216

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause, C205.clause, C206.clause, C207.clause, C208.clause, C209.clause, C210.clause, C211.clause, C212.clause, C213.clause, C214.clause, C215.clause, C216.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C71.terms (by
      have h := p.upper_area.1
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 0 2 7 5 true (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,7) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,7,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,7,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 5 9 1 0 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,5,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 0 1 9 5 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C75.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C75.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C76.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C77.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel false (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel false (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel false (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel false (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel false (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel true (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel false (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel false (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel false (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel true (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel true (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel false (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel true (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel false (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel true (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel true (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel true (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel true (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel false (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel false (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel true (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel false (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel false (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel true (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel true (by decide) (by decide +kernel)),
    (by rw [← C204.index_eq]; exact equation_clause hs C204.rel true (by decide) (by decide +kernel)),
    (by rw [← C205.index_eq]; exact equation_clause hs C205.rel true (by decide) (by decide +kernel)),
    (by rw [← C206.index_eq]; exact equation_clause hs C206.rel true (by decide) (by decide +kernel)),
    (by rw [← C207.index_eq]; exact equation_clause hs C207.rel true (by decide) (by decide +kernel)),
    (by rw [← C208.index_eq]; exact equation_clause hs C208.rel false (by decide) (by decide +kernel)),
    (by rw [← C209.index_eq]; exact equation_clause hs C209.rel true (by decide) (by decide +kernel)),
    (by rw [← C210.index_eq]; exact equation_clause hs C210.rel false (by decide) (by decide +kernel)),
    (by rw [← C211.index_eq]; exact equation_clause hs C211.rel true (by decide) (by decide +kernel)),
    (by rw [← C212.index_eq]; exact equation_clause hs C212.rel false (by decide) (by decide +kernel)),
    (by rw [← C213.index_eq]; exact equation_clause hs C213.rel true (by decide) (by decide +kernel)),
    (by rw [← C214.index_eq]; exact equation_clause hs C214.rel true (by decide) (by decide +kernel)),
    (by rw [← C215.index_eq]; exact equation_clause hs C215.rel false (by decide) (by decide +kernel)),
    (by rw [← C216.index_eq]; exact equation_clause hs C216.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [28, 78, 55], ⟨36, false, (233159/1000000)⟩⟩, ⟨.polynomial 1, [26, 84, 48], ⟨17, false, (297659/1000000)⟩⟩, ⟨.polynomial 2, [22, 80, 77], ⟨168, false, (297659/1000000)⟩⟩, ⟨.polynomial 3, [75, 70, 61], ⟨235, true, (153843/500000)⟩⟩, ⟨.polynomial 4, [70, 68, 42], ⟨129, true, (280061/1000000)⟩⟩, ⟨.polynomial 5, [5, 45, 41], ⟨578, false, (19457/62500)⟩⟩, ⟨.polynomial 6, [96, 83, 95, 85, 33], ⟨15, true, (118333/1000000)⟩⟩, ⟨.polynomial 7, [93, 82, 91, 87, 31], ⟨56, true, (129799/1000000)⟩⟩]
def state0 : List Endpoint := [⟨56, true, (129799/1000000)⟩, ⟨15, true, (118333/1000000)⟩, ⟨578, false, (19457/62500)⟩, ⟨129, true, (280061/1000000)⟩, ⟨235, true, (153843/500000)⟩, ⟨168, false, (297659/1000000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨36, false, (233159/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [78, 72, 77, 74, 18], ⟨246, true, (184817/1000000)⟩⟩, ⟨.polynomial 9, [107, 66, 99, 80, 26], ⟨38, true, (107821/1000000)⟩⟩, ⟨.polynomial 10, [100, 70, 0, 72, 40], ⟨358, true, (49969/500000)⟩⟩, ⟨.polynomial 11, [84, 71, 82, 72, 17], ⟨234, true, (62789/500000)⟩⟩, ⟨.polynomial 11, [85, 72, 83, 73, 30], ⟨138, true, (13297/100000)⟩⟩, ⟨.polynomial 12, [110, 60, 96, 83, 38], ⟨247, true, (206509/1000000)⟩⟩, ⟨.polynomial 13, [105, 61, 97, 75, 39], ⟨347, true, (94057/500000)⟩⟩, ⟨.polynomial 14, [111, 73, 105, 82, 32], ⟨57, true, (7007/50000)⟩⟩]
def state1 : List Endpoint := [⟨57, true, (7007/50000)⟩, ⟨347, true, (94057/500000)⟩, ⟨247, true, (206509/1000000)⟩, ⟨138, true, (13297/100000)⟩, ⟨234, true, (62789/500000)⟩, ⟨358, true, (49969/500000)⟩, ⟨38, true, (107821/1000000)⟩, ⟨246, true, (184817/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [112, 5, 96, 12, 45], ⟨258, true, (1777/6250)⟩⟩, ⟨.polynomial 16, [10, 56, 97, 60, 18], ⟨59, true, (12321/100000)⟩⟩, ⟨.polynomial 17, [86, 76, 85, 77, 35], ⟨157, true, (144359/1000000)⟩⟩, ⟨.polynomial 18, [87, 58, 2, 62, 20], ⟨259, true, (195011/1000000)⟩⟩, ⟨.polynomial 19, [88, 75, 86, 79, 36], ⟨156, true, (17311/100000)⟩⟩, ⟨.polynomial 20, [91, 64, 16, 73, 33], ⟨149, true, (140807/1000000)⟩⟩, ⟨.polynomial 21, [105, 59, 96, 69, 20], ⟨478, true, (58113/500000)⟩⟩, ⟨.polynomial 22, [115, 12, 103, 94, 34], ⟨38, true, (110367/1000000)⟩⟩]
def state2 : List Endpoint := [⟨38, true, (110367/1000000)⟩, ⟨478, true, (58113/500000)⟩, ⟨149, true, (140807/1000000)⟩, ⟨156, true, (17311/100000)⟩, ⟨259, true, (195011/1000000)⟩, ⟨157, true, (144359/1000000)⟩, ⟨59, true, (12321/100000)⟩, ⟨258, true, (1777/6250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [0, 74, 104, 84, 48], ⟨358, true, (107303/1000000)⟩⟩, ⟨.polynomial 24, [21, 108, 83, 122, 92, 116, 51], ⟨237, true, (94927/500000)⟩⟩, ⟨.polynomial 25, [93, 108, 67, 123, 9, 109, 52], ⟨278, true, (78851/500000)⟩⟩, ⟨.polynomial 26, [93, 108, 91, 112, 22, 111, 62], ⟨169, true, (122913/1000000)⟩⟩, ⟨.polynomial 27, [16, 103, 88, 122, 99, 112, 27], ⟨248, true, (62139/500000)⟩⟩, ⟨.polynomial 28, [102, 104, 84, 121, 95, 5, 49], ⟨236, true, (111457/1000000)⟩⟩, ⟨.polynomial 29, [72, 122, 94, 110, 10, 105, 49], ⟨256, true, (129913/1000000)⟩⟩, ⟨.polynomial 30, [116, 98, 78, 127, 114, 99, 46], ⟨17, true, (10207/62500)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (10207/62500)⟩, ⟨256, true, (129913/1000000)⟩, ⟨236, true, (111457/1000000)⟩, ⟨248, true, (62139/500000)⟩, ⟨169, true, (122913/1000000)⟩, ⟨278, true, (78851/500000)⟩, ⟨237, true, (94927/500000)⟩, ⟨358, true, (107303/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [80, 99, 78, 100, 79, 1, 47], ⟨167, true, (132843/1000000)⟩⟩, ⟨.polynomial 32, [117, 28, 78, 128, 114, 99, 47], ⟨69, true, (46731/500000)⟩⟩, ⟨.polynomial 33, [93, 98, 77, 4, 90, 100, 39], ⟨256, true, (34151/250000)⟩⟩, ⟨.polynomial 34, [91, 128, 17, 9, 122, 102, 64], ⟨279, true, (79693/500000)⟩⟩, ⟨.polynomial 35, [112, 99, 110, 100, 111, 0, 67], ⟨678, true, (6733/50000)⟩⟩, ⟨.polynomial 36, [131, 24, 112, 110, 129, 92, 65], ⟨268, true, (133623/1000000)⟩⟩, ⟨.polynomial 37, [122, 25, 113, 99, 120, 93, 66], ⟨468, true, (209079/1000000)⟩⟩, ⟨.polynomial 38, [119, 93, 78, 128, 21, 26, 47], ⟨89, true, (171979/500000)⟩⟩]
def state4 : List Endpoint := [⟨89, true, (171979/500000)⟩, ⟨468, true, (209079/1000000)⟩, ⟨268, true, (133623/1000000)⟩, ⟨678, true, (6733/50000)⟩, ⟨279, true, (79693/500000)⟩, ⟨256, true, (34151/250000)⟩, ⟨69, true, (46731/500000)⟩, ⟨167, true, (132843/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [114, 18, 76, 125, 0, 87, 43], ⟨79, true, (69727/500000)⟩⟩, ⟨.polynomial 40, [14, 19, 77, 111, 104, 88, 44], ⟨279, true, (4/25)⟩⟩, ⟨.polynomial 41, [97, 24, 120, 98, 130, 85, 70], ⟨569, true, (109873/1000000)⟩⟩, ⟨.polynomial 42, [18, 121, 123, 98, 19, 22, 72], ⟨168, true, (54017/500000)⟩⟩, ⟨.polynomial 43, [104, 110, 15, 99, 115, 92, 41], ⟨234, true, (9691/62500)⟩⟩, ⟨.polynomial 44, [0, 17, 106, 109, 118, 90, 59], ⟨369, true, (35069/200000)⟩⟩, ⟨.polynomial 45, [97, 110, 113, 91, 32, 3, 61], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 46, [106, 83, 90, 100, 101, 88, 54], ⟨178, true, (81529/500000)⟩⟩]
def state5 : List Endpoint := [⟨178, true, (81529/500000)⟩, ⟨679, true, (47159/500000)⟩, ⟨369, true, (35069/200000)⟩, ⟨234, true, (9691/62500)⟩, ⟨168, true, (54017/500000)⟩, ⟨569, true, (109873/1000000)⟩, ⟨279, true, (4/25)⟩, ⟨79, true, (69727/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨178, true, (81529/500000)⟩, ⟨679, true, (47159/500000)⟩, ⟨369, true, (35069/200000)⟩, ⟨234, true, (9691/62500)⟩, ⟨168, true, (54017/500000)⟩, ⟨279, true, (4/25)⟩, ⟨79, true, (69727/500000)⟩, ⟨468, true, (209079/1000000)⟩, ⟨268, true, (133623/1000000)⟩, ⟨678, true, (6733/50000)⟩, ⟨256, true, (34151/250000)⟩, ⟨69, true, (46731/500000)⟩, ⟨167, true, (132843/1000000)⟩, ⟨17, true, (10207/62500)⟩, ⟨236, true, (111457/1000000)⟩, ⟨169, true, (122913/1000000)⟩, ⟨278, true, (78851/500000)⟩, ⟨237, true, (94927/500000)⟩, ⟨358, true, (107303/1000000)⟩, ⟨38, true, (110367/1000000)⟩, ⟨478, true, (58113/500000)⟩, ⟨259, true, (195011/1000000)⟩, ⟨157, true, (144359/1000000)⟩, ⟨59, true, (12321/100000)⟩, ⟨57, true, (7007/50000)⟩, ⟨347, true, (94057/500000)⟩, ⟨247, true, (206509/1000000)⟩, ⟨138, true, (13297/100000)⟩, ⟨246, true, (184817/1000000)⟩, ⟨56, true, (129799/1000000)⟩, ⟨578, false, (19457/62500)⟩, ⟨17, false, (297659/1000000)⟩, ⟨589, false, (49731179469/100000000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨145, false, (587037869/1250000000)⟩, ⟨349, false, (64172863771/100000000000)⟩, ⟨129, false, (1501463849261/2750000000000)⟩, ⟨258, false, (75708973679/100000000000)⟩, ⟨125, false, (197176305021/250000000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨245, false, (151840926829/250000000000)⟩, ⟨235, false, (678817/1000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨89, false, (60361079/78125000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨15, false, (5239477947/12500000000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨45, false, (556280183/1000000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨35, false, (10833/12500)⟩, ⟨34, false, (4935604319/6250000000)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨27, false, (258160726297/500000000000)⟩, ⟨12, false, (48050070673/250000000000)⟩, ⟨25, false, (158276956603/250000000000)⟩, ⟨24, false, (79262412171/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (293751868503/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (119006581469/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (662962131/1250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (229331435287/500000000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (396752427683/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (1791789863/4000000000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 28, 29, 30, 32, 33, 34, 35, 39, 40, 42, 46, 48, 49, 50, 51, 52, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87, 88, 89, 91, 92, 94, 95, 97, 98, 99, 101, 102, 103, 106, 107, 108, 109, 112, 113, 114, 115, 116, 118, 119, 123, 124, 125, 126, 128, 131, 132, 135, 136, 137, 138, 139, 140, 142, 143, 146] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [97, 62, 18, 6, 19, 64, 48], ⟨379, true, (107539/1000000)⟩⟩, ⟨.polynomial 48, [101, 12, 81], ⟨29, true, (139731/500000)⟩⟩, ⟨.polynomial 49, [94, 26, 74], ⟨45, true, (16307/50000)⟩⟩, ⟨.polynomial 50, [95, 16, 72], ⟨14, true, (5458/15625)⟩⟩, ⟨.polynomial 51, [97, 91, 11], ⟨48, true, (395079/1000000)⟩⟩, ⟨.polynomial 52, [95, 92, 9], ⟨18, true, (147017/500000)⟩⟩, ⟨.polynomial 53, [94, 93, 15], ⟨78, true, (16033/50000)⟩⟩, ⟨.polynomial 54, [24, 90, 83], ⟨235, true, (187927/500000)⟩⟩]
def state6 : List Endpoint := [⟨235, true, (187927/500000)⟩, ⟨78, true, (16033/50000)⟩, ⟨18, true, (147017/500000)⟩, ⟨48, true, (395079/1000000)⟩, ⟨14, true, (5458/15625)⟩, ⟨45, true, (16307/50000)⟩, ⟨29, true, (139731/500000)⟩, ⟨379, true, (107539/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [22, 90, 83], ⟨123, true, (297457/1000000)⟩⟩, ⟨.polynomial 56, [51, 35, 78], ⟨127, false, (66801/125000)⟩⟩, ⟨.polynomial 57, [36, 15, 77], ⟨249, true, (459509/1000000)⟩⟩, ⟨.polynomial 58, [94, 27, 76], ⟨258, true, (171851/500000)⟩⟩, ⟨.polynomial 59, [94, 93, 24], ⟨127, true, (318843/1000000)⟩⟩, ⟨.polynomial 60, [95, 21, 17], ⟨128, true, (334657/1000000)⟩⟩, ⟨.polynomial 61, [96, 94, 29], ⟨129, true, (308913/1000000)⟩⟩, ⟨.polynomial 62, [91, 14, 79], ⟨359, true, (293539/1000000)⟩⟩]
def state7 : List Endpoint := [⟨359, true, (293539/1000000)⟩, ⟨129, true, (308913/1000000)⟩, ⟨128, true, (334657/1000000)⟩, ⟨127, true, (318843/1000000)⟩, ⟨258, true, (171851/500000)⟩, ⟨249, true, (459509/1000000)⟩, ⟨127, false, (66801/125000)⟩, ⟨123, true, (297457/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [85, 84, 28], ⟨146, true, (318843/1000000)⟩⟩, ⟨.polynomial 64, [86, 37, 17], ⟨148, true, (93071/250000)⟩⟩, ⟨.polynomial 65, [86, 85, 19], ⟨469, true, (140159/500000)⟩⟩, ⟨.polynomial 66, [14, 80], ⟨248, true, (9387/62500)⟩⟩, ⟨.polynomial 67, [17, 72], ⟨145, true, (34389/200000)⟩⟩, ⟨.polynomial 68, [17, 74], ⟨15, true, (31873/200000)⟩⟩, ⟨.polynomial 69, [15, 69], ⟨178, true, (5283/31250)⟩⟩, ⟨.polynomial 70, [8, 13], ⟨179, true, (147539/1000000)⟩⟩]
def state8 : List Endpoint := [⟨179, true, (147539/1000000)⟩, ⟨178, true, (5283/31250)⟩, ⟨15, true, (31873/200000)⟩, ⟨145, true, (34389/200000)⟩, ⟨248, true, (9387/62500)⟩, ⟨469, true, (140159/500000)⟩, ⟨148, true, (93071/250000)⟩, ⟨146, true, (318843/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 71, [3], ⟨134, false, (165611/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [83, 106, 113, 125, 114, 10, 1], ⟨169, true, (141713/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [83, 106, 37, 126, 123, 18, 10], ⟨356, true, (385829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [84, 107, 38, 127, 118, 15, 90], ⟨568, true, (185343/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [83, 1, 57, 123, 23, 106, 99], ⟨468, true, (45497/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [83, 104, 119, 124, 52, 13, 95], ⟨569, true, (144197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 105, 120, 125, 23, 103, 7], ⟨678, true, (80193/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [83, 100, 44, 123, 92, 90], ⟨27, false, (213601/500000)⟩⟩]
def state9 : List Endpoint := [⟨27, false, (213601/500000)⟩, ⟨678, true, (80193/500000)⟩, ⟨569, true, (144197/1000000)⟩, ⟨468, true, (45497/200000)⟩, ⟨568, true, (185343/500000)⟩, ⟨356, true, (385829/1000000)⟩, ⟨169, true, (141713/1000000)⟩, ⟨134, false, (165611/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 0,3, true⟩, [84, 101, 45, 124, 88, 86], ⟨37, false, (283301/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,5, false⟩, [85, 102, 46, 125, 86, 11], ⟨57, false, (311709/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [86, 103, 47, 126, 85, 81], ⟨78, false, (522047/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,9, false⟩, [87, 104, 48, 127, 85, 124], ⟨79, false, (352121/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [88, 105, 49, 128, 137, 78], ⟨127, false, (495337/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [89, 106, 50, 129, 136, 17, 23], ⟨278, true, (19337/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [90, 107, 51, 130, 36, 79, 23], ⟨279, false, (87377/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [91, 108, 52, 131, 135, 14], ⟨137, false, (113991/250000)⟩⟩]
def state10 : List Endpoint := [⟨137, false, (113991/250000)⟩, ⟨279, false, (87377/250000)⟩, ⟨278, true, (19337/100000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨78, false, (522047/1000000)⟩, ⟨57, false, (311709/1000000)⟩, ⟨37, false, (283301/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [92, 109, 53, 132, 59, 118, 67], ⟨378, true, (4161/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,5, false⟩, [93, 110, 54, 133, 38, 20], ⟨457, true, (95773/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [94, 111, 55, 134, 37, 24], ⟨478, true, (147551/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,1, true⟩, [95, 112, 56, 135, 92, 79], ⟨157, false, (369623/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 1,8, true⟩, [96, 113, 57, 136, 38, 79], ⟨178, false, (372509/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [96, 16, 132, 138, 42, 136], ⟨56, true, (136087/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [94, 18, 133, 0, 143, 65], ⟨36, true, (9531/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [95, 112, 40, 71, 149, 39, 133], ⟨237, true, (100827/500000)⟩⟩]
def state11 : List Endpoint := [⟨237, true, (100827/500000)⟩, ⟨36, true, (9531/100000)⟩, ⟨56, true, (136087/1000000)⟩, ⟨178, false, (372509/1000000)⟩, ⟨157, false, (369623/1000000)⟩, ⟨478, true, (147551/1000000)⟩, ⟨457, true, (95773/1000000)⟩, ⟨378, true, (4161/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨237, true, (100827/500000)⟩, ⟨36, true, (9531/100000)⟩, ⟨178, false, (372509/1000000)⟩, ⟨157, false, (369623/1000000)⟩, ⟨478, true, (147551/1000000)⟩, ⟨457, true, (95773/1000000)⟩, ⟨378, true, (4161/40000)⟩, ⟨137, false, (113991/250000)⟩, ⟨279, false, (87377/250000)⟩, ⟨278, true, (19337/100000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨78, false, (522047/1000000)⟩, ⟨57, false, (311709/1000000)⟩, ⟨37, false, (283301/500000)⟩, ⟨27, false, (213601/500000)⟩, ⟨678, true, (80193/500000)⟩, ⟨569, true, (144197/1000000)⟩, ⟨468, true, (45497/200000)⟩, ⟨356, true, (385829/1000000)⟩, ⟨169, true, (141713/1000000)⟩, ⟨134, false, (165611/200000)⟩, ⟨178, true, (5283/31250)⟩, ⟨15, true, (31873/200000)⟩, ⟨145, true, (34389/200000)⟩, ⟨469, true, (140159/500000)⟩, ⟨146, true, (318843/1000000)⟩, ⟨129, true, (308913/1000000)⟩, ⟨128, true, (334657/1000000)⟩, ⟨127, true, (318843/1000000)⟩, ⟨258, true, (171851/500000)⟩, ⟨249, true, (459509/1000000)⟩, ⟨123, true, (297457/1000000)⟩, ⟨18, true, (147017/500000)⟩, ⟨14, true, (5458/15625)⟩, ⟨29, true, (139731/500000)⟩, ⟨379, true, (107539/1000000)⟩, ⟨369, true, (35069/200000)⟩, ⟨234, true, (9691/62500)⟩, ⟨168, true, (54017/500000)⟩, ⟨268, true, (133623/1000000)⟩, ⟨256, true, (34151/250000)⟩, ⟨167, true, (132843/1000000)⟩, ⟨358, true, (107303/1000000)⟩, ⟨38, true, (110367/1000000)⟩, ⟨259, true, (195011/1000000)⟩, ⟨157, true, (144359/1000000)⟩, ⟨59, true, (12321/100000)⟩, ⟨57, true, (7007/50000)⟩, ⟨347, true, (94057/500000)⟩, ⟨247, true, (206509/1000000)⟩, ⟨138, true, (13297/100000)⟩, ⟨246, true, (184817/1000000)⟩, ⟨578, false, (19457/62500)⟩, ⟨17, false, (297659/1000000)⟩, ⟨589, false, (49731179469/100000000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨349, false, (64172863771/100000000000)⟩, ⟨129, false, (1501463849261/2750000000000)⟩, ⟨258, false, (75708973679/100000000000)⟩, ⟨125, false, (197176305021/250000000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨245, false, (151840926829/250000000000)⟩, ⟨235, false, (678817/1000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨89, false, (60361079/78125000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨45, false, (556280183/1000000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨35, false, (10833/12500)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨25, false, (158276956603/250000000000)⟩, ⟨24, false, (79262412171/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (293751868503/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (119006581469/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (662962131/1250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (229331435287/500000000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (396752427683/1000000000000)⟩, ⟨34, true, (1791789863/4000000000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 31, 33, 34, 35, 36, 37, 39, 42, 44, 46, 47, 50, 51, 52, 56, 58, 60, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 105, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 146, 147, 148, 150] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [69, 39, 102, 105, 113, 32, 101], ⟨236, true, (132313/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [13, 17, 103, 104, 49, 107], ⟨56, true, (148597/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, true⟩, [14, 18, 104, 105, 80, 100, 32], ⟨256, false, (164871/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, false⟩, [15, 19, 105, 106, 16, 85], ⟨567, false, (184083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [16, 20, 106, 107, 74, 57], ⟨568, false, (296401/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,8, false⟩, [17, 21, 107, 108, 74, 27], ⟨168, false, (14061/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [72, 97, 104, 6, 41, 115, 53], ⟨79, true, (182093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [73, 98, 105, 7, 34, 96, 90], ⟨179, true, (37521/250000)⟩⟩]
def state12 : List Endpoint := [⟨179, true, (37521/250000)⟩, ⟨79, true, (182093/1000000)⟩, ⟨168, false, (14061/50000)⟩, ⟨568, false, (296401/500000)⟩, ⟨567, false, (184083/1000000)⟩, ⟨256, false, (164871/500000)⟩, ⟨56, true, (148597/1000000)⟩, ⟨236, true, (132313/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [73, 13, 106, 58, 103, 33, 25], ⟨679, true, (139089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,7, true⟩, [73, 35, 106, 61, 59, 19], ⟨267, false, (227677/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [74, 96, 39, 60, 55, 97, 93], ⟨579, true, (13047/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [21, 53, 107, 108, 112, 62, 17], ⟨368, true, (51287/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [72, 32, 107, 109, 112, 43], ⟨246, true, (196481/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [73, 33, 108, 110, 111, 59, 2], ⟨567, true, (20737/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [72, 36, 18, 100, 101, 97, 95], ⟨579, true, (29453/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [72, 95, 99, 19, 49, 48, 119], ⟨17, true, (43739/250000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (43739/250000)⟩, ⟨579, true, (29453/250000)⟩, ⟨567, true, (20737/200000)⟩, ⟨246, true, (196481/1000000)⟩, ⟨368, true, (51287/500000)⟩, ⟨579, true, (13047/125000)⟩, ⟨267, false, (227677/1000000)⟩, ⟨679, true, (139089/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [73, 96, 100, 20, 116, 44, 43], ⟨127, true, (382533/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [74, 97, 101, 21, 4, 57, 112], ⟨267, true, (118823/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [75, 98, 102, 22, 112, 69, 107], ⟨137, true, (31237/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [76, 99, 103, 23, 45, 58, 39], ⟨167, true, (77693/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,5, true⟩, [15, 36, 102, 6, 18, 126], ⟨57, true, (144697/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [76, 101, 6, 103, 40, 9, 58], ⟨367, true, (2643/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 5,8, false⟩, [77, 102, 7, 104, 77], ⟨578, false, (573/2000)⟩⟩, ⟨.polynomial 72, [77, 26], ⟨15, false, (83427/200000)⟩⟩]
def state14 : List Endpoint := [⟨15, false, (83427/200000)⟩, ⟨578, false, (573/2000)⟩, ⟨367, true, (2643/15625)⟩, ⟨57, true, (144697/1000000)⟩, ⟨167, true, (77693/500000)⟩, ⟨137, true, (31237/125000)⟩, ⟨267, true, (118823/1000000)⟩, ⟨127, true, (382533/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨15, false, (83427/200000)⟩, ⟨578, false, (573/2000)⟩, ⟨367, true, (2643/15625)⟩, ⟨57, true, (144697/1000000)⟩, ⟨167, true, (77693/500000)⟩, ⟨137, true, (31237/125000)⟩, ⟨267, true, (118823/1000000)⟩, ⟨127, true, (382533/1000000)⟩, ⟨17, true, (43739/250000)⟩, ⟨579, true, (29453/250000)⟩, ⟨567, true, (20737/200000)⟩, ⟨246, true, (196481/1000000)⟩, ⟨368, true, (51287/500000)⟩, ⟨267, false, (227677/1000000)⟩, ⟨679, true, (139089/1000000)⟩, ⟨179, true, (37521/250000)⟩, ⟨79, true, (182093/1000000)⟩, ⟨168, false, (14061/50000)⟩, ⟨567, false, (184083/1000000)⟩, ⟨256, false, (164871/500000)⟩, ⟨56, true, (148597/1000000)⟩, ⟨236, true, (132313/1000000)⟩, ⟨237, true, (100827/500000)⟩, ⟨36, true, (9531/100000)⟩, ⟨178, false, (372509/1000000)⟩, ⟨157, false, (369623/1000000)⟩, ⟨478, true, (147551/1000000)⟩, ⟨378, true, (4161/40000)⟩, ⟨137, false, (113991/250000)⟩, ⟨279, false, (87377/250000)⟩, ⟨278, true, (19337/100000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨78, false, (522047/1000000)⟩, ⟨37, false, (283301/500000)⟩, ⟨27, false, (213601/500000)⟩, ⟨678, true, (80193/500000)⟩, ⟨569, true, (144197/1000000)⟩, ⟨468, true, (45497/200000)⟩, ⟨169, true, (141713/1000000)⟩, ⟨134, false, (165611/200000)⟩, ⟨178, true, (5283/31250)⟩, ⟨15, true, (31873/200000)⟩, ⟨145, true, (34389/200000)⟩, ⟨18, true, (147017/500000)⟩, ⟨379, true, (107539/1000000)⟩, ⟨234, true, (9691/62500)⟩, ⟨256, true, (34151/250000)⟩, ⟨358, true, (107303/1000000)⟩, ⟨38, true, (110367/1000000)⟩, ⟨347, true, (94057/500000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨589, false, (49731179469/100000000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨349, false, (64172863771/100000000000)⟩, ⟨129, false, (1501463849261/2750000000000)⟩, ⟨258, false, (75708973679/100000000000)⟩, ⟨125, false, (197176305021/250000000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨245, false, (151840926829/250000000000)⟩, ⟨235, false, (678817/1000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨89, false, (60361079/78125000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨45, false, (556280183/1000000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨35, false, (10833/12500)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨25, false, (158276956603/250000000000)⟩, ⟨24, false, (79262412171/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (119006581469/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (229331435287/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (1791789863/4000000000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 57, 60, 62, 65, 67, 68, 73, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 119, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 73, [98, 66], ⟨158, true, (216949/500000)⟩⟩, ⟨.polynomial 74, [99, 53], ⟨89, true, (106639/250000)⟩⟩, ⟨.polynomial 75, [97, 12], ⟨35, true, (140707/200000)⟩⟩, ⟨.polynomial 76, [98, 13], ⟨58, true, (140707/200000)⟩⟩, ⟨.polynomial 77, [10, 85], ⟨124, true, (718673/1000000)⟩⟩, ⟨.polynomial 78, [108, 105, 16], ⟨24, true, (382481/1000000)⟩⟩, ⟨.polynomial 79, [109, 26, 53], ⟨25, true, (378201/1000000)⟩⟩, ⟨.polynomial 80, [110, 102, 13], ⟨27, true, (304823/1000000)⟩⟩]
def state15 : List Endpoint := [⟨27, true, (304823/1000000)⟩, ⟨25, true, (378201/1000000)⟩, ⟨24, true, (382481/1000000)⟩, ⟨124, true, (718673/1000000)⟩, ⟨58, true, (140707/200000)⟩, ⟨35, true, (140707/200000)⟩, ⟨89, true, (106639/250000)⟩, ⟨158, true, (216949/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [31, 103, 10], ⟨37, true, (178731/500000)⟩⟩, ⟨.polynomial 1, [108, 17, 91], ⟨14, true, (90239/250000)⟩⟩, ⟨.polynomial 82, [110, 104, 48], ⟨48, true, (82697/200000)⟩⟩, ⟨.polynomial 83, [110, 27, 91], ⟨49, true, (368093/1000000)⟩⟩, ⟨.polynomial 84, [107, 106, 48], ⟨78, true, (173193/500000)⟩⟩, ⟨.polynomial 3, [35, 104, 99], ⟨235, true, (193827/500000)⟩⟩, ⟨.polynomial 85, [35, 104, 99], ⟨123, true, (318313/1000000)⟩⟩, ⟨.polynomial 86, [76, 22, 97], ⟨247, false, (22399/62500)⟩⟩]
def state16 : List Endpoint := [⟨247, false, (22399/62500)⟩, ⟨123, true, (318313/1000000)⟩, ⟨235, true, (193827/500000)⟩, ⟨78, true, (173193/500000)⟩, ⟨49, true, (368093/1000000)⟩, ⟨48, true, (82697/200000)⟩, ⟨14, true, (90239/250000)⟩, ⟨37, true, (178731/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 87, [107, 46, 94], ⟨258, true, (37937/100000)⟩⟩, ⟨.polynomial 4, [107, 106, 56], ⟨129, true, (327713/1000000)⟩⟩, ⟨.polynomial 88, [68, 23, 100], ⟨134, true, (53101/100000)⟩⟩, ⟨.polynomial 89, [105, 64, 28], ⟨359, true, (318351/1000000)⟩⟩, ⟨.polynomial 90, [102, 101, 24], ⟨146, true, (170693/500000)⟩⟩, ⟨.polynomial 91, [103, 47, 62], ⟨148, true, (409607/1000000)⟩⟩, ⟨.polynomial 5, [100, 31, 99], ⟨589, true, (75953/250000)⟩⟩, ⟨.polynomial 92, [20, 117, 72, 43, 90], ⟨36, true, (98027/1000000)⟩⟩]
def state17 : List Endpoint := [⟨36, true, (98027/1000000)⟩, ⟨589, true, (75953/250000)⟩, ⟨148, true, (409607/1000000)⟩, ⟨146, true, (170693/500000)⟩, ⟨359, true, (318351/1000000)⟩, ⟨134, true, (53101/100000)⟩, ⟨129, true, (327713/1000000)⟩, ⟨258, true, (37937/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [27, 118, 20, 119, 57], ⟨56, true, (37777/250000)⟩⟩, ⟨.polynomial 11, [10, 113, 118, 6, 89], ⟨138, true, (69767/500000)⟩⟩, ⟨.polynomial 94, [72, 4, 21, 114, 66], ⟨248, true, (31483/200000)⟩⟩, ⟨.polynomial 14, [20, 113, 24, 118, 90], ⟨57, true, (148201/1000000)⟩⟩, ⟨.polynomial 95, [0, 76, 24, 114, 101], ⟨578, true, (46923/500000)⟩⟩, ⟨.polynomial 18, [121, 6, 12, 108, 82], ⟨259, true, (55137/250000)⟩⟩, ⟨.polynomial 20, [25, 109, 12, 73, 89], ⟨149, true, (78093/500000)⟩⟩, ⟨.polynomial 96, [23, 113, 130, 38, 15], ⟨17, true, (178367/1000000)⟩⟩]
def state18 : List Endpoint := [⟨17, true, (178367/1000000)⟩, ⟨149, true, (78093/500000)⟩, ⟨259, true, (55137/250000)⟩, ⟨578, true, (46923/500000)⟩, ⟨57, true, (148201/1000000)⟩, ⟨248, true, (31483/200000)⟩, ⟨138, true, (69767/500000)⟩, ⟨56, true, (37777/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 96, [24, 114, 131, 39, 83], ⟨247, true, (53689/250000)⟩⟩, ⟨.polynomial 97, [24, 115, 132, 38, 84], ⟨347, true, (189761/1000000)⟩⟩, ⟨.polynomial 21, [133, 75, 21, 116, 85], ⟨478, true, (161043/1000000)⟩⟩, ⟨.polynomial 98, [134, 50, 51, 117, 86], ⟨479, true, (12973/125000)⟩⟩, ⟨.polynomial 99, [4, 113, 23, 51, 60], ⟨79, true, (184089/1000000)⟩⟩, ⟨.polynomial 99, [5, 114, 24, 52, 69], ⟨178, true, (48687/250000)⟩⟩, ⟨.polynomial 100, [5, 47, 129, 2, 67], ⟨457, true, (20001/200000)⟩⟩, ⟨.polynomial 22, [141, 87, 35, 132, 97], ⟨38, true, (11339/100000)⟩⟩]
def state19 : List Endpoint := [⟨38, true, (11339/100000)⟩, ⟨457, true, (20001/200000)⟩, ⟨178, true, (48687/250000)⟩, ⟨79, true, (184089/1000000)⟩, ⟨479, true, (12973/125000)⟩, ⟨478, true, (161043/1000000)⟩, ⟨347, true, (189761/1000000)⟩, ⟨247, true, (53689/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨38, true, (11339/100000)⟩, ⟨457, true, (20001/200000)⟩, ⟨178, true, (48687/250000)⟩, ⟨79, true, (184089/1000000)⟩, ⟨479, true, (12973/125000)⟩, ⟨478, true, (161043/1000000)⟩, ⟨347, true, (189761/1000000)⟩, ⟨247, true, (53689/250000)⟩, ⟨149, true, (78093/500000)⟩, ⟨259, true, (55137/250000)⟩, ⟨578, true, (46923/500000)⟩, ⟨248, true, (31483/200000)⟩, ⟨138, true, (69767/500000)⟩, ⟨56, true, (37777/250000)⟩, ⟨36, true, (98027/1000000)⟩, ⟨589, true, (75953/250000)⟩, ⟨146, true, (170693/500000)⟩, ⟨359, true, (318351/1000000)⟩, ⟨134, true, (53101/100000)⟩, ⟨129, true, (327713/1000000)⟩, ⟨258, true, (37937/100000)⟩, ⟨123, true, (318313/1000000)⟩, ⟨235, true, (193827/500000)⟩, ⟨78, true, (173193/500000)⟩, ⟨49, true, (368093/1000000)⟩, ⟨48, true, (82697/200000)⟩, ⟨14, true, (90239/250000)⟩, ⟨27, true, (304823/1000000)⟩, ⟨25, true, (378201/1000000)⟩, ⟨24, true, (382481/1000000)⟩, ⟨124, true, (718673/1000000)⟩, ⟨58, true, (140707/200000)⟩, ⟨35, true, (140707/200000)⟩, ⟨89, true, (106639/250000)⟩, ⟨158, true, (216949/500000)⟩, ⟨15, false, (83427/200000)⟩, ⟨578, false, (573/2000)⟩, ⟨367, true, (2643/15625)⟩, ⟨167, true, (77693/500000)⟩, ⟨137, true, (31237/125000)⟩, ⟨267, true, (118823/1000000)⟩, ⟨127, true, (382533/1000000)⟩, ⟨579, true, (29453/250000)⟩, ⟨368, true, (51287/500000)⟩, ⟨267, false, (227677/1000000)⟩, ⟨679, true, (139089/1000000)⟩, ⟨179, true, (37521/250000)⟩, ⟨168, false, (14061/50000)⟩, ⟨567, false, (184083/1000000)⟩, ⟨256, false, (164871/500000)⟩, ⟨236, true, (132313/1000000)⟩, ⟨178, false, (372509/1000000)⟩, ⟨157, false, (369623/1000000)⟩, ⟨378, true, (4161/40000)⟩, ⟨137, false, (113991/250000)⟩, ⟨279, false, (87377/250000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨78, false, (522047/1000000)⟩, ⟨37, false, (283301/500000)⟩, ⟨27, false, (213601/500000)⟩, ⟨569, true, (144197/1000000)⟩, ⟨15, true, (31873/200000)⟩, ⟨18, true, (147017/500000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨349, false, (64172863771/100000000000)⟩, ⟨129, false, (1501463849261/2750000000000)⟩, ⟨258, false, (75708973679/100000000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨245, false, (151840926829/250000000000)⟩, ⟨235, false, (678817/1000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨89, false, (60361079/78125000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨45, false, (556280183/1000000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨35, false, (10833/12500)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨25, false, (158276956603/250000000000)⟩, ⟨24, false, (79262412171/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (119006581469/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (229331435287/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (1791789863/4000000000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 52, 53, 54, 55, 57, 58, 59, 61, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 77, 82, 84, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139, 140, 141, 142, 143, 144] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [0, 93, 31, 97, 80], ⟨358, true, (54489/500000)⟩⟩, ⟨.polynomial 24, [23, 108, 96, 30, 101, 110, 83], ⟨237, true, (203641/1000000)⟩⟩, ⟨.polynomial 101, [102, 26, 44, 31, 11, 109, 84], ⟨279, true, (89707/500000)⟩⟩, ⟨.polynomial 26, [102, 27, 101, 29, 22, 111, 90], ⟨169, true, (154989/1000000)⟩⟩, ⟨.polynomial 102, [98, 35, 47, 66, 16, 17, 88], ⟨168, true, (3709/31250)⟩⟩, ⟨.polynomial 103, [51, 116, 2, 111, 24, 109, 61], ⟨69, true, (123391/1000000)⟩⟩, ⟨.polynomial 29, [67, 116, 104, 37, 15, 109, 82], ⟨256, true, (18343/125000)⟩⟩, ⟨.polynomial 104, [6, 118, 38, 57, 7, 0, 91], ⟨268, true, (27661/200000)⟩⟩]
def state20 : List Endpoint := [⟨268, true, (27661/200000)⟩, ⟨256, true, (18343/125000)⟩, ⟨69, true, (123391/1000000)⟩, ⟨168, true, (3709/31250)⟩, ⟨169, true, (154989/1000000)⟩, ⟨279, true, (89707/500000)⟩, ⟨237, true, (203641/1000000)⟩, ⟨358, true, (54489/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 33, [104, 106, 97, 58, 25, 107, 57], ⟨139, true, (147463/500000)⟩⟩, ⟨.polynomial 105, [43, 107, 24, 108, 98, 1, 58], ⟨189, true, (24707/100000)⟩⟩, ⟨.polynomial 106, [99, 17, 18, 110, 102, 51, 65], ⟨145, true, (20049/100000)⟩⟩, ⟨.polynomial 107, [38, 10, 34, 33, 121, 106, 95], ⟨278, true, (21369/100000)⟩⟩, ⟨.polynomial 36, [123, 24, 115, 33, 122, 106, 95], ⟨268, true, (71901/500000)⟩⟩, ⟨.polynomial 37, [121, 25, 116, 31, 38, 107, 96], ⟨468, true, (240517/1000000)⟩⟩, ⟨.polynomial 108, [118, 26, 37, 108, 117, 53, 97], ⟨678, true, (163257/1000000)⟩⟩, ⟨.polynomial 109, [43, 106, 115, 41, 42, 4, 87], ⟨57, true, (155717/1000000)⟩⟩]
def state21 : List Endpoint := [⟨57, true, (155717/1000000)⟩, ⟨678, true, (163257/1000000)⟩, ⟨468, true, (240517/1000000)⟩, ⟨268, true, (71901/500000)⟩, ⟨278, true, (21369/100000)⟩, ⟨145, true, (20049/100000)⟩, ⟨189, true, (24707/100000)⟩, ⟨139, true, (147463/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 110, [46, 58, 24, 116, 35, 17, 87], ⟨157, true, (43887/250000)⟩⟩, ⟨.polynomial 43, [114, 116, 28, 111, 119, 33, 64], ⟨234, true, (195709/1000000)⟩⟩, ⟨.polynomial 111, [0, 20, 115, 59, 120, 109, 72], ⟨248, true, (180581/1000000)⟩⟩, ⟨.polynomial 112, [39, 13, 50, 117, 129, 80, 105], ⟨689, true, (110311/500000)⟩⟩, ⟨.polynomial 113, [82, 108, 109, 43, 125, 30, 71], ⟨59, true, (74847/500000)⟩⟩, ⟨.polynomial 114, [51, 109, 29, 9, 40, 26, 92], ⟨178, true, (25439/125000)⟩⟩, ⟨.polynomial 115, [123, 110, 111, 10, 41, 32, 73], ⟨259, true, (250419/1000000)⟩⟩, ⟨.polynomial 47, [55, 111, 22, 26, 23, 65, 101], ⟨379, true, (7401/62500)⟩⟩]
def state22 : List Endpoint := [⟨379, true, (7401/62500)⟩, ⟨259, true, (250419/1000000)⟩, ⟨178, true, (25439/125000)⟩, ⟨59, true, (74847/500000)⟩, ⟨689, true, (110311/500000)⟩, ⟨248, true, (180581/1000000)⟩, ⟨234, true, (195709/1000000)⟩, ⟨157, true, (43887/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨379, true, (7401/62500)⟩, ⟨259, true, (250419/1000000)⟩, ⟨178, true, (25439/125000)⟩, ⟨59, true, (74847/500000)⟩, ⟨689, true, (110311/500000)⟩, ⟨248, true, (180581/1000000)⟩, ⟨234, true, (195709/1000000)⟩, ⟨157, true, (43887/250000)⟩, ⟨57, true, (155717/1000000)⟩, ⟨678, true, (163257/1000000)⟩, ⟨468, true, (240517/1000000)⟩, ⟨268, true, (71901/500000)⟩, ⟨278, true, (21369/100000)⟩, ⟨145, true, (20049/100000)⟩, ⟨189, true, (24707/100000)⟩, ⟨139, true, (147463/500000)⟩, ⟨69, true, (123391/1000000)⟩, ⟨168, true, (3709/31250)⟩, ⟨169, true, (154989/1000000)⟩, ⟨237, true, (203641/1000000)⟩, ⟨358, true, (54489/500000)⟩, ⟨38, true, (11339/100000)⟩, ⟨457, true, (20001/200000)⟩, ⟨479, true, (12973/125000)⟩, ⟨478, true, (161043/1000000)⟩, ⟨347, true, (189761/1000000)⟩, ⟨247, true, (53689/250000)⟩, ⟨149, true, (78093/500000)⟩, ⟨578, true, (46923/500000)⟩, ⟨138, true, (69767/500000)⟩, ⟨56, true, (37777/250000)⟩, ⟨36, true, (98027/1000000)⟩, ⟨146, true, (170693/500000)⟩, ⟨123, true, (318313/1000000)⟩, ⟨14, true, (90239/250000)⟩, ⟨124, true, (718673/1000000)⟩, ⟨58, true, (140707/200000)⟩, ⟨35, true, (140707/200000)⟩, ⟨89, true, (106639/250000)⟩, ⟨15, false, (83427/200000)⟩, ⟨578, false, (573/2000)⟩, ⟨367, true, (2643/15625)⟩, ⟨167, true, (77693/500000)⟩, ⟨137, true, (31237/125000)⟩, ⟨267, true, (118823/1000000)⟩, ⟨579, true, (29453/250000)⟩, ⟨267, false, (227677/1000000)⟩, ⟨679, true, (139089/1000000)⟩, ⟨179, true, (37521/250000)⟩, ⟨567, false, (184083/1000000)⟩, ⟨157, false, (369623/1000000)⟩, ⟨378, true, (4161/40000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨78, false, (522047/1000000)⟩, ⟨37, false, (283301/500000)⟩, ⟨27, false, (213601/500000)⟩, ⟨15, true, (31873/200000)⟩, ⟨18, true, (147017/500000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨349, false, (64172863771/100000000000)⟩, ⟨129, false, (1501463849261/2750000000000)⟩, ⟨258, false, (75708973679/100000000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨245, false, (151840926829/250000000000)⟩, ⟨235, false, (678817/1000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨89, false, (60361079/78125000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨45, false, (556280183/1000000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨35, false, (10833/12500)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (119006581469/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 23, 24, 25, 28, 29, 30, 31, 32, 34, 36, 37, 38, 40, 45, 50, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 72, 76, 77, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 116, [57, 81, 58, 45, 36, 48, 60], ⟨79, true, (97911/500000)⟩⟩, ⟨.polynomial 117, [35, 82, 85, 39, 100, 15, 62], ⟨17, true, (46349/250000)⟩⟩, ⟨.polynomial 48, [104, 18, 93], ⟨29, true, (309391/1000000)⟩⟩, ⟨.polynomial 118, [34, 101, 90], ⟨13, true, (284027/1000000)⟩⟩, ⟨.polynomial 119, [35, 100, 45], ⟨37, true, (360179/1000000)⟩⟩, ⟨.polynomial 49, [104, 13, 27], ⟨45, true, (174361/500000)⟩⟩, ⟨.polynomial 50, [105, 4, 90], ⟨14, true, (92849/250000)⟩⟩, ⟨.polynomial 51, [107, 102, 17], ⟨48, true, (426517/1000000)⟩⟩]
def state23 : List Endpoint := [⟨48, true, (426517/1000000)⟩, ⟨14, true, (92849/250000)⟩, ⟨45, true, (174361/500000)⟩, ⟨37, true, (360179/1000000)⟩, ⟨13, true, (284027/1000000)⟩, ⟨29, true, (309391/1000000)⟩, ⟨17, true, (46349/250000)⟩, ⟨79, true, (97911/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 120, [107, 7, 31], ⟨49, true, (196303/500000)⟩⟩, ⟨.polynomial 52, [107, 104, 26], ⟨18, true, (19043/62500)⟩⟩, ⟨.polynomial 53, [106, 105, 19], ⟨78, true, (349257/1000000)⟩⟩, ⟨.polynomial 121, [106, 27, 15], ⟨89, true, (437013/1000000)⟩⟩, ⟨.polynomial 54, [31, 105, 100], ⟨235, true, (389641/1000000)⟩⟩, ⟨.polynomial 122, [80, 105, 45], ⟨246, false, (399531/1000000)⟩⟩, ⟨.polynomial 123, [107, 66, 64], ⟨125, false, (19299/25000)⟩⟩, ⟨.polynomial 124, [108, 61, 64], ⟨256, false, (7969/25000)⟩⟩]
def state24 : List Endpoint := [⟨256, false, (7969/25000)⟩, ⟨125, false, (19299/25000)⟩, ⟨246, false, (399531/1000000)⟩, ⟨235, true, (389641/1000000)⟩, ⟨89, true, (437013/1000000)⟩, ⟨78, true, (349257/1000000)⟩, ⟨18, true, (19043/62500)⟩, ⟨49, true, (196303/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 58, [109, 28, 44], ⟨258, true, (50067/125000)⟩⟩, ⟨.polynomial 60, [109, 28, 34], ⟨128, true, (35549/100000)⟩⟩, ⟨.polynomial 61, [110, 109, 36], ⟨129, true, (340989/1000000)⟩⟩, ⟨.polynomial 125, [44, 62, 103], ⟨134, true, (532657/1000000)⟩⟩, ⟨.polynomial 126, [45, 20, 43], ⟨349, true, (411961/1000000)⟩⟩, ⟨.polynomial 62, [109, 21, 66], ⟨359, true, (82307/250000)⟩⟩, ⟨.polynomial 64, [106, 46, 24], ⟨148, true, (91511/200000)⟩⟩, ⟨.polynomial 65, [106, 46, 70], ⟨469, true, (335873/1000000)⟩⟩]
def state25 : List Endpoint := [⟨469, true, (335873/1000000)⟩, ⟨148, true, (91511/200000)⟩, ⟨359, true, (82307/250000)⟩, ⟨349, true, (411961/1000000)⟩, ⟨134, true, (532657/1000000)⟩, ⟨129, true, (340989/1000000)⟩, ⟨128, true, (35549/100000)⟩, ⟨258, true, (50067/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 127, [48, 47, 105], ⟨489, true, (357827/1000000)⟩⟩, ⟨.polynomial 128, [53, 70, 106], ⟨589, true, (152329/500000)⟩⟩, ⟨.polynomial 68, [19, 103], ⟨15, true, (1059/6250)⟩⟩, ⟨.polynomial 70, [8, 79], ⟨179, true, (175881/1000000)⟩⟩, ⟨.polynomial 71, [41], ⟨134, false, (79951/100000)⟩⟩, ⟨.polynomial 71, [9], ⟨145, false, (467343/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [86, 74, 126, 132, 127, 11, 2], ⟨169, true, (41257/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [111, 122, 47, 133, 68, 18, 9], ⟨356, true, (13001/31250)⟩⟩]
def state26 : List Endpoint := [⟨356, true, (13001/31250)⟩, ⟨169, true, (41257/250000)⟩, ⟨145, false, (467343/1000000)⟩, ⟨134, false, (79951/100000)⟩, ⟨179, true, (175881/1000000)⟩, ⟨15, true, (1059/6250)⟩, ⟨589, true, (152329/500000)⟩, ⟨489, true, (357827/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [112, 123, 48, 134, 27, 51, 32], ⟨367, true, (186191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [113, 124, 49, 135, 25, 38, 8], ⟨468, true, (26141/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [114, 125, 50, 136, 70, 17, 8], ⟨568, true, (202571/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [114, 123, 43, 30, 71, 55], ⟨578, true, (47539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [114, 123, 134, 67, 25, 87, 38], ⟨678, true, (90851/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [92, 4, 133, 68, 10, 126, 44], ⟨156, true, (7511/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [93, 5, 134, 69, 41, 16, 83], ⟨569, true, (162989/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [116, 61, 47, 138, 140, 44, 22], ⟨278, true, (219097/1000000)⟩⟩]
def state27 : List Endpoint := [⟨278, true, (219097/1000000)⟩, ⟨569, true, (162989/1000000)⟩, ⟨156, true, (7511/31250)⟩, ⟨678, true, (90851/500000)⟩, ⟨578, true, (47539/500000)⟩, ⟨568, true, (202571/500000)⟩, ⟨468, true, (26141/100000)⟩, ⟨367, true, (186191/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨278, true, (219097/1000000)⟩, ⟨569, true, (162989/1000000)⟩, ⟨156, true, (7511/31250)⟩, ⟨678, true, (90851/500000)⟩, ⟨578, true, (47539/500000)⟩, ⟨568, true, (202571/500000)⟩, ⟨468, true, (26141/100000)⟩, ⟨367, true, (186191/1000000)⟩, ⟨356, true, (13001/31250)⟩, ⟨169, true, (41257/250000)⟩, ⟨145, false, (467343/1000000)⟩, ⟨134, false, (79951/100000)⟩, ⟨179, true, (175881/1000000)⟩, ⟨15, true, (1059/6250)⟩, ⟨589, true, (152329/500000)⟩, ⟨469, true, (335873/1000000)⟩, ⟨148, true, (91511/200000)⟩, ⟨349, true, (411961/1000000)⟩, ⟨134, true, (532657/1000000)⟩, ⟨129, true, (340989/1000000)⟩, ⟨128, true, (35549/100000)⟩, ⟨256, false, (7969/25000)⟩, ⟨125, false, (19299/25000)⟩, ⟨246, false, (399531/1000000)⟩, ⟨235, true, (389641/1000000)⟩, ⟨89, true, (437013/1000000)⟩, ⟨78, true, (349257/1000000)⟩, ⟨18, true, (19043/62500)⟩, ⟨49, true, (196303/500000)⟩, ⟨48, true, (426517/1000000)⟩, ⟨45, true, (174361/500000)⟩, ⟨13, true, (284027/1000000)⟩, ⟨29, true, (309391/1000000)⟩, ⟨17, true, (46349/250000)⟩, ⟨379, true, (7401/62500)⟩, ⟨259, true, (250419/1000000)⟩, ⟨178, true, (25439/125000)⟩, ⟨59, true, (74847/500000)⟩, ⟨234, true, (195709/1000000)⟩, ⟨157, true, (43887/250000)⟩, ⟨57, true, (155717/1000000)⟩, ⟨268, true, (71901/500000)⟩, ⟨145, true, (20049/100000)⟩, ⟨139, true, (147463/500000)⟩, ⟨168, true, (3709/31250)⟩, ⟨358, true, (54489/500000)⟩, ⟨38, true, (11339/100000)⟩, ⟨347, true, (189761/1000000)⟩, ⟨247, true, (53689/250000)⟩, ⟨149, true, (78093/500000)⟩, ⟨138, true, (69767/500000)⟩, ⟨56, true, (37777/250000)⟩, ⟨146, true, (170693/500000)⟩, ⟨123, true, (318313/1000000)⟩, ⟨124, true, (718673/1000000)⟩, ⟨58, true, (140707/200000)⟩, ⟨35, true, (140707/200000)⟩, ⟨15, false, (83427/200000)⟩, ⟨578, false, (573/2000)⟩, ⟨167, true, (77693/500000)⟩, ⟨267, true, (118823/1000000)⟩, ⟨579, true, (29453/250000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨78, false, (522047/1000000)⟩, ⟨37, false, (283301/500000)⟩, ⟨27, false, (213601/500000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨349, false, (64172863771/100000000000)⟩, ⟨129, false, (1501463849261/2750000000000)⟩, ⟨258, false, (75708973679/100000000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨245, false, (151840926829/250000000000)⟩, ⟨235, false, (678817/1000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨89, false, (60361079/78125000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨45, false, (556280183/1000000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨35, false, (10833/12500)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (119006581469/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 38, 40, 41, 42, 43, 46, 47, 48, 51, 53, 55, 57, 60, 61, 65, 66, 67, 69, 70, 72, 73, 75, 76, 77, 79, 80, 82, 84, 85, 92, 93, 94, 95, 96, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 0,5, false⟩, [84, 92, 33, 107, 85, 13], ⟨57, false, (77443/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [85, 93, 34, 108, 111, 24, 101], ⟨267, false, (5253/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [86, 94, 35, 109, 34, 76, 21], ⟨279, false, (67517/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [87, 95, 36, 110, 34, 14], ⟨137, false, (43743/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [88, 96, 37, 111, 50, 102, 54], ⟨378, true, (26467/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,5, false⟩, [89, 97, 38, 112, 35, 47], ⟨457, true, (26401/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [90, 98, 39, 113, 35, 22], ⟨478, true, (169993/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [91, 99, 40, 114, 35, 56], ⟨479, true, (26381/250000)⟩⟩]
def state28 : List Endpoint := [⟨479, true, (26381/250000)⟩, ⟨478, true, (169993/1000000)⟩, ⟨457, true, (26401/250000)⟩, ⟨378, true, (26467/250000)⟩, ⟨137, false, (43743/100000)⟩, ⟨279, false, (67517/200000)⟩, ⟨267, false, (5253/25000)⟩, ⟨57, false, (77443/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,1, true⟩, [92, 100, 41, 115, 65, 18], ⟨157, false, (367827/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 1,8, true⟩, [93, 101, 42, 116, 36, 79], ⟨178, false, (18523/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [91, 15, 113, 61, 66, 56], ⟨36, true, (49453/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [92, 15, 37, 51, 122, 35, 113], ⟨237, true, (27139/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [92, 56, 115, 118, 123, 65, 114], ⟨236, true, (34081/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [77, 16, 116, 117, 53, 68], ⟨56, true, (153071/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, false⟩, [78, 17, 117, 118, 13, 18], ⟨567, false, (91233/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [79, 18, 118, 119, 96, 73], ⟨568, false, (294191/500000)⟩⟩]
def state29 : List Endpoint := [⟨568, false, (294191/500000)⟩, ⟨567, false, (91233/500000)⟩, ⟨56, true, (153071/1000000)⟩, ⟨236, true, (34081/250000)⟩, ⟨237, true, (27139/125000)⟩, ⟨36, true, (49453/500000)⟩, ⟨178, false, (18523/50000)⟩, ⟨157, false, (367827/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 1,8, false⟩, [80, 19, 119, 120, 96, 52], ⟨168, false, (137541/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [93, 11, 118, 65, 49, 45, 54], ⟨79, true, (42931/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [94, 12, 119, 66, 117, 33, 19], ⟨679, true, (19367/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [81, 78, 79, 119, 73, 67], ⟨246, true, (106359/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [82, 79, 80, 120, 122, 70, 15], ⟨368, true, (53289/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [93, 30, 120, 121, 59, 39, 38], ⟨346, true, (289937/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [94, 31, 121, 122, 123, 61, 83], ⟨567, true, (111287/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [93, 59, 16, 115, 116, 113, 37], ⟨579, true, (24247/200000)⟩⟩]
def state30 : List Endpoint := [⟨579, true, (24247/200000)⟩, ⟨567, true, (111287/1000000)⟩, ⟨346, true, (289937/1000000)⟩, ⟨368, true, (53289/500000)⟩, ⟨246, true, (106359/500000)⟩, ⟨679, true, (19367/125000)⟩, ⟨79, true, (42931/200000)⟩, ⟨168, false, (137541/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [93, 113, 16, 17, 78, 44, 43], ⟨127, true, (205809/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [94, 114, 17, 18, 5, 66, 124], ⟨267, true, (124783/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [95, 115, 18, 19, 44, 76, 69], ⟨137, true, (260881/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [96, 116, 19, 20, 79, 71, 36], ⟨167, true, (86887/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,5, true⟩, [12, 31, 32, 5, 14, 83], ⟨57, true, (78901/500000)⟩⟩, ⟨.polynomial 72, [96, 20], ⟨15, false, (416323/1000000)⟩⟩, ⟨.polynomial 75, [134, 7], ⟨35, true, (711137/1000000)⟩⟩, ⟨.polynomial 76, [135, 8], ⟨58, true, (711137/1000000)⟩⟩]
def state31 : List Endpoint := [⟨58, true, (711137/1000000)⟩, ⟨35, true, (711137/1000000)⟩, ⟨15, false, (416323/1000000)⟩, ⟨57, true, (78901/500000)⟩, ⟨167, true, (86887/500000)⟩, ⟨137, true, (260881/1000000)⟩, ⟨267, true, (124783/1000000)⟩, ⟨127, true, (205809/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨58, true, (711137/1000000)⟩, ⟨35, true, (711137/1000000)⟩, ⟨15, false, (416323/1000000)⟩, ⟨57, true, (78901/500000)⟩, ⟨167, true, (86887/500000)⟩, ⟨137, true, (260881/1000000)⟩, ⟨267, true, (124783/1000000)⟩, ⟨127, true, (205809/500000)⟩, ⟨579, true, (24247/200000)⟩, ⟨346, true, (289937/1000000)⟩, ⟨368, true, (53289/500000)⟩, ⟨679, true, (19367/125000)⟩, ⟨79, true, (42931/200000)⟩, ⟨168, false, (137541/500000)⟩, ⟨567, false, (91233/500000)⟩, ⟨56, true, (153071/1000000)⟩, ⟨236, true, (34081/250000)⟩, ⟨237, true, (27139/125000)⟩, ⟨36, true, (49453/500000)⟩, ⟨178, false, (18523/50000)⟩, ⟨157, false, (367827/1000000)⟩, ⟨479, true, (26381/250000)⟩, ⟨478, true, (169993/1000000)⟩, ⟨378, true, (26467/250000)⟩, ⟨137, false, (43743/100000)⟩, ⟨279, false, (67517/200000)⟩, ⟨267, false, (5253/25000)⟩, ⟨278, true, (219097/1000000)⟩, ⟨569, true, (162989/1000000)⟩, ⟨156, true, (7511/31250)⟩, ⟨678, true, (90851/500000)⟩, ⟨578, true, (47539/500000)⟩, ⟨468, true, (26141/100000)⟩, ⟨367, true, (186191/1000000)⟩, ⟨356, true, (13001/31250)⟩, ⟨169, true, (41257/250000)⟩, ⟨134, false, (79951/100000)⟩, ⟨179, true, (175881/1000000)⟩, ⟨15, true, (1059/6250)⟩, ⟨256, false, (7969/25000)⟩, ⟨125, false, (19299/25000)⟩, ⟨89, true, (437013/1000000)⟩, ⟨379, true, (7401/62500)⟩, ⟨259, true, (250419/1000000)⟩, ⟨178, true, (25439/125000)⟩, ⟨234, true, (195709/1000000)⟩, ⟨145, true, (20049/100000)⟩, ⟨358, true, (54489/500000)⟩, ⟨38, true, (11339/100000)⟩, ⟨347, true, (189761/1000000)⟩, ⟨247, true, (53689/250000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨78, false, (522047/1000000)⟩, ⟨37, false, (283301/500000)⟩, ⟨27, false, (213601/500000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨349, false, (64172863771/100000000000)⟩, ⟨129, false, (1501463849261/2750000000000)⟩, ⟨258, false, (75708973679/100000000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨245, false, (151840926829/250000000000)⟩, ⟨235, false, (678817/1000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨89, false, (60361079/78125000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨45, false, (556280183/1000000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨35, false, (10833/12500)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (119006581469/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 38, 39, 40, 41, 43, 44, 45, 53, 54, 57, 66, 67, 68, 70, 74, 77, 78, 79, 80, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 77, [6, 80], ⟨124, true, (724633/1000000)⟩⟩, ⟨.polynomial 80, [100, 94, 7], ⟨27, true, (310783/1000000)⟩⟩, ⟨.polynomial 81, [20, 95, 35], ⟨37, true, (378097/1000000)⟩⟩, ⟨.polynomial 82, [100, 95, 35], ⟨48, true, (44741/100000)⟩⟩, ⟨.polynomial 84, [97, 96, 34], ⟨78, true, (183851/500000)⟩⟩, ⟨.polynomial 3, [22, 95, 90], ⟨235, true, (50389/125000)⟩⟩, ⟨.polynomial 85, [22, 95, 90], ⟨123, true, (80581/250000)⟩⟩, ⟨.polynomial 86, [71, 14, 88], ⟨247, false, (329299/1000000)⟩⟩]
def state32 : List Endpoint := [⟨247, false, (329299/1000000)⟩, ⟨123, true, (80581/250000)⟩, ⟨235, true, (50389/125000)⟩, ⟨78, true, (183851/500000)⟩, ⟨48, true, (44741/100000)⟩, ⟨37, true, (378097/1000000)⟩, ⟨27, true, (310783/1000000)⟩, ⟨124, true, (724633/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 4, [97, 96, 43], ⟨129, true, (87757/250000)⟩⟩, ⟨.polynomial 88, [58, 14, 90], ⟨134, true, (271821/500000)⟩⟩, ⟨.polynomial 89, [95, 52, 18], ⟨359, true, (332651/1000000)⟩⟩, ⟨.polynomial 90, [92, 91, 15], ⟨146, true, (179887/500000)⟩⟩, ⟨.polynomial 91, [93, 34, 56], ⟨148, true, (93301/200000)⟩⟩, ⟨.polynomial 129, [35, 34, 91], ⟨489, true, (368517/1000000)⟩⟩, ⟨.polynomial 5, [45, 22, 92], ⟨589, true, (309313/1000000)⟩⟩, ⟨.polynomial 92, [16, 107, 63, 30, 85], ⟨36, true, (100019/1000000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (100019/1000000)⟩, ⟨589, true, (309313/1000000)⟩, ⟨489, true, (368517/1000000)⟩, ⟨148, true, (93301/200000)⟩, ⟨146, true, (179887/500000)⟩, ⟨359, true, (332651/1000000)⟩, ⟨134, true, (271821/500000)⟩, ⟨129, true, (87757/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 93, [19, 108, 16, 109, 69], ⟨56, true, (154797/1000000)⟩⟩, ⟨.polynomial 130, [16, 23, 67, 106, 68], ⟨246, true, (111433/500000)⟩⟩, ⟨.polynomial 11, [11, 105, 109, 8, 85], ⟨138, true, (35567/250000)⟩⟩, ⟨.polynomial 94, [64, 6, 18, 106, 55], ⟨248, true, (49621/250000)⟩⟩, ⟨.polynomial 16, [58, 5, 20, 99, 77], ⟨59, true, (74859/500000)⟩⟩, ⟨.polynomial 20, [20, 100, 12, 67, 61], ⟨149, true, (35693/200000)⟩⟩, ⟨.polynomial 131, [111, 0, 13, 10, 86], ⟨169, true, (34269/200000)⟩⟩, ⟨.polynomial 96, [21, 104, 119, 30, 15], ⟨17, true, (204019/1000000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (204019/1000000)⟩, ⟨169, true, (34269/200000)⟩, ⟨149, true, (35693/200000)⟩, ⟨59, true, (74859/500000)⟩, ⟨248, true, (49621/250000)⟩, ⟨138, true, (35567/250000)⟩, ⟨246, true, (111433/500000)⟩, ⟨56, true, (154797/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 96, [22, 105, 120, 31, 80], ⟨247, true, (45141/200000)⟩⟩, ⟨.polynomial 132, [23, 33, 37, 115, 50], ⟨57, true, (21343/125000)⟩⟩, ⟨.polynomial 97, [23, 107, 122, 31, 82], ⟨347, true, (199641/1000000)⟩⟩, ⟨.polynomial 21, [123, 71, 22, 108, 83], ⟨478, true, (44617/250000)⟩⟩, ⟨.polynomial 98, [124, 65, 40, 109, 84], ⟨479, true, (61009/500000)⟩⟩, ⟨.polynomial 99, [5, 107, 24, 66, 48], ⟨79, true, (56447/250000)⟩⟩, ⟨.polynomial 99, [6, 108, 25, 67, 82], ⟨178, true, (237547/1000000)⟩⟩, ⟨.polynomial 100, [6, 39, 121, 2, 56], ⟨457, true, (11467/100000)⟩⟩]
def state35 : List Endpoint := [⟨457, true, (11467/100000)⟩, ⟨178, true, (237547/1000000)⟩, ⟨79, true, (56447/250000)⟩, ⟨479, true, (61009/500000)⟩, ⟨478, true, (44617/250000)⟩, ⟨347, true, (199641/1000000)⟩, ⟨57, true, (21343/125000)⟩, ⟨247, true, (45141/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 133, [122, 69, 39, 40, 57], ⟨157, true, (98137/500000)⟩⟩, ⟨.polynomial 134, [40, 111, 60, 70, 52], ⟨279, true, (207351/1000000)⟩⟩, ⟨.polynomial 135, [119, 3, 57, 1, 58], ⟨578, true, (49003/500000)⟩⟩, ⟨.polynomial 22, [133, 82, 35, 126, 97], ⟨38, true, (22949/200000)⟩⟩, ⟨.polynomial 23, [0, 119, 36, 123, 108], ⟨358, true, (110173/1000000)⟩⟩, ⟨.polynomial 136, [1, 23, 78, 124, 109], ⟨389, true, (14869/125000)⟩⟩, ⟨.polynomial 102, [122, 38, 48, 76, 19, 21, 114], ⟨168, true, (122561/1000000)⟩⟩, ⟨.polynomial 137, [62, 18, 117, 40, 1, 13, 109], ⟨379, true, (61273/500000)⟩⟩]
def state36 : List Endpoint := [⟨379, true, (61273/500000)⟩, ⟨168, true, (122561/1000000)⟩, ⟨389, true, (14869/125000)⟩, ⟨358, true, (110173/1000000)⟩, ⟨38, true, (22949/200000)⟩, ⟨578, true, (49003/500000)⟩, ⟨279, true, (207351/1000000)⟩, ⟨157, true, (98137/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨379, true, (61273/500000)⟩, ⟨168, true, (122561/1000000)⟩, ⟨358, true, (110173/1000000)⟩, ⟨38, true, (22949/200000)⟩, ⟨578, true, (49003/500000)⟩, ⟨279, true, (207351/1000000)⟩, ⟨157, true, (98137/500000)⟩, ⟨457, true, (11467/100000)⟩, ⟨178, true, (237547/1000000)⟩, ⟨79, true, (56447/250000)⟩, ⟨479, true, (61009/500000)⟩, ⟨478, true, (44617/250000)⟩, ⟨347, true, (199641/1000000)⟩, ⟨57, true, (21343/125000)⟩, ⟨247, true, (45141/200000)⟩, ⟨17, true, (204019/1000000)⟩, ⟨169, true, (34269/200000)⟩, ⟨149, true, (35693/200000)⟩, ⟨248, true, (49621/250000)⟩, ⟨138, true, (35567/250000)⟩, ⟨246, true, (111433/500000)⟩, ⟨56, true, (154797/1000000)⟩, ⟨36, true, (100019/1000000)⟩, ⟨146, true, (179887/500000)⟩, ⟨359, true, (332651/1000000)⟩, ⟨129, true, (87757/250000)⟩, ⟨123, true, (80581/250000)⟩, ⟨235, true, (50389/125000)⟩, ⟨78, true, (183851/500000)⟩, ⟨48, true, (44741/100000)⟩, ⟨124, true, (724633/1000000)⟩, ⟨58, true, (711137/1000000)⟩, ⟨35, true, (711137/1000000)⟩, ⟨15, false, (416323/1000000)⟩, ⟨167, true, (86887/500000)⟩, ⟨267, true, (124783/1000000)⟩, ⟨127, true, (205809/500000)⟩, ⟨579, true, (24247/200000)⟩, ⟨346, true, (289937/1000000)⟩, ⟨679, true, (19367/125000)⟩, ⟨168, false, (137541/500000)⟩, ⟨567, false, (91233/500000)⟩, ⟨236, true, (34081/250000)⟩, ⟨237, true, (27139/125000)⟩, ⟨178, false, (18523/50000)⟩, ⟨157, false, (367827/1000000)⟩, ⟨378, true, (26467/250000)⟩, ⟨137, false, (43743/100000)⟩, ⟨279, false, (67517/200000)⟩, ⟨267, false, (5253/25000)⟩, ⟨569, true, (162989/1000000)⟩, ⟨156, true, (7511/31250)⟩, ⟨367, true, (186191/1000000)⟩, ⟨356, true, (13001/31250)⟩, ⟨134, false, (79951/100000)⟩, ⟨179, true, (175881/1000000)⟩, ⟨15, true, (1059/6250)⟩, ⟨256, false, (7969/25000)⟩, ⟨259, true, (250419/1000000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨78, false, (522047/1000000)⟩, ⟨37, false, (283301/500000)⟩, ⟨27, false, (213601/500000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨349, false, (64172863771/100000000000)⟩, ⟨129, false, (1501463849261/2750000000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨245, false, (151840926829/250000000000)⟩, ⟨235, false, (678817/1000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨89, false, (60361079/78125000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨45, false, (556280183/1000000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨35, false, (10833/12500)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (119006581469/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 28, 29, 31, 33, 34, 35, 36, 39, 40, 41, 42, 44, 46, 47, 48, 49, 51, 53, 54, 56, 57, 59, 60, 63, 64, 65, 66, 68, 69, 73, 74, 76, 77, 78, 79, 83, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 103, [55, 106, 5, 102, 25, 100, 59], ⟨69, true, (68929/500000)⟩⟩, ⟨.polynomial 29, [51, 106, 96, 32, 59, 100, 76], ⟨256, true, (77941/500000)⟩⟩, ⟨.polynomial 33, [95, 97, 88, 44, 26, 98, 59], ⟨139, true, (31043/100000)⟩⟩, ⟨.polynomial 106, [89, 17, 20, 100, 92, 39, 51], ⟨145, true, (112369/500000)⟩⟩, ⟨.polynomial 138, [110, 6, 103, 31, 109, 57, 87], ⟨268, true, (73213/500000)⟩⟩, ⟨.polynomial 139, [35, 5, 22, 48, 30, 17, 75], ⟨137, true, (131447/500000)⟩⟩, ⟨.polynomial 43, [100, 102, 24, 97, 104, 29, 46], ⟨234, true, (220177/1000000)⟩⟩, ⟨.polynomial 111, [0, 15, 101, 43, 105, 95, 54], ⟨248, true, (226851/1000000)⟩⟩]
def state37 : List Endpoint := [⟨248, true, (226851/1000000)⟩, ⟨234, true, (220177/1000000)⟩, ⟨137, true, (131447/500000)⟩, ⟨268, true, (73213/500000)⟩, ⟨145, true, (112369/500000)⟩, ⟨139, true, (31043/100000)⟩, ⟨256, true, (77941/500000)⟩, ⟨69, true, (68929/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 113, [64, 93, 94, 36, 109, 12, 52], ⟨59, true, (159447/1000000)⟩⟩, ⟨.polynomial 140, [2, 17, 39, 55, 35, 20, 63], ⟨278, true, (5833/25000)⟩⟩, ⟨.polynomial 47, [42, 95, 12, 19, 13, 47, 87], ⟨379, true, (31423/250000)⟩⟩, ⟨.polynomial 48, [117, 10, 106], ⟨29, true, (161929/500000)⟩⟩, ⟨.polynomial 141, [34, 116, 50], ⟨34, true, (120739/250000)⟩⟩, ⟨.polynomial 118, [35, 115, 104], ⟨13, true, (286019/1000000)⟩⟩, ⟨.polynomial 119, [36, 114, 66], ⟨37, true, (37921/100000)⟩⟩, ⟨.polynomial 49, [118, 28, 22], ⟨45, true, (189207/500000)⟩⟩]
def state38 : List Endpoint := [⟨45, true, (189207/500000)⟩, ⟨37, true, (37921/100000)⟩, ⟨13, true, (286019/1000000)⟩, ⟨34, true, (120739/250000)⟩, ⟨29, true, (161929/500000)⟩, ⟨379, true, (31423/250000)⟩, ⟨278, true, (5833/25000)⟩, ⟨59, true, (159447/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 50, [119, 31, 104], ⟨14, true, (390019/1000000)⟩⟩, ⟨.polynomial 120, [120, 26, 27], ⟨49, true, (220403/500000)⟩⟩, ⟨.polynomial 52, [120, 117, 19], ⟨18, true, (308561/1000000)⟩⟩, ⟨.polynomial 122, [90, 115, 42], ⟨246, false, (381143/1000000)⟩⟩, ⟨.polynomial 56, [34, 56, 108], ⟨124, true, (730323/1000000)⟩⟩, ⟨.polynomial 142, [19, 117, 72], ⟨125, true, (244617/500000)⟩⟩, ⟨.polynomial 123, [119, 81, 67], ⟨125, false, (192541/250000)⟩⟩, ⟨.polynomial 124, [120, 72, 64], ⟨256, false, (149793/500000)⟩⟩]
def state39 : List Endpoint := [⟨256, false, (149793/500000)⟩, ⟨125, false, (192541/250000)⟩, ⟨125, true, (244617/500000)⟩, ⟨124, true, (730323/1000000)⟩, ⟨246, false, (381143/1000000)⟩, ⟨18, true, (308561/1000000)⟩, ⟨49, true, (220403/500000)⟩, ⟨14, true, (390019/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 58, [121, 14, 28], ⟨258, true, (212163/500000)⟩⟩, ⟨.polynomial 60, [121, 20, 26], ⟨128, true, (361987/1000000)⟩⟩, ⟨.polynomial 61, [122, 121, 42], ⟨129, true, (71469/200000)⟩⟩, ⟨.polynomial 125, [39, 21, 115], ⟨134, true, (111107/200000)⟩⟩, ⟨.polynomial 126, [40, 17, 38], ⟨349, true, (447351/1000000)⟩⟩, ⟨.polynomial 62, [121, 18, 66], ⟨359, true, (339927/1000000)⟩⟩, ⟨.polynomial 64, [118, 41, 38], ⟨148, true, (101803/200000)⟩⟩, ⟨.polynomial 65, [118, 41, 70], ⟨469, true, (184977/500000)⟩⟩]
def state40 : List Endpoint := [⟨469, true, (184977/500000)⟩, ⟨148, true, (101803/200000)⟩, ⟨359, true, (339927/1000000)⟩, ⟨349, true, (447351/1000000)⟩, ⟨134, true, (111107/200000)⟩, ⟨129, true, (71469/200000)⟩, ⟨128, true, (361987/1000000)⟩, ⟨258, true, (212163/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨469, true, (184977/500000)⟩, ⟨148, true, (101803/200000)⟩, ⟨359, true, (339927/1000000)⟩, ⟨349, true, (447351/1000000)⟩, ⟨134, true, (111107/200000)⟩, ⟨129, true, (71469/200000)⟩, ⟨128, true, (361987/1000000)⟩, ⟨258, true, (212163/500000)⟩, ⟨256, false, (149793/500000)⟩, ⟨125, false, (192541/250000)⟩, ⟨125, true, (244617/500000)⟩, ⟨124, true, (730323/1000000)⟩, ⟨246, false, (381143/1000000)⟩, ⟨18, true, (308561/1000000)⟩, ⟨49, true, (220403/500000)⟩, ⟨14, true, (390019/1000000)⟩, ⟨45, true, (189207/500000)⟩, ⟨37, true, (37921/100000)⟩, ⟨13, true, (286019/1000000)⟩, ⟨34, true, (120739/250000)⟩, ⟨29, true, (161929/500000)⟩, ⟨379, true, (31423/250000)⟩, ⟨59, true, (159447/1000000)⟩, ⟨248, true, (226851/1000000)⟩, ⟨234, true, (220177/1000000)⟩, ⟨137, true, (131447/500000)⟩, ⟨268, true, (73213/500000)⟩, ⟨145, true, (112369/500000)⟩, ⟨139, true, (31043/100000)⟩, ⟨256, true, (77941/500000)⟩, ⟨69, true, (68929/500000)⟩, ⟨168, true, (122561/1000000)⟩, ⟨358, true, (110173/1000000)⟩, ⟨38, true, (22949/200000)⟩, ⟨578, true, (49003/500000)⟩, ⟨157, true, (98137/500000)⟩, ⟨178, true, (237547/1000000)⟩, ⟨479, true, (61009/500000)⟩, ⟨478, true, (44617/250000)⟩, ⟨57, true, (21343/125000)⟩, ⟨247, true, (45141/200000)⟩, ⟨17, true, (204019/1000000)⟩, ⟨149, true, (35693/200000)⟩, ⟨138, true, (35567/250000)⟩, ⟨246, true, (111433/500000)⟩, ⟨56, true, (154797/1000000)⟩, ⟨36, true, (100019/1000000)⟩, ⟨146, true, (179887/500000)⟩, ⟨123, true, (80581/250000)⟩, ⟨235, true, (50389/125000)⟩, ⟨78, true, (183851/500000)⟩, ⟨48, true, (44741/100000)⟩, ⟨58, true, (711137/1000000)⟩, ⟨35, true, (711137/1000000)⟩, ⟨15, false, (416323/1000000)⟩, ⟨167, true, (86887/500000)⟩, ⟨267, true, (124783/1000000)⟩, ⟨579, true, (24247/200000)⟩, ⟨237, true, (27139/125000)⟩, ⟨378, true, (26467/250000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨78, false, (522047/1000000)⟩, ⟨37, false, (283301/500000)⟩, ⟨27, false, (213601/500000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨349, false, (64172863771/100000000000)⟩, ⟨129, false, (1501463849261/2750000000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨245, false, (151840926829/250000000000)⟩, ⟨235, false, (678817/1000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨45, false, (556280183/1000000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨35, false, (10833/12500)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (119006581469/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 38, 40, 42, 43, 45, 46, 47, 49, 51, 52, 53, 54, 55, 58, 59, 60, 61, 63, 64, 65, 66, 67, 69, 75, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 127, [37, 67, 85], ⟨478, false, (75989/250000)⟩⟩, ⟨.polynomial 127, [39, 38, 86], ⟨489, true, (196743/500000)⟩⟩, ⟨.polynomial 128, [36, 59, 87], ⟨589, true, (312241/1000000)⟩⟩, ⟨.polynomial 68, [18, 84], ⟨15, true, (177937/1000000)⟩⟩, ⟨.polynomial 70, [9, 64], ⟨179, true, (92159/500000)⟩⟩, ⟨.polynomial 71, [32], ⟨134, false, (387631/500000)⟩⟩, ⟨.polynomial 71, [10], ⟨145, false, (88893/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,1, false⟩, [71, 63, 107, 113, 3, 17, 42], ⟨156, true, (7803/31250)⟩⟩]
def state41 : List Endpoint := [⟨156, true, (7803/31250)⟩, ⟨145, false, (88893/200000)⟩, ⟨134, false, (387631/500000)⟩, ⟨179, true, (92159/500000)⟩, ⟨15, true, (177937/1000000)⟩, ⟨589, true, (312241/1000000)⟩, ⟨489, true, (196743/500000)⟩, ⟨478, false, (75989/250000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [92, 103, 38, 114, 25, 66, 29], ⟨367, true, (199999/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [93, 104, 39, 115, 60, 32, 7], ⟨468, true, (150403/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [94, 105, 40, 116, 62, 17, 7], ⟨568, true, (210083/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [94, 103, 50, 28, 63, 43], ⟨578, true, (49009/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 103, 114, 58, 62, 71, 48], ⟨678, true, (195383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [76, 4, 113, 59, 35, 15, 70], ⟨569, true, (85309/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [94, 102, 55, 117, 34, 85, 19], ⟨279, false, (165829/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [95, 103, 56, 118, 34, 19], ⟨347, true, (39937/200000)⟩⟩]
def state42 : List Endpoint := [⟨347, true, (39937/200000)⟩, ⟨279, false, (165829/500000)⟩, ⟨569, true, (85309/500000)⟩, ⟨678, true, (195383/1000000)⟩, ⟨578, true, (49009/500000)⟩, ⟨568, true, (210083/500000)⟩, ⟨468, true, (150403/500000)⟩, ⟨367, true, (199999/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [96, 104, 57, 119, 34, 10], ⟨137, false, (105531/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [97, 105, 58, 120, 50, 111, 60], ⟨378, true, (53327/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,5, false⟩, [98, 106, 59, 121, 34, 45], ⟨457, true, (14497/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [99, 107, 60, 122, 70, 20], ⟨478, true, (36781/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,1, true⟩, [100, 108, 61, 123, 74, 13], ⟨157, false, (353591/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 1,8, true⟩, [101, 109, 62, 124, 34, 89], ⟨178, false, (73943/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [101, 12, 121, 126, 37, 35], ⟨16, true, (93191/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [100, 12, 122, 68, 76, 56], ⟨36, true, (20101/200000)⟩⟩]
def state43 : List Endpoint := [⟨36, true, (20101/200000)⟩, ⟨16, true, (93191/1000000)⟩, ⟨178, false, (73943/200000)⟩, ⟨157, false, (353591/1000000)⟩, ⟨478, true, (36781/200000)⟩, ⟨457, true, (14497/125000)⟩, ⟨378, true, (53327/500000)⟩, ⟨137, false, (105531/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [101, 12, 74, 63, 131, 73, 122], ⟨237, true, (287/1250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [101, 56, 124, 2, 132, 73, 123], ⟨236, true, (27419/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [88, 13, 125, 126, 65, 78], ⟨56, true, (78551/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,8, false⟩, [89, 14, 126, 127, 103, 63], ⟨168, false, (269019/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [101, 9, 125, 68, 48, 42, 50], ⟨79, true, (233923/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [102, 10, 126, 69, 124, 29, 15], ⟨679, true, (164251/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [102, 77, 126, 74, 35, 72], ⟨169, true, (17407/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [91, 86, 87, 127, 42, 71], ⟨246, true, (45271/200000)⟩⟩]
def state44 : List Endpoint := [⟨246, true, (45271/200000)⟩, ⟨169, true, (17407/100000)⟩, ⟨679, true, (164251/1000000)⟩, ⟨79, true, (233923/1000000)⟩, ⟨168, false, (269019/1000000)⟩, ⟨56, true, (78551/500000)⟩, ⟨236, true, (27419/200000)⟩, ⟨237, true, (287/1250)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨246, true, (45271/200000)⟩, ⟨169, true, (17407/100000)⟩, ⟨679, true, (164251/1000000)⟩, ⟨79, true, (233923/1000000)⟩, ⟨168, false, (269019/1000000)⟩, ⟨56, true, (78551/500000)⟩, ⟨236, true, (27419/200000)⟩, ⟨237, true, (287/1250)⟩, ⟨36, true, (20101/200000)⟩, ⟨16, true, (93191/1000000)⟩, ⟨178, false, (73943/200000)⟩, ⟨157, false, (353591/1000000)⟩, ⟨478, true, (36781/200000)⟩, ⟨378, true, (53327/500000)⟩, ⟨137, false, (105531/250000)⟩, ⟨347, true, (39937/200000)⟩, ⟨279, false, (165829/500000)⟩, ⟨678, true, (195383/1000000)⟩, ⟨367, true, (199999/1000000)⟩, ⟨156, true, (7803/31250)⟩, ⟨134, false, (387631/500000)⟩, ⟨179, true, (92159/500000)⟩, ⟨15, true, (177937/1000000)⟩, ⟨489, true, (196743/500000)⟩, ⟨478, false, (75989/250000)⟩, ⟨148, true, (101803/200000)⟩, ⟨359, true, (339927/1000000)⟩, ⟨349, true, (447351/1000000)⟩, ⟨134, true, (111107/200000)⟩, ⟨129, true, (71469/200000)⟩, ⟨128, true, (361987/1000000)⟩, ⟨256, false, (149793/500000)⟩, ⟨125, false, (192541/250000)⟩, ⟨124, true, (730323/1000000)⟩, ⟨246, false, (381143/1000000)⟩, ⟨14, true, (390019/1000000)⟩, ⟨379, true, (31423/250000)⟩, ⟨248, true, (226851/1000000)⟩, ⟨234, true, (220177/1000000)⟩, ⟨137, true, (131447/500000)⟩, ⟨268, true, (73213/500000)⟩, ⟨145, true, (112369/500000)⟩, ⟨139, true, (31043/100000)⟩, ⟨256, true, (77941/500000)⟩, ⟨168, true, (122561/1000000)⟩, ⟨38, true, (22949/200000)⟩, ⟨157, true, (98137/500000)⟩, ⟨178, true, (237547/1000000)⟩, ⟨479, true, (61009/500000)⟩, ⟨57, true, (21343/125000)⟩, ⟨247, true, (45141/200000)⟩, ⟨138, true, (35567/250000)⟩, ⟨146, true, (179887/500000)⟩, ⟨579, true, (24247/200000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨78, false, (522047/1000000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨349, false, (64172863771/100000000000)⟩, ⟨129, false, (1501463849261/2750000000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨245, false, (151840926829/250000000000)⟩, ⟨235, false, (678817/1000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (119006581469/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 23, 24, 26, 27, 28, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 43, 44, 47, 53, 55, 56, 57, 58, 59, 60, 61, 63, 65, 67, 68, 69, 71, 72, 75, 79, 89, 92, 93, 94, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [62, 1, 85, 86, 38, 28, 27], ⟨346, true, (63199/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [63, 2, 86, 87, 38, 26, 24], ⟨468, true, (4739/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [64, 3, 87, 88, 89, 48, 55], ⟨567, true, (577/5000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [23, 81, 42, 18, 29, 82, 79], ⟨579, true, (122621/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [63, 79, 52, 16, 37, 34, 33], ⟨127, true, (425273/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [64, 80, 53, 17, 5, 45, 90], ⟨267, true, (64729/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [65, 81, 54, 18, 34, 57, 48], ⟨137, true, (55183/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [66, 82, 55, 19, 59, 51, 8], ⟨167, true, (91661/500000)⟩⟩]
def state45 : List Endpoint := [⟨167, true, (91661/500000)⟩, ⟨137, true, (55183/200000)⟩, ⟨267, true, (64729/500000)⟩, ⟨127, true, (425273/1000000)⟩, ⟨579, true, (122621/1000000)⟩, ⟨567, true, (577/5000)⟩, ⟨468, true, (4739/15625)⟩, ⟨346, true, (63199/200000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 72, [65, 19], ⟨15, false, (409997/1000000)⟩⟩, ⟨.polynomial 75, [99, 6], ⟨35, true, (2861/4000)⟩⟩, ⟨.polynomial 76, [100, 7], ⟨58, true, (2861/4000)⟩⟩, ⟨.polynomial 80, [106, 101, 5], ⟨27, true, (157729/500000)⟩⟩, ⟨.polynomial 81, [20, 102, 30], ⟨37, true, (12297/31250)⟩⟩, ⟨.polynomial 82, [106, 102, 11], ⟨48, true, (30581/62500)⟩⟩, ⟨.polynomial 2, [23, 103, 58], ⟨18, true, (19297/62500)⟩⟩, ⟨.polynomial 84, [105, 104, 32], ⟨78, true, (381383/1000000)⟩⟩]
def state46 : List Endpoint := [⟨78, true, (381383/1000000)⟩, ⟨18, true, (19297/62500)⟩, ⟨48, true, (30581/62500)⟩, ⟨37, true, (12297/31250)⟩, ⟨27, true, (157729/500000)⟩, ⟨58, true, (2861/4000)⟩, ⟨35, true, (2861/4000)⟩, ⟨15, false, (409997/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 3, [23, 103, 98], ⟨235, true, (1039/2500)⟩⟩, ⟨.polynomial 85, [23, 103, 98], ⟨123, true, (64619/200000)⟩⟩, ⟨.polynomial 86, [68, 13, 96], ⟨124, true, (371989/500000)⟩⟩, ⟨.polynomial 86, [83, 14, 97], ⟨247, false, (78911/250000)⟩⟩, ⟨.polynomial 143, [63, 106, 39], ⟨125, true, (249289/500000)⟩⟩, ⟨.polynomial 4, [107, 106, 22], ⟨129, true, (36007/100000)⟩⟩, ⟨.polynomial 88, [37, 15, 100], ⟨134, true, (2843/5000)⟩⟩, ⟨.polynomial 89, [105, 59, 19], ⟨359, true, (341313/1000000)⟩⟩]
def state47 : List Endpoint := [⟨359, true, (341313/1000000)⟩, ⟨134, true, (2843/5000)⟩, ⟨129, true, (36007/100000)⟩, ⟨125, true, (249289/500000)⟩, ⟨247, false, (78911/250000)⟩, ⟨124, true, (371989/500000)⟩, ⟨123, true, (64619/200000)⟩, ⟨235, true, (1039/2500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 90, [102, 101, 16], ⟨146, true, (184661/500000)⟩⟩, ⟨.polynomial 91, [103, 37, 72], ⟨148, true, (128613/250000)⟩⟩, ⟨.polynomial 144, [103, 74, 28], ⟨469, true, (379269/1000000)⟩⟩, ⟨.polynomial 92, [17, 116, 72, 32, 96], ⟨36, true, (633/6250)⟩⟩, ⟨.polynomial 145, [63, 117, 121, 13, 99], ⟨16, true, (2913/31250)⟩⟩, ⟨.polynomial 93, [78, 118, 18, 119, 85], ⟨56, true, (31567/200000)⟩⟩, ⟨.polynomial 130, [11, 24, 80, 116, 84], ⟨246, true, (236817/1000000)⟩⟩, ⟨.polynomial 11, [13, 115, 119, 8, 98], ⟨138, true, (29299/200000)⟩⟩]
def state48 : List Endpoint := [⟨138, true, (29299/200000)⟩, ⟨246, true, (236817/1000000)⟩, ⟨56, true, (31567/200000)⟩, ⟨16, true, (2913/31250)⟩, ⟨36, true, (633/6250)⟩, ⟨469, true, (379269/1000000)⟩, ⟨148, true, (128613/250000)⟩, ⟨146, true, (184661/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨138, true, (29299/200000)⟩, ⟨246, true, (236817/1000000)⟩, ⟨56, true, (31567/200000)⟩, ⟨16, true, (2913/31250)⟩, ⟨36, true, (633/6250)⟩, ⟨469, true, (379269/1000000)⟩, ⟨148, true, (128613/250000)⟩, ⟨146, true, (184661/500000)⟩, ⟨359, true, (341313/1000000)⟩, ⟨129, true, (36007/100000)⟩, ⟨125, true, (249289/500000)⟩, ⟨247, false, (78911/250000)⟩, ⟨124, true, (371989/500000)⟩, ⟨123, true, (64619/200000)⟩, ⟨235, true, (1039/2500)⟩, ⟨78, true, (381383/1000000)⟩, ⟨48, true, (30581/62500)⟩, ⟨37, true, (12297/31250)⟩, ⟨27, true, (157729/500000)⟩, ⟨58, true, (2861/4000)⟩, ⟨35, true, (2861/4000)⟩, ⟨15, false, (409997/1000000)⟩, ⟨167, true, (91661/500000)⟩, ⟨137, true, (55183/200000)⟩, ⟨267, true, (64729/500000)⟩, ⟨127, true, (425273/1000000)⟩, ⟨579, true, (122621/1000000)⟩, ⟨346, true, (63199/200000)⟩, ⟨79, true, (233923/1000000)⟩, ⟨168, false, (269019/1000000)⟩, ⟨236, true, (27419/200000)⟩, ⟨237, true, (287/1250)⟩, ⟨178, false, (73943/200000)⟩, ⟨157, false, (353591/1000000)⟩, ⟨378, true, (53327/500000)⟩, ⟨137, false, (105531/250000)⟩, ⟨279, false, (165829/500000)⟩, ⟨367, true, (199999/1000000)⟩, ⟨134, false, (387631/500000)⟩, ⟨179, true, (92159/500000)⟩, ⟨15, true, (177937/1000000)⟩, ⟨478, false, (75989/250000)⟩, ⟨128, true, (361987/1000000)⟩, ⟨256, false, (149793/500000)⟩, ⟨125, false, (192541/250000)⟩, ⟨246, false, (381143/1000000)⟩, ⟨14, true, (390019/1000000)⟩, ⟨379, true, (31423/250000)⟩, ⟨234, true, (220177/1000000)⟩, ⟨145, true, (112369/500000)⟩, ⟨178, true, (237547/1000000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨78, false, (522047/1000000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨349, false, (64172863771/100000000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨245, false, (151840926829/250000000000)⟩, ⟨235, false, (678817/1000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (119006581469/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 35, 36, 38, 39, 42, 43, 45, 46, 48, 50, 52, 53, 54, 56, 62, 63, 64, 66, 67, 68, 70, 73, 79, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 94, [48, 6, 12, 80, 38], ⟨248, true, (235353/1000000)⟩⟩, ⟨.polynomial 20, [13, 73, 10, 50, 45], ⟨149, true, (48727/250000)⟩⟩, ⟨.polynomial 146, [44, 41, 11, 52, 53], ⟨189, true, (2459/8000)⟩⟩, ⟨.polynomial 147, [80, 9, 3, 10, 41], ⟨168, true, (131501/1000000)⟩⟩, ⟨.polynomial 148, [86, 9, 85, 11, 49], ⟨169, true, (91329/500000)⟩⟩, ⟨.polynomial 96, [23, 79, 93, 30, 16], ⟨17, true, (43649/200000)⟩⟩, ⟨.polynomial 96, [24, 80, 94, 31, 60], ⟨247, true, (28929/125000)⟩⟩, ⟨.polynomial 132, [25, 33, 35, 90, 43], ⟨57, true, (7289/40000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (7289/40000)⟩, ⟨247, true, (28929/125000)⟩, ⟨17, true, (43649/200000)⟩, ⟨169, true, (91329/500000)⟩, ⟨168, true, (131501/1000000)⟩, ⟨189, true, (2459/8000)⟩, ⟨149, true, (48727/250000)⟩, ⟨248, true, (235353/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 97, [25, 82, 96, 31, 62], ⟨347, true, (209151/1000000)⟩⟩, ⟨.polynomial 149, [26, 48, 3, 56, 44], ⟨79, true, (118403/500000)⟩⟩, ⟨.polynomial 21, [98, 60, 25, 84, 64], ⟨478, true, (193377/1000000)⟩⟩, ⟨.polynomial 98, [99, 50, 1, 85, 65], ⟨479, true, (5263/40000)⟩⟩, ⟨.polynomial 99, [6, 83, 27, 51, 44], ⟨79, true, (245033/1000000)⟩⟩, ⟨.polynomial 99, [65, 45, 7, 84, 28], ⟨179, false, (28813/100000)⟩⟩, ⟨.polynomial 150, [45, 53, 39, 61, 50], ⟨137, true, (288769/1000000)⟩⟩, ⟨.polynomial 100, [8, 41, 98, 3, 51], ⟨457, true, (6123/50000)⟩⟩]
def state50 : List Endpoint := [⟨457, true, (6123/50000)⟩, ⟨137, true, (288769/1000000)⟩, ⟨179, false, (28813/100000)⟩, ⟨79, true, (245033/1000000)⟩, ⟨479, true, (5263/40000)⟩, ⟨478, true, (193377/1000000)⟩, ⟨79, true, (118403/500000)⟩, ⟨347, true, (209151/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 133, [99, 55, 41, 42, 52], ⟨157, true, (52229/250000)⟩⟩, ⟨.polynomial 134, [53, 49, 42, 88, 56], ⟨278, false, (450681/1000000)⟩⟩, ⟨.polynomial 151, [108, 52, 33, 102, 0], ⟨38, true, (12373/100000)⟩⟩, ⟨.polynomial 23, [0, 95, 38, 99, 86], ⟨358, true, (1399/12500)⟩⟩, ⟨.polynomial 152, [91, 66, 17, 108, 59, 36, 86], ⟨178, true, (128943/500000)⟩⟩, ⟨.polynomial 153, [92, 24, 18, 107, 60, 106, 53], ⟨69, true, (14713/100000)⟩⟩, ⟨.polynomial 33, [101, 103, 94, 52, 30, 104, 65], ⟨139, true, (166613/500000)⟩⟩, ⟨.polynomial 154, [2, 53, 57, 105, 23, 47, 58], ⟨268, true, (152179/1000000)⟩⟩]
def state51 : List Endpoint := [⟨268, true, (152179/1000000)⟩, ⟨139, true, (166613/500000)⟩, ⟨69, true, (14713/100000)⟩, ⟨178, true, (128943/500000)⟩, ⟨358, true, (1399/12500)⟩, ⟨38, true, (12373/100000)⟩, ⟨278, false, (450681/1000000)⟩, ⟨157, true, (52229/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 106, [96, 17, 22, 107, 99, 49, 60], ⟨145, true, (597/2500)⟩⟩, ⟨.polynomial 155, [31, 103, 25, 9, 105, 8, 63], ⟨578, true, (21983/200000)⟩⟩, ⟨.polynomial 43, [106, 108, 25, 103, 110, 33, 55], ⟨234, true, (120593/500000)⟩⟩, ⟨.polynomial 111, [0, 6, 107, 52, 111, 101, 62], ⟨248, true, (261529/1000000)⟩⟩, ⟨.polynomial 156, [34, 109, 70, 33, 0, 23, 88], ⟨689, true, (27929/100000)⟩⟩, ⟨.polynomial 113, [69, 100, 101, 44, 116, 3, 61], ⟨59, true, (84171/500000)⟩⟩, ⟨.polynomial 140, [3, 9, 42, 64, 43, 19, 68], ⟨278, true, (26317/100000)⟩⟩, ⟨.polynomial 115, [41, 102, 103, 0, 40, 5, 63], ⟨259, true, (298661/1000000)⟩⟩]
def state52 : List Endpoint := [⟨259, true, (298661/1000000)⟩, ⟨278, true, (26317/100000)⟩, ⟨59, true, (84171/500000)⟩, ⟨689, true, (27929/100000)⟩, ⟨248, true, (261529/1000000)⟩, ⟨234, true, (120593/500000)⟩, ⟨578, true, (21983/200000)⟩, ⟨145, true, (597/2500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 47, [52, 103, 12, 19, 13, 58, 97], ⟨379, true, (130713/1000000)⟩⟩, ⟨.polynomial 157, [6, 72, 45, 0, 46, 21, 71], ⟨279, true, (118807/500000)⟩⟩, ⟨.polynomial 48, [125, 12, 115], ⟨29, true, (33313/100000)⟩⟩, ⟨.polynomial 141, [39, 124, 62], ⟨34, true, (20411/40000)⟩⟩, ⟨.polynomial 118, [40, 39, 113], ⟨13, true, (35937/125000)⟩⟩, ⟨.polynomial 119, [41, 123, 74], ⟨37, true, (394279/1000000)⟩⟩, ⟨.polynomial 50, [126, 32, 112], ⟨14, true, (80849/200000)⟩⟩, ⟨.polynomial 120, [127, 26, 27], ⟨49, true, (58701/125000)⟩⟩]
def state53 : List Endpoint := [⟨49, true, (58701/125000)⟩, ⟨14, true, (80849/200000)⟩, ⟨37, true, (394279/1000000)⟩, ⟨13, true, (35937/125000)⟩, ⟨34, true, (20411/40000)⟩, ⟨29, true, (33313/100000)⟩, ⟨279, true, (118807/500000)⟩, ⟨379, true, (130713/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨49, true, (58701/125000)⟩, ⟨14, true, (80849/200000)⟩, ⟨37, true, (394279/1000000)⟩, ⟨13, true, (35937/125000)⟩, ⟨34, true, (20411/40000)⟩, ⟨29, true, (33313/100000)⟩, ⟨279, true, (118807/500000)⟩, ⟨379, true, (130713/1000000)⟩, ⟨259, true, (298661/1000000)⟩, ⟨278, true, (26317/100000)⟩, ⟨59, true, (84171/500000)⟩, ⟨689, true, (27929/100000)⟩, ⟨248, true, (261529/1000000)⟩, ⟨234, true, (120593/500000)⟩, ⟨578, true, (21983/200000)⟩, ⟨145, true, (597/2500)⟩, ⟨268, true, (152179/1000000)⟩, ⟨139, true, (166613/500000)⟩, ⟨69, true, (14713/100000)⟩, ⟨178, true, (128943/500000)⟩, ⟨38, true, (12373/100000)⟩, ⟨278, false, (450681/1000000)⟩, ⟨157, true, (52229/250000)⟩, ⟨457, true, (6123/50000)⟩, ⟨137, true, (288769/1000000)⟩, ⟨179, false, (28813/100000)⟩, ⟨79, true, (245033/1000000)⟩, ⟨479, true, (5263/40000)⟩, ⟨478, true, (193377/1000000)⟩, ⟨347, true, (209151/1000000)⟩, ⟨57, true, (7289/40000)⟩, ⟨247, true, (28929/125000)⟩, ⟨17, true, (43649/200000)⟩, ⟨169, true, (91329/500000)⟩, ⟨168, true, (131501/1000000)⟩, ⟨149, true, (48727/250000)⟩, ⟨138, true, (29299/200000)⟩, ⟨246, true, (236817/1000000)⟩, ⟨56, true, (31567/200000)⟩, ⟨16, true, (2913/31250)⟩, ⟨36, true, (633/6250)⟩, ⟨146, true, (184661/500000)⟩, ⟨123, true, (64619/200000)⟩, ⟨235, true, (1039/2500)⟩, ⟨78, true, (381383/1000000)⟩, ⟨48, true, (30581/62500)⟩, ⟨58, true, (2861/4000)⟩, ⟨35, true, (2861/4000)⟩, ⟨15, false, (409997/1000000)⟩, ⟨167, true, (91661/500000)⟩, ⟨267, true, (64729/500000)⟩, ⟨127, true, (425273/1000000)⟩, ⟨579, true, (122621/1000000)⟩, ⟨237, true, (287/1250)⟩, ⟨157, false, (353591/1000000)⟩, ⟨378, true, (53327/500000)⟩, ⟨478, false, (75989/250000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨78, false, (522047/1000000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨349, false, (64172863771/100000000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨245, false, (151840926829/250000000000)⟩, ⟨235, false, (678817/1000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 47, 53, 54, 55, 56, 59, 60, 61, 62, 64, 65, 66, 71, 73, 74, 81, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 52, [39, 89, 34], ⟨18, true, (317717/1000000)⟩⟩, ⟨.polynomial 121, [90, 19, 12], ⟨89, true, (25971/50000)⟩⟩, ⟨.polynomial 158, [33, 89, 25], ⟨245, true, (111723/250000)⟩⟩, ⟨.polynomial 122, [69, 89, 44], ⟨246, false, (74319/200000)⟩⟩, ⟨.polynomial 56, [35, 55, 84], ⟨124, true, (149941/200000)⟩⟩, ⟨.polynomial 159, [36, 26, 61], ⟨248, false, (104641/200000)⟩⟩, ⟨.polynomial 57, [37, 12, 33], ⟨249, true, (600621/1000000)⟩⟩, ⟨.polynomial 123, [94, 64, 61], ⟨125, false, (94491/125000)⟩⟩]
def state54 : List Endpoint := [⟨125, false, (94491/125000)⟩, ⟨249, true, (600621/1000000)⟩, ⟨248, false, (104641/200000)⟩, ⟨124, true, (149941/200000)⟩, ⟨246, false, (74319/200000)⟩, ⟨245, true, (111723/250000)⟩, ⟨89, true, (25971/50000)⟩, ⟨18, true, (317717/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 58, [95, 17, 22], ⟨258, true, (93217/200000)⟩⟩, ⟨.polynomial 60, [95, 25, 43], ⟨128, true, (9417/25000)⟩⟩, ⟨.polynomial 61, [96, 95, 43], ⟨129, true, (184329/500000)⟩⟩, ⟨.polynomial 160, [68, 17, 36], ⟨129, false, (545853/1000000)⟩⟩, ⟨.polynomial 125, [41, 36, 92], ⟨134, true, (14773/25000)⟩⟩, ⟨.polynomial 126, [42, 20, 40], ⟨349, true, (471439/1000000)⟩⟩, ⟨.polynomial 62, [97, 21, 66], ⟨359, true, (173167/500000)⟩⟩, ⟨.polynomial 64, [95, 43, 34], ⟨148, true, (544263/1000000)⟩⟩]
def state55 : List Endpoint := [⟨148, true, (544263/1000000)⟩, ⟨359, true, (173167/500000)⟩, ⟨349, true, (471439/1000000)⟩, ⟨134, true, (14773/25000)⟩, ⟨129, false, (545853/1000000)⟩, ⟨129, true, (184329/500000)⟩, ⟨128, true, (9417/25000)⟩, ⟨258, true, (93217/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 127, [43, 78, 93], ⟨478, false, (294399/1000000)⟩⟩, ⟨.polynomial 127, [45, 44, 94], ⟨489, true, (13061/31250)⟩⟩, ⟨.polynomial 128, [32, 70, 95], ⟨589, true, (10173/31250)⟩⟩, ⟨.polynomial 161, [16, 87], ⟨345, true, (75177/500000)⟩⟩, ⟨.polynomial 70, [9, 77], ⟨179, true, (190153/1000000)⟩⟩, ⟨.polynomial 71, [36], ⟨134, false, (1903/2500)⟩⟩, ⟨.polynomial 71, [9], ⟨145, false, (10227/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [99, 108, 41, 117, 70, 66, 8], ⟨356, true, (437729/1000000)⟩⟩]
def state56 : List Endpoint := [⟨356, true, (437729/1000000)⟩, ⟨145, false, (10227/25000)⟩, ⟨134, false, (1903/2500)⟩, ⟨179, true, (190153/1000000)⟩, ⟨345, true, (75177/500000)⟩, ⟨589, true, (10173/31250)⟩, ⟨489, true, (13061/31250)⟩, ⟨478, false, (294399/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [100, 109, 42, 118, 26, 77, 31], ⟨367, true, (26367/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [101, 110, 43, 119, 70, 37, 7], ⟨468, true, (33491/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [102, 111, 44, 120, 72, 17, 7], ⟨568, true, (442443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [102, 109, 66, 67, 71, 82, 46], ⟨678, true, (4083/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [103, 110, 67, 68, 54, 35, 7], ⟨679, true, (170439/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [103, 109, 61, 120, 123, 25, 115], ⟨267, false, (192927/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [104, 110, 62, 121, 35, 95, 19], ⟨279, false, (3277/10000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [105, 111, 63, 122, 35, 18], ⟨347, true, (105871/500000)⟩⟩]
def state57 : List Endpoint := [⟨347, true, (105871/500000)⟩, ⟨279, false, (3277/10000)⟩, ⟨267, false, (192927/1000000)⟩, ⟨679, true, (170439/1000000)⟩, ⟨678, true, (4083/20000)⟩, ⟨568, true, (442443/1000000)⟩, ⟨468, true, (33491/100000)⟩, ⟨367, true, (26367/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [106, 112, 64, 123, 35, 10], ⟨137, false, (206593/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [107, 113, 65, 124, 53, 117, 69], ⟨378, true, (21839/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [108, 114, 66, 125, 79, 18], ⟨478, true, (198737/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,1, true⟩, [109, 115, 67, 126, 83, 12], ⟨157, false, (82687/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 1,8, true⟩, [110, 116, 68, 127, 35, 99], ⟨178, false, (73591/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [110, 11, 126, 129, 38, 36], ⟨16, true, (9631/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [109, 11, 127, 76, 85, 58], ⟨36, true, (2577/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,8, false⟩, [110, 12, 128, 77, 132, 30], ⟨268, true, (7639/50000)⟩⟩]
def state58 : List Endpoint := [⟨268, true, (7639/50000)⟩, ⟨36, true, (2577/25000)⟩, ⟨16, true, (9631/100000)⟩, ⟨178, false, (73591/200000)⟩, ⟨157, false, (82687/250000)⟩, ⟨478, true, (198737/1000000)⟩, ⟨378, true, (21839/200000)⟩, ⟨137, false, (206593/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨268, true, (7639/50000)⟩, ⟨36, true, (2577/25000)⟩, ⟨16, true, (9631/100000)⟩, ⟨178, false, (73591/200000)⟩, ⟨157, false, (82687/250000)⟩, ⟨478, true, (198737/1000000)⟩, ⟨378, true, (21839/200000)⟩, ⟨137, false, (206593/500000)⟩, ⟨347, true, (105871/500000)⟩, ⟨279, false, (3277/10000)⟩, ⟨267, false, (192927/1000000)⟩, ⟨679, true, (170439/1000000)⟩, ⟨678, true, (4083/20000)⟩, ⟨367, true, (26367/125000)⟩, ⟨356, true, (437729/1000000)⟩, ⟨134, false, (1903/2500)⟩, ⟨179, true, (190153/1000000)⟩, ⟨345, true, (75177/500000)⟩, ⟨589, true, (10173/31250)⟩, ⟨489, true, (13061/31250)⟩, ⟨478, false, (294399/1000000)⟩, ⟨148, true, (544263/1000000)⟩, ⟨349, true, (471439/1000000)⟩, ⟨134, true, (14773/25000)⟩, ⟨129, false, (545853/1000000)⟩, ⟨129, true, (184329/500000)⟩, ⟨128, true, (9417/25000)⟩, ⟨125, false, (94491/125000)⟩, ⟨249, true, (600621/1000000)⟩, ⟨248, false, (104641/200000)⟩, ⟨124, true, (149941/200000)⟩, ⟨246, false, (74319/200000)⟩, ⟨245, true, (111723/250000)⟩, ⟨89, true, (25971/50000)⟩, ⟨49, true, (58701/125000)⟩, ⟨14, true, (80849/200000)⟩, ⟨29, true, (33313/100000)⟩, ⟨379, true, (130713/1000000)⟩, ⟨259, true, (298661/1000000)⟩, ⟨59, true, (84171/500000)⟩, ⟨248, true, (261529/1000000)⟩, ⟨234, true, (120593/500000)⟩, ⟨578, true, (21983/200000)⟩, ⟨145, true, (597/2500)⟩, ⟨139, true, (166613/500000)⟩, ⟨69, true, (14713/100000)⟩, ⟨178, true, (128943/500000)⟩, ⟨38, true, (12373/100000)⟩, ⟨157, true, (52229/250000)⟩, ⟨457, true, (6123/50000)⟩, ⟨479, true, (5263/40000)⟩, ⟨57, true, (7289/40000)⟩, ⟨247, true, (28929/125000)⟩, ⟨168, true, (131501/1000000)⟩, ⟨149, true, (48727/250000)⟩, ⟨138, true, (29299/200000)⟩, ⟨246, true, (236817/1000000)⟩, ⟨146, true, (184661/500000)⟩, ⟨123, true, (64619/200000)⟩, ⟨235, true, (1039/2500)⟩, ⟨78, true, (381383/1000000)⟩, ⟨58, true, (2861/4000)⟩, ⟨167, true, (91661/500000)⟩, ⟨267, true, (64729/500000)⟩, ⟨579, true, (122621/1000000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨78, false, (522047/1000000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨349, false, (64172863771/100000000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨245, false, (151840926829/250000000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 45, 47, 48, 50, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 67, 70, 71, 74, 75, 76, 77, 81, 82, 83, 84, 86, 89, 90, 92, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [78, 42, 60, 51, 102, 59, 95], ⟨237, true, (60097/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [78, 54, 97, 3, 103, 59, 96], ⟨236, true, (137243/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [69, 14, 98, 99, 53, 63], ⟨56, true, (3997/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, false⟩, [70, 15, 99, 100, 83, 23], ⟨468, false, (501207/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,8, false⟩, [71, 16, 100, 101, 81, 50], ⟨168, false, (66349/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [80, 54, 99, 57, 41, 39, 44], ⟨79, true, (247697/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [80, 63, 99, 62, 31, 60], ⟨169, true, (92503/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [72, 69, 70, 100, 37, 59], ⟨246, true, (239389/1000000)⟩⟩]
def state59 : List Endpoint := [⟨246, true, (239389/1000000)⟩, ⟨169, true, (92503/500000)⟩, ⟨79, true, (247697/1000000)⟩, ⟨168, false, (66349/250000)⟩, ⟨468, false, (501207/1000000)⟩, ⟨56, true, (3997/25000)⟩, ⟨236, true, (137243/1000000)⟩, ⟨237, true, (60097/250000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [32, 1, 100, 101, 49, 31, 30], ⟨346, true, (340001/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [33, 2, 101, 102, 49, 30, 28], ⟨468, true, (6727/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [34, 3, 102, 103, 104, 58, 74], ⟨567, true, (23559/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [82, 57, 16, 98, 99, 96, 29], ⟨579, true, (6201/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [82, 96, 62, 17, 42, 38, 37], ⟨127, true, (17559/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [83, 97, 63, 18, 5, 13, 105], ⟨267, true, (33597/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,4, true⟩, [84, 98, 64, 19, 105, 86], ⟨347, false, (42557/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [85, 99, 65, 20, 38, 70, 59], ⟨137, true, (297643/1000000)⟩⟩]
def state60 : List Endpoint := [⟨137, true, (297643/1000000)⟩, ⟨347, false, (42557/125000)⟩, ⟨267, true, (33597/250000)⟩, ⟨127, true, (17559/40000)⟩, ⟨579, true, (6201/50000)⟩, ⟨567, true, (23559/200000)⟩, ⟨468, true, (6727/20000)⟩, ⟨346, true, (340001/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨137, true, (297643/1000000)⟩, ⟨347, false, (42557/125000)⟩, ⟨267, true, (33597/250000)⟩, ⟨127, true, (17559/40000)⟩, ⟨579, true, (6201/50000)⟩, ⟨567, true, (23559/200000)⟩, ⟨468, true, (6727/20000)⟩, ⟨346, true, (340001/1000000)⟩, ⟨169, true, (92503/500000)⟩, ⟨79, true, (247697/1000000)⟩, ⟨168, false, (66349/250000)⟩, ⟨468, false, (501207/1000000)⟩, ⟨56, true, (3997/25000)⟩, ⟨236, true, (137243/1000000)⟩, ⟨237, true, (60097/250000)⟩, ⟨36, true, (2577/25000)⟩, ⟨16, true, (9631/100000)⟩, ⟨178, false, (73591/200000)⟩, ⟨157, false, (82687/250000)⟩, ⟨478, true, (198737/1000000)⟩, ⟨378, true, (21839/200000)⟩, ⟨137, false, (206593/500000)⟩, ⟨347, true, (105871/500000)⟩, ⟨279, false, (3277/10000)⟩, ⟨267, false, (192927/1000000)⟩, ⟨679, true, (170439/1000000)⟩, ⟨678, true, (4083/20000)⟩, ⟨367, true, (26367/125000)⟩, ⟨356, true, (437729/1000000)⟩, ⟨134, false, (1903/2500)⟩, ⟨179, true, (190153/1000000)⟩, ⟨345, true, (75177/500000)⟩, ⟨125, false, (94491/125000)⟩, ⟨249, true, (600621/1000000)⟩, ⟨248, false, (104641/200000)⟩, ⟨246, false, (74319/200000)⟩, ⟨245, true, (111723/250000)⟩, ⟨89, true, (25971/50000)⟩, ⟨14, true, (80849/200000)⟩, ⟨379, true, (130713/1000000)⟩, ⟨259, true, (298661/1000000)⟩, ⟨59, true, (84171/500000)⟩, ⟨234, true, (120593/500000)⟩, ⟨145, true, (597/2500)⟩, ⟨69, true, (14713/100000)⟩, ⟨178, true, (128943/500000)⟩, ⟨38, true, (12373/100000)⟩, ⟨457, true, (6123/50000)⟩, ⟨479, true, (5263/40000)⟩, ⟨247, true, (28929/125000)⟩, ⟨168, true, (131501/1000000)⟩, ⟨146, true, (184661/500000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨234, false, (566077036189/1000000000000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 43, 44, 45, 47, 48, 49, 51, 53, 54, 55, 57, 59, 61, 62, 63, 65, 66, 68, 69, 73, 81, 82, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [56, 68, 48, 19, 51, 50, 8], ⟨167, true, (194607/1000000)⟩⟩, ⟨.polynomial 75, [82, 6], ⟨35, true, (143529/200000)⟩⟩, ⟨.polynomial 76, [83, 7], ⟨58, true, (143529/200000)⟩⟩, ⟨.polynomial 80, [88, 84, 5], ⟨27, true, (80097/250000)⟩⟩, ⟨.polynomial 162, [19, 87, 11], ⟨34, true, (536081/1000000)⟩⟩, ⟨.polynomial 81, [20, 86, 32], ⟨37, true, (50877/125000)⟩⟩, ⟨.polynomial 82, [89, 86, 12], ⟨48, true, (10447/20000)⟩⟩, ⟨.polynomial 2, [23, 87, 57], ⟨18, true, (320811/1000000)⟩⟩]
def state61 : List Endpoint := [⟨18, true, (320811/1000000)⟩, ⟨48, true, (10447/20000)⟩, ⟨37, true, (50877/125000)⟩, ⟨34, true, (536081/1000000)⟩, ⟨27, true, (80097/250000)⟩, ⟨58, true, (143529/200000)⟩, ⟨35, true, (143529/200000)⟩, ⟨167, true, (194607/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 84, [89, 88, 34], ⟨78, true, (7803/20000)⟩⟩, ⟨.polynomial 3, [23, 87, 83], ⟨235, true, (106597/250000)⟩⟩, ⟨.polynomial 85, [23, 87, 83], ⟨123, true, (323243/1000000)⟩⟩, ⟨.polynomial 86, [60, 14, 82], ⟨124, true, (763407/1000000)⟩⟩, ⟨.polynomial 86, [71, 15, 83], ⟨247, false, (150971/500000)⟩⟩, ⟨.polynomial 4, [90, 89, 21], ⟨129, true, (185503/500000)⟩⟩, ⟨.polynomial 88, [36, 14, 85], ⟨134, true, (120477/200000)⟩⟩, ⟨.polynomial 163, [62, 85, 20], ⟨456, true, (66651/200000)⟩⟩]
def state62 : List Endpoint := [⟨456, true, (66651/200000)⟩, ⟨134, true, (120477/200000)⟩, ⟨129, true, (185503/500000)⟩, ⟨247, false, (150971/500000)⟩, ⟨124, true, (763407/1000000)⟩, ⟨123, true, (323243/1000000)⟩, ⟨235, true, (106597/250000)⟩, ⟨78, true, (7803/20000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 90, [87, 86, 15], ⟨146, true, (380607/1000000)⟩⟩, ⟨.polynomial 91, [88, 36, 62], ⟨148, true, (549623/1000000)⟩⟩, ⟨.polynomial 144, [88, 66, 43], ⟨469, true, (197507/500000)⟩⟩, ⟨.polynomial 129, [38, 67, 87], ⟨489, true, (26457/62500)⟩⟩, ⟨.polynomial 92, [18, 100, 66, 32, 82], ⟨36, true, (2073/20000)⟩⟩, ⟨.polynomial 164, [63, 7, 10, 54, 80], ⟨239, true, (68023/200000)⟩⟩, ⟨.polynomial 165, [58, 8, 10, 62, 80], ⟨125, true, (130963/250000)⟩⟩, ⟨.polynomial 130, [11, 25, 72, 100, 75], ⟨246, true, (31321/125000)⟩⟩]
def state63 : List Endpoint := [⟨246, true, (31321/125000)⟩, ⟨125, true, (130963/250000)⟩, ⟨239, true, (68023/200000)⟩, ⟨36, true, (2073/20000)⟩, ⟨489, true, (26457/62500)⟩, ⟨469, true, (197507/500000)⟩, ⟨148, true, (549623/1000000)⟩, ⟨146, true, (380607/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 11, [13, 99, 103, 9, 84], ⟨138, true, (15207/100000)⟩⟩, ⟨.polynomial 166, [107, 7, 18, 96, 90], ⟨478, true, (206123/1000000)⟩⟩, ⟨.polynomial 94, [68, 8, 14, 101, 55], ⟨248, true, (267417/1000000)⟩⟩, ⟨.polynomial 167, [16, 9, 15, 2, 56], ⟨128, true, (385907/1000000)⟩⟩, ⟨.polynomial 20, [16, 97, 14, 71, 60], ⟨149, true, (105561/500000)⟩⟩, ⟨.polynomial 168, [1, 0, 15, 11, 88], ⟨189, true, (21389/62500)⟩⟩, ⟨.polynomial 147, [103, 12, 5, 13, 59], ⟨168, true, (71593/500000)⟩⟩, ⟨.polynomial 169, [114, 0, 111, 14, 42], ⟨16, true, (9719/100000)⟩⟩]
def state64 : List Endpoint := [⟨16, true, (9719/100000)⟩, ⟨168, true, (71593/500000)⟩, ⟨189, true, (21389/62500)⟩, ⟨149, true, (105561/500000)⟩, ⟨128, true, (385907/1000000)⟩, ⟨248, true, (267417/1000000)⟩, ⟨478, true, (206123/1000000)⟩, ⟨138, true, (15207/100000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 148, [109, 13, 108, 15, 67], ⟨169, true, (48529/250000)⟩⟩, ⟨.polynomial 96, [29, 104, 115, 36, 20], ⟨17, true, (7309/31250)⟩⟩, ⟨.polynomial 96, [30, 105, 116, 37, 88], ⟨247, true, (237253/1000000)⟩⟩, ⟨.polynomial 132, [31, 39, 44, 113, 58], ⟨57, true, (47887/250000)⟩⟩, ⟨.polynomial 97, [30, 107, 118, 36, 90], ⟨347, true, (110081/500000)⟩⟩, ⟨.polynomial 149, [31, 67, 3, 76, 58], ⟨79, true, (32663/125000)⟩⟩, ⟨.polynomial 98, [120, 68, 0, 109, 92], ⟨479, true, (35263/250000)⟩⟩, ⟨.polynomial 99, [5, 107, 30, 69, 92], ⟨178, true, (136231/500000)⟩⟩]
def state65 : List Endpoint := [⟨178, true, (136231/500000)⟩, ⟨479, true, (35263/250000)⟩, ⟨79, true, (32663/125000)⟩, ⟨347, true, (110081/500000)⟩, ⟨57, true, (47887/250000)⟩, ⟨247, true, (237253/1000000)⟩, ⟨17, true, (7309/31250)⟩, ⟨169, true, (48529/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨178, true, (136231/500000)⟩, ⟨479, true, (35263/250000)⟩, ⟨347, true, (110081/500000)⟩, ⟨57, true, (47887/250000)⟩, ⟨247, true, (237253/1000000)⟩, ⟨17, true, (7309/31250)⟩, ⟨169, true, (48529/250000)⟩, ⟨16, true, (9719/100000)⟩, ⟨168, true, (71593/500000)⟩, ⟨189, true, (21389/62500)⟩, ⟨149, true, (105561/500000)⟩, ⟨128, true, (385907/1000000)⟩, ⟨248, true, (267417/1000000)⟩, ⟨478, true, (206123/1000000)⟩, ⟨246, true, (31321/125000)⟩, ⟨125, true, (130963/250000)⟩, ⟨239, true, (68023/200000)⟩, ⟨36, true, (2073/20000)⟩, ⟨489, true, (26457/62500)⟩, ⟨469, true, (197507/500000)⟩, ⟨148, true, (549623/1000000)⟩, ⟨146, true, (380607/1000000)⟩, ⟨456, true, (66651/200000)⟩, ⟨134, true, (120477/200000)⟩, ⟨129, true, (185503/500000)⟩, ⟨124, true, (763407/1000000)⟩, ⟨123, true, (323243/1000000)⟩, ⟨235, true, (106597/250000)⟩, ⟨78, true, (7803/20000)⟩, ⟨18, true, (320811/1000000)⟩, ⟨48, true, (10447/20000)⟩, ⟨34, true, (536081/1000000)⟩, ⟨58, true, (143529/200000)⟩, ⟨35, true, (143529/200000)⟩, ⟨347, false, (42557/125000)⟩, ⟨267, true, (33597/250000)⟩, ⟨127, true, (17559/40000)⟩, ⟨579, true, (6201/50000)⟩, ⟨168, false, (66349/250000)⟩, ⟨236, true, (137243/1000000)⟩, ⟨237, true, (60097/250000)⟩, ⟨178, false, (73591/200000)⟩, ⟨157, false, (82687/250000)⟩, ⟨378, true, (21839/200000)⟩, ⟨137, false, (206593/500000)⟩, ⟨279, false, (3277/10000)⟩, ⟨267, false, (192927/1000000)⟩, ⟨356, true, (437729/1000000)⟩, ⟨134, false, (1903/2500)⟩, ⟨179, true, (190153/1000000)⟩, ⟨345, true, (75177/500000)⟩, ⟨248, false, (104641/200000)⟩, ⟨89, true, (25971/50000)⟩, ⟨14, true, (80849/200000)⟩, ⟨379, true, (130713/1000000)⟩, ⟨259, true, (298661/1000000)⟩, ⟨59, true, (84171/500000)⟩, ⟨69, true, (14713/100000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨79, false, (352121/1000000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨49, false, (2404838927/4000000000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (95141016861/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 37, 38, 41, 42, 43, 44, 50, 53, 54, 57, 58, 60, 61, 63, 64, 68, 69, 70, 71, 74, 77, 78, 79, 80, 81, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 99, [59, 41, 5, 73, 28], ⟨179, false, (138169/500000)⟩⟩, ⟨.polynomial 170, [41, 1, 37, 44, 45], ⟨278, true, (137263/500000)⟩⟩, ⟨.polynomial 150, [42, 51, 38, 56, 47], ⟨137, true, (314587/1000000)⟩⟩, ⟨.polynomial 150, [48, 47, 39, 57, 52], ⟨237, false, (410309/1000000)⟩⟩, ⟨.polynomial 100, [8, 41, 87, 5, 49], ⟨457, true, (129819/1000000)⟩⟩, ⟨.polynomial 133, [88, 54, 41, 42, 50], ⟨157, true, (220097/1000000)⟩⟩, ⟨.polynomial 134, [42, 79, 4, 55, 51], ⟨178, true, (283877/1000000)⟩⟩, ⟨.polynomial 134, [52, 48, 43, 80, 56], ⟨278, false, (209711/500000)⟩⟩]
def state66 : List Endpoint := [⟨278, false, (209711/500000)⟩, ⟨178, true, (283877/1000000)⟩, ⟨157, true, (220097/1000000)⟩, ⟨457, true, (129819/1000000)⟩, ⟨237, false, (410309/1000000)⟩, ⟨137, true, (314587/1000000)⟩, ⟨278, true, (137263/500000)⟩, ⟨179, false, (138169/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 171, [5, 81, 51, 57, 49], ⟨379, true, (135941/1000000)⟩⟩, ⟨.polynomial 151, [98, 52, 37, 93, 1], ⟨38, true, (8503/62500)⟩⟩, ⟨.polynomial 136, [0, 28, 62, 90, 79], ⟨389, true, (1519/10000)⟩⟩, ⟨.polynomial 172, [95, 31, 22, 91, 62], ⟨138, true, (166291/1000000)⟩⟩, ⟨.polynomial 173, [28, 61, 36, 3, 57], ⟨139, true, (175631/500000)⟩⟩, ⟨.polynomial 174, [62, 44, 4, 66, 0, 100, 81], ⟨137, true, (157647/500000)⟩⟩, ⟨.polynomial 137, [57, 70, 87, 47, 3, 17, 81], ⟨379, true, (34207/250000)⟩⟩, ⟨.polynomial 175, [98, 72, 52, 105, 70, 101, 60], ⟨56, true, (16171/100000)⟩⟩]
def state67 : List Endpoint := [⟨56, true, (16171/100000)⟩, ⟨379, true, (34207/250000)⟩, ⟨137, true, (157647/500000)⟩, ⟨139, true, (175631/500000)⟩, ⟨138, true, (166291/1000000)⟩, ⟨389, true, (1519/10000)⟩, ⟨38, true, (8503/62500)⟩, ⟨379, true, (135941/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 153, [89, 23, 25, 102, 65, 101, 57], ⟨69, true, (159121/1000000)⟩⟩, ⟨.polynomial 176, [67, 102, 39, 7, 64, 47, 84], ⟨346, true, (86243/250000)⟩⟩, ⟨.polynomial 154, [11, 57, 61, 100, 6, 53, 62], ⟨268, true, (34591/200000)⟩⟩, ⟨.polynomial 177, [5, 100, 68, 58, 4, 101, 65], ⟨139, true, (353213/1000000)⟩⟩, ⟨.polynomial 106, [94, 24, 30, 103, 97, 56, 65], ⟨145, true, (125913/500000)⟩⟩, ⟨.polynomial 155, [41, 100, 9, 16, 101, 15, 69], ⟨578, true, (122401/1000000)⟩⟩, ⟨.polynomial 43, [102, 104, 34, 100, 106, 43, 60], ⟨234, true, (259669/1000000)⟩⟩, ⟨.polynomial 44, [0, 29, 46, 104, 49, 42, 88], ⟨369, true, (280739/1000000)⟩⟩]
def state68 : List Endpoint := [⟨369, true, (280739/1000000)⟩, ⟨234, true, (259669/1000000)⟩, ⟨578, true, (122401/1000000)⟩, ⟨145, true, (125913/500000)⟩, ⟨139, true, (353213/1000000)⟩, ⟨268, true, (34591/200000)⟩, ⟨346, true, (86243/250000)⟩, ⟨69, true, (159121/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 140, [1, 17, 49, 67, 50, 37, 72], ⟨278, true, (7347/25000)⟩⟩, ⟨.polynomial 178, [39, 98, 44, 0, 106, 38, 89], ⟨678, true, (210923/1000000)⟩⟩, ⟨.polynomial 115, [41, 99, 100, 1, 50, 4, 67], ⟨259, true, (20631/62500)⟩⟩, ⟨.polynomial 179, [80, 100, 56, 28, 57, 76, 90], ⟨79, true, (261311/1000000)⟩⟩, ⟨.polynomial 157, [5, 77, 53, 13, 54, 29, 73], ⟨134, true, (608563/1000000)⟩⟩, ⟨.polynomial 157, [6, 78, 54, 14, 55, 30, 77], ⟨279, true, (261989/1000000)⟩⟩, ⟨.polynomial 157, [78, 75, 7, 79, 56, 31, 55], ⟨379, false, (202349/1000000)⟩⟩, ⟨.polynomial 180, [8, 104, 111, 1, 115, 32, 0], ⟨248, true, (152291/500000)⟩⟩]
def state69 : List Endpoint := [⟨248, true, (152291/500000)⟩, ⟨379, false, (202349/1000000)⟩, ⟨279, true, (261989/1000000)⟩, ⟨134, true, (608563/1000000)⟩, ⟨79, true, (261311/1000000)⟩, ⟨259, true, (20631/62500)⟩, ⟨678, true, (210923/1000000)⟩, ⟨278, true, (7347/25000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨248, true, (152291/500000)⟩, ⟨134, true, (608563/1000000)⟩, ⟨79, true, (261311/1000000)⟩, ⟨259, true, (20631/62500)⟩, ⟨678, true, (210923/1000000)⟩, ⟨278, true, (7347/25000)⟩, ⟨369, true, (280739/1000000)⟩, ⟨234, true, (259669/1000000)⟩, ⟨578, true, (122401/1000000)⟩, ⟨145, true, (125913/500000)⟩, ⟨139, true, (353213/1000000)⟩, ⟨268, true, (34591/200000)⟩, ⟨346, true, (86243/250000)⟩, ⟨69, true, (159121/1000000)⟩, ⟨56, true, (16171/100000)⟩, ⟨137, true, (157647/500000)⟩, ⟨138, true, (166291/1000000)⟩, ⟨389, true, (1519/10000)⟩, ⟨38, true, (8503/62500)⟩, ⟨278, false, (209711/500000)⟩, ⟨178, true, (283877/1000000)⟩, ⟨157, true, (220097/1000000)⟩, ⟨457, true, (129819/1000000)⟩, ⟨237, false, (410309/1000000)⟩, ⟨179, false, (138169/500000)⟩, ⟨479, true, (35263/250000)⟩, ⟨347, true, (110081/500000)⟩, ⟨57, true, (47887/250000)⟩, ⟨247, true, (237253/1000000)⟩, ⟨17, true, (7309/31250)⟩, ⟨169, true, (48529/250000)⟩, ⟨16, true, (9719/100000)⟩, ⟨168, true, (71593/500000)⟩, ⟨149, true, (105561/500000)⟩, ⟨128, true, (385907/1000000)⟩, ⟨478, true, (206123/1000000)⟩, ⟨246, true, (31321/125000)⟩, ⟨36, true, (2073/20000)⟩, ⟨146, true, (380607/1000000)⟩, ⟨124, true, (763407/1000000)⟩, ⟨123, true, (323243/1000000)⟩, ⟨235, true, (106597/250000)⟩, ⟨48, true, (10447/20000)⟩, ⟨58, true, (143529/200000)⟩, ⟨35, true, (143529/200000)⟩, ⟨347, false, (42557/125000)⟩, ⟨127, true, (17559/40000)⟩, ⟨579, true, (6201/50000)⟩, ⟨157, false, (82687/250000)⟩, ⟨179, true, (190153/1000000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨13, false, (5239477947/12500000000)⟩, ⟨29, false, (1338975766923/2750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 49, 53, 57, 58, 59, 62, 64, 65, 66, 68, 69, 74, 81, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 181, [39, 63, 34, 25, 0, 49, 54], ⟨279, true, (65749/250000)⟩⟩, ⟨.polynomial 182, [2, 64, 17, 26, 71, 50, 55], ⟨379, true, (70097/500000)⟩⟩, ⟨.polynomial 48, [81, 15, 73], ⟨29, true, (345121/1000000)⟩⟩, ⟨.polynomial 141, [40, 81, 15], ⟨34, true, (270811/500000)⟩⟩, ⟨.polynomial 118, [41, 35, 72], ⟨13, true, (3673/12500)⟩⟩, ⟨.polynomial 50, [82, 34, 71], ⟨14, true, (26243/62500)⟩⟩, ⟨.polynomial 183, [33, 64, 14], ⟨78, false, (520811/1000000)⟩⟩, ⟨.polynomial 52, [38, 82, 39], ⟨18, true, (5209/15625)⟩⟩]
def state70 : List Endpoint := [⟨18, true, (5209/15625)⟩, ⟨78, false, (520811/1000000)⟩, ⟨14, true, (26243/62500)⟩, ⟨13, true, (3673/12500)⟩, ⟨34, true, (270811/500000)⟩, ⟨29, true, (345121/1000000)⟩, ⟨379, true, (70097/500000)⟩, ⟨279, true, (65749/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 53, [84, 83, 12], ⟨78, true, (396923/1000000)⟩⟩, ⟨.polynomial 184, [32, 37, 54], ⟨234, false, (64189/125000)⟩⟩, ⟨.polynomial 158, [38, 83, 32], ⟨245, true, (57509/125000)⟩⟩, ⟨.polynomial 122, [67, 83, 49], ⟨246, false, (36031/100000)⟩⟩, ⟨.polynomial 56, [40, 58, 78], ⟨124, true, (192307/250000)⟩⟩, ⟨.polynomial 57, [41, 12, 38], ⟨249, true, (641301/1000000)⟩⟩, ⟨.polynomial 123, [87, 64, 62], ⟨125, false, (146617/200000)⟩⟩, ⟨.polynomial 58, [88, 20, 23], ⟨258, true, (509281/1000000)⟩⟩]
def state71 : List Endpoint := [⟨258, true, (509281/1000000)⟩, ⟨125, false, (146617/200000)⟩, ⟨249, true, (641301/1000000)⟩, ⟨124, true, (192307/250000)⟩, ⟨246, false, (36031/100000)⟩, ⟨245, true, (57509/125000)⟩, ⟨234, false, (64189/125000)⟩, ⟨78, true, (396923/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 60, [88, 27, 48], ⟨128, true, (409141/1000000)⟩⟩, ⟨.polynomial 61, [89, 88, 47], ⟨129, true, (95029/250000)⟩⟩, ⟨.polynomial 185, [68, 37, 38], ⟨128, false, (315441/500000)⟩⟩, ⟨.polynomial 160, [69, 18, 43], ⟨129, false, (508679/1000000)⟩⟩, ⟨.polynomial 125, [46, 35, 86], ⟨134, true, (78557/125000)⟩⟩, ⟨.polynomial 126, [47, 19, 46], ⟨349, true, (15669/31250)⟩⟩, ⟨.polynomial 62, [91, 20, 69], ⟨359, true, (178607/500000)⟩⟩, ⟨.polynomial 64, [89, 58, 43], ⟨148, true, (583/1000)⟩⟩]
def state72 : List Endpoint := [⟨148, true, (583/1000)⟩, ⟨359, true, (178607/500000)⟩, ⟨349, true, (15669/31250)⟩, ⟨134, true, (78557/125000)⟩, ⟨129, false, (508679/1000000)⟩, ⟨128, false, (315441/500000)⟩, ⟨129, true, (95029/250000)⟩, ⟨128, true, (409141/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 127, [59, 49, 87], ⟨489, true, (17607/40000)⟩⟩, ⟨.polynomial 128, [33, 72, 88], ⟨589, true, (339421/1000000)⟩⟩, ⟨.polynomial 70, [8, 76], ⟨179, true, (196063/1000000)⟩⟩, ⟨.polynomial 71, [36], ⟨134, false, (374087/500000)⟩⟩, ⟨.polynomial 71, [7], ⟨145, false, (46443/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [91, 100, 42, 108, 73, 70, 6], ⟨356, true, (56083/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [92, 101, 43, 109, 72, 30, 5], ⟨468, true, (14883/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [93, 102, 44, 110, 74, 15, 5], ⟨568, true, (233587/500000)⟩⟩]
def state73 : List Endpoint := [⟨568, true, (233587/500000)⟩, ⟨468, true, (14883/40000)⟩, ⟨356, true, (56083/125000)⟩, ⟨145, false, (46443/125000)⟩, ⟨134, false, (374087/500000)⟩, ⟨179, true, (196063/1000000)⟩, ⟨589, true, (339421/1000000)⟩, ⟨489, true, (17607/40000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [94, 103, 45, 111, 23, 37, 95], ⟨678, true, (108349/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [94, 101, 64, 70, 35, 31, 6], ⟨679, true, (180881/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [94, 100, 63, 111, 113, 22, 106], ⟨267, false, (92991/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [95, 101, 64, 112, 32, 90, 17], ⟨279, false, (323191/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [96, 102, 65, 113, 32, 15], ⟨347, true, (224987/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [97, 103, 66, 114, 32, 9], ⟨137, false, (8079/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [98, 104, 67, 115, 56, 108, 54], ⟨378, true, (11537/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [99, 105, 68, 116, 81, 15], ⟨478, true, (212541/1000000)⟩⟩]
def state74 : List Endpoint := [⟨478, true, (212541/1000000)⟩, ⟨378, true, (11537/100000)⟩, ⟨137, false, (8079/20000)⟩, ⟨347, true, (224987/1000000)⟩, ⟨279, false, (323191/1000000)⟩, ⟨267, false, (92991/500000)⟩, ⟨679, true, (180881/1000000)⟩, ⟨678, true, (108349/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨478, true, (212541/1000000)⟩, ⟨378, true, (11537/100000)⟩, ⟨137, false, (8079/20000)⟩, ⟨347, true, (224987/1000000)⟩, ⟨279, false, (323191/1000000)⟩, ⟨267, false, (92991/500000)⟩, ⟨679, true, (180881/1000000)⟩, ⟨678, true, (108349/500000)⟩, ⟨568, true, (233587/500000)⟩, ⟨468, true, (14883/40000)⟩, ⟨356, true, (56083/125000)⟩, ⟨145, false, (46443/125000)⟩, ⟨134, false, (374087/500000)⟩, ⟨179, true, (196063/1000000)⟩, ⟨589, true, (339421/1000000)⟩, ⟨349, true, (15669/31250)⟩, ⟨134, true, (78557/125000)⟩, ⟨129, false, (508679/1000000)⟩, ⟨128, false, (315441/500000)⟩, ⟨129, true, (95029/250000)⟩, ⟨128, true, (409141/1000000)⟩, ⟨125, false, (146617/200000)⟩, ⟨249, true, (641301/1000000)⟩, ⟨124, true, (192307/250000)⟩, ⟨246, false, (36031/100000)⟩, ⟨245, true, (57509/125000)⟩, ⟨234, false, (64189/125000)⟩, ⟨78, true, (396923/1000000)⟩, ⟨18, true, (5209/15625)⟩, ⟨78, false, (520811/1000000)⟩, ⟨14, true, (26243/62500)⟩, ⟨379, true, (70097/500000)⟩, ⟨248, true, (152291/500000)⟩, ⟨259, true, (20631/62500)⟩, ⟨369, true, (280739/1000000)⟩, ⟨234, true, (259669/1000000)⟩, ⟨578, true, (122401/1000000)⟩, ⟨145, true, (125913/500000)⟩, ⟨139, true, (353213/1000000)⟩, ⟨268, true, (34591/200000)⟩, ⟨56, true, (16171/100000)⟩, ⟨138, true, (166291/1000000)⟩, ⟨389, true, (1519/10000)⟩, ⟨38, true, (8503/62500)⟩, ⟨178, true, (283877/1000000)⟩, ⟨157, true, (220097/1000000)⟩, ⟨457, true, (129819/1000000)⟩, ⟨479, true, (35263/250000)⟩, ⟨57, true, (47887/250000)⟩, ⟨247, true, (237253/1000000)⟩, ⟨17, true, (7309/31250)⟩, ⟨168, true, (71593/500000)⟩, ⟨149, true, (105561/500000)⟩, ⟨246, true, (31321/125000)⟩, ⟨146, true, (380607/1000000)⟩, ⟨123, true, (323243/1000000)⟩, ⟨235, true, (106597/250000)⟩, ⟨58, true, (143529/200000)⟩, ⟨35, true, (143529/200000)⟩, ⟨579, true, (6201/50000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨18, false, (483659/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨48, false, (697147/1000000)⟩, ⟨14, false, (483659/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 40, 43, 46, 47, 48, 49, 50, 51, 54, 56, 57, 58, 60, 61, 62, 65, 67, 68, 69, 72, 73, 76, 78, 80, 81, 83, 84, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 1,8, true⟩, [70, 74, 50, 85, 28, 64], ⟨178, false, (22809/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [70, 10, 84, 87, 31, 29], ⟨16, true, (50243/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [70, 10, 85, 42, 60, 45], ⟨36, true, (106307/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [71, 39, 30, 51, 91, 59, 85], ⟨237, true, (251523/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [71, 55, 87, 2, 92, 59, 86], ⟨236, true, (17159/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [34, 12, 88, 89, 53, 62], ⟨56, true, (10147/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [72, 60, 86, 59, 25, 58], ⟨169, true, (24629/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [24, 0, 86, 87, 30, 29], ⟨246, true, (128941/500000)⟩⟩]
def state75 : List Endpoint := [⟨246, true, (128941/500000)⟩, ⟨169, true, (24629/125000)⟩, ⟨56, true, (10147/62500)⟩, ⟨236, true, (17159/125000)⟩, ⟨237, true, (251523/1000000)⟩, ⟨36, true, (106307/1000000)⟩, ⟨16, true, (50243/500000)⟩, ⟨178, false, (22809/62500)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [25, 1, 87, 88, 43, 24, 23], ⟨346, true, (371289/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [26, 2, 88, 89, 91, 50, 51], ⟨368, true, (7323/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [27, 3, 89, 90, 91, 55, 69], ⟨567, true, (121907/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [75, 55, 11, 85, 86, 83, 25], ⟨579, true, (7867/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [75, 83, 59, 12, 35, 32, 31], ⟨127, true, (457733/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,6, true⟩, [76, 84, 60, 13, 5, 52, 92], ⟨267, true, (144277/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [77, 85, 61, 14, 30, 55, 52], ⟨137, true, (325663/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [78, 86, 62, 15, 6, 5, 49], ⟨367, true, (45939/200000)⟩⟩]
def state76 : List Endpoint := [⟨367, true, (45939/200000)⟩, ⟨137, true, (325663/1000000)⟩, ⟨267, true, (144277/1000000)⟩, ⟨127, true, (457733/1000000)⟩, ⟨579, true, (7867/62500)⟩, ⟨567, true, (121907/1000000)⟩, ⟨368, true, (7323/62500)⟩, ⟨346, true, (371289/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨367, true, (45939/200000)⟩, ⟨137, true, (325663/1000000)⟩, ⟨267, true, (144277/1000000)⟩, ⟨127, true, (457733/1000000)⟩, ⟨579, true, (7867/62500)⟩, ⟨567, true, (121907/1000000)⟩, ⟨368, true, (7323/62500)⟩, ⟨169, true, (24629/125000)⟩, ⟨56, true, (10147/62500)⟩, ⟨236, true, (17159/125000)⟩, ⟨237, true, (251523/1000000)⟩, ⟨36, true, (106307/1000000)⟩, ⟨178, false, (22809/62500)⟩, ⟨478, true, (212541/1000000)⟩, ⟨378, true, (11537/100000)⟩, ⟨137, false, (8079/20000)⟩, ⟨347, true, (224987/1000000)⟩, ⟨279, false, (323191/1000000)⟩, ⟨267, false, (92991/500000)⟩, ⟨679, true, (180881/1000000)⟩, ⟨356, true, (56083/125000)⟩, ⟨145, false, (46443/125000)⟩, ⟨134, false, (374087/500000)⟩, ⟨179, true, (196063/1000000)⟩, ⟨128, false, (315441/500000)⟩, ⟨125, false, (146617/200000)⟩, ⟨246, false, (36031/100000)⟩, ⟨245, true, (57509/125000)⟩, ⟨234, false, (64189/125000)⟩, ⟨78, false, (520811/1000000)⟩, ⟨379, true, (70097/500000)⟩, ⟨248, true, (152291/500000)⟩, ⟨259, true, (20631/62500)⟩, ⟨578, true, (122401/1000000)⟩, ⟨145, true, (125913/500000)⟩, ⟨178, true, (283877/1000000)⟩, ⟨457, true, (129819/1000000)⟩, ⟨479, true, (35263/250000)⟩, ⟨247, true, (237253/1000000)⟩, ⟨168, true, (71593/500000)⟩, ⟨146, true, (380607/1000000)⟩, ⟨127, false, (495337/1000000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨489, false, (259486942151/500000000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨58, false, (1304311313/1562500000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 34, 37, 40, 41, 42, 45, 47, 48, 49, 52, 53, 60, 62, 63, 65, 67, 70, 76, 77, 78, 79, 80, 81, 82, 84, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [44, 49, 37, 13, 40, 39, 7], ⟨167, true, (207783/1000000)⟩⟩, ⟨.polynomial 80, [64, 62, 3], ⟨27, true, (330277/1000000)⟩⟩, ⟨.polynomial 81, [13, 63, 2], ⟨37, true, (214501/500000)⟩⟩, ⟨.polynomial 186, [51, 11, 63], ⟨568, false, (36213/62500)⟩⟩, ⟨.polynomial 3, [14, 62, 58], ⟨235, true, (437523/1000000)⟩⟩, ⟨.polynomial 85, [14, 62, 58], ⟨123, true, (40409/125000)⟩⟩, ⟨.polynomial 86, [44, 9, 58], ⟨124, true, (393993/500000)⟩⟩, ⟨.polynomial 86, [54, 10, 59], ⟨247, false, (17699/62500)⟩⟩]
def state77 : List Endpoint := [⟨247, false, (17699/62500)⟩, ⟨124, true, (393993/500000)⟩, ⟨123, true, (40409/125000)⟩, ⟨235, true, (437523/1000000)⟩, ⟨568, false, (36213/62500)⟩, ⟨37, true, (214501/500000)⟩, ⟨27, true, (330277/1000000)⟩, ⟨167, true, (207783/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 4, [65, 64, 15], ⟨129, true, (47879/125000)⟩⟩, ⟨.polynomial 88, [25, 10, 61], ⟨134, true, (12873/20000)⟩⟩, ⟨.polynomial 89, [64, 40, 14], ⟨359, true, (179533/500000)⟩⟩, ⟨.polynomial 163, [47, 62, 16], ⟨456, true, (172363/500000)⟩⟩, ⟨.polynomial 90, [64, 63, 11], ⟨146, true, (393783/1000000)⟩⟩, ⟨.polynomial 91, [65, 26, 48], ⟨148, true, (294709/500000)⟩⟩, ⟨.polynomial 144, [65, 51, 33], ⟨469, true, (414933/1000000)⟩⟩, ⟨.polynomial 129, [28, 52, 64], ⟨489, true, (446593/1000000)⟩⟩]
def state78 : List Endpoint := [⟨489, true, (446593/1000000)⟩, ⟨469, true, (414933/1000000)⟩, ⟨148, true, (294709/500000)⟩, ⟨146, true, (393783/1000000)⟩, ⟨456, true, (172363/500000)⟩, ⟨359, true, (179533/500000)⟩, ⟨134, true, (12873/20000)⟩, ⟨129, true, (47879/125000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 5, [49, 20, 65], ⟨589, true, (341273/1000000)⟩⟩, ⟨.polynomial 187, [11, 48, 76, 10, 41], ⟨234, true, (27223/100000)⟩⟩, ⟨.polynomial 188, [13, 9, 12, 50, 43], ⟨239, true, (187083/500000)⟩⟩, ⟨.polynomial 189, [13, 21, 29, 76, 60], ⟨236, true, (141383/1000000)⟩⟩, ⟨.polynomial 165, [47, 11, 13, 52, 66], ⟨125, true, (580433/1000000)⟩⟩, ⟨.polynomial 130, [14, 23, 59, 78, 62], ⟨246, true, (274061/1000000)⟩⟩, ⟨.polynomial 11, [16, 77, 81, 12, 50], ⟨138, true, (35023/200000)⟩⟩, ⟨.polynomial 94, [5, 9, 16, 78, 45], ⟨248, true, (312413/1000000)⟩⟩]
def state79 : List Endpoint := [⟨248, true, (312413/1000000)⟩, ⟨138, true, (35023/200000)⟩, ⟨246, true, (274061/1000000)⟩, ⟨125, true, (580433/1000000)⟩, ⟨236, true, (141383/1000000)⟩, ⟨239, true, (187083/500000)⟩, ⟨234, true, (27223/100000)⟩, ⟨589, true, (341273/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 167, [18, 10, 17, 1, 46], ⟨128, true, (439109/1000000)⟩⟩, ⟨.polynomial 190, [4, 12, 82, 59, 72], ⟨156, true, (302169/1000000)⟩⟩, ⟨.polynomial 20, [19, 76, 17, 60, 51], ⟨149, true, (115771/500000)⟩⟩, ⟨.polynomial 146, [2, 50, 18, 62, 68], ⟨189, true, (196661/500000)⟩⟩, ⟨.polynomial 148, [85, 13, 84, 15, 54], ⟨169, true, (104369/500000)⟩⟩, ⟨.polynomial 96, [27, 81, 91, 32, 21], ⟨17, true, (258789/1000000)⟩⟩, ⟨.polynomial 96, [28, 82, 92, 33, 72], ⟨247, true, (61551/250000)⟩⟩, ⟨.polynomial 97, [28, 83, 93, 32, 73], ⟨347, true, (117893/500000)⟩⟩]
def state80 : List Endpoint := [⟨347, true, (117893/500000)⟩, ⟨247, true, (61551/250000)⟩, ⟨17, true, (258789/1000000)⟩, ⟨169, true, (104369/500000)⟩, ⟨189, true, (196661/500000)⟩, ⟨149, true, (115771/500000)⟩, ⟨156, true, (302169/1000000)⟩, ⟨128, true, (439109/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨347, true, (117893/500000)⟩, ⟨247, true, (61551/250000)⟩, ⟨17, true, (258789/1000000)⟩, ⟨169, true, (104369/500000)⟩, ⟨189, true, (196661/500000)⟩, ⟨149, true, (115771/500000)⟩, ⟨156, true, (302169/1000000)⟩, ⟨128, true, (439109/1000000)⟩, ⟨248, true, (312413/1000000)⟩, ⟨246, true, (274061/1000000)⟩, ⟨236, true, (141383/1000000)⟩, ⟨239, true, (187083/500000)⟩, ⟨589, true, (341273/1000000)⟩, ⟨489, true, (446593/1000000)⟩, ⟨148, true, (294709/500000)⟩, ⟨146, true, (393783/1000000)⟩, ⟨456, true, (172363/500000)⟩, ⟨359, true, (179533/500000)⟩, ⟨129, true, (47879/125000)⟩, ⟨124, true, (393993/500000)⟩, ⟨123, true, (40409/125000)⟩, ⟨235, true, (437523/1000000)⟩, ⟨568, false, (36213/62500)⟩, ⟨37, true, (214501/500000)⟩, ⟨167, true, (207783/1000000)⟩, ⟨267, true, (144277/1000000)⟩, ⟨127, true, (457733/1000000)⟩, ⟨579, true, (7867/62500)⟩, ⟨567, true, (121907/1000000)⟩, ⟨368, true, (7323/62500)⟩, ⟨237, true, (251523/1000000)⟩, ⟨178, false, (22809/62500)⟩, ⟨378, true, (11537/100000)⟩, ⟨137, false, (8079/20000)⟩, ⟨279, false, (323191/1000000)⟩, ⟨267, false, (92991/500000)⟩, ⟨356, true, (56083/125000)⟩, ⟨145, false, (46443/125000)⟩, ⟨134, false, (374087/500000)⟩, ⟨179, true, (196063/1000000)⟩, ⟨125, false, (146617/200000)⟩, ⟨78, false, (520811/1000000)⟩, ⟨379, true, (70097/500000)⟩, ⟨259, true, (20631/62500)⟩, ⟨127, false, (495337/1000000)⟩, ⟨17, false, (297659/1000000)⟩, ⟨158, false, (2474354111/3125000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨249, false, (93967094517/125000000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 31, 34, 35, 36, 37, 38, 42, 44, 46, 47, 49, 50, 52, 53, 54, 55, 57, 61, 62, 64, 73, 74, 75, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 149, [23, 39, 2, 42, 33], ⟨79, true, (298037/1000000)⟩⟩, ⟨.polynomial 191, [24, 51, 0, 33, 42], ⟨379, true, (142627/1000000)⟩⟩, ⟨.polynomial 192, [63, 26, 62, 54, 47], ⟨467, true, (11747/125000)⟩⟩, ⟨.polynomial 98, [64, 42, 2, 55, 48], ⟨479, true, (247/1600)⟩⟩, ⟨.polynomial 150, [34, 43, 30, 2, 37], ⟨279, true, (283697/1000000)⟩⟩, ⟨.polynomial 150, [35, 44, 31, 3, 39], ⟨137, true, (354587/1000000)⟩⟩, ⟨.polynomial 150, [40, 39, 36, 45, 32], ⟨379, false, (177481/1000000)⟩⟩, ⟨.polynomial 193, [37, 57, 2, 39, 0], ⟨278, true, (79053/250000)⟩⟩]
def state81 : List Endpoint := [⟨278, true, (79053/250000)⟩, ⟨379, false, (177481/1000000)⟩, ⟨137, true, (354587/1000000)⟩, ⟨279, true, (283697/1000000)⟩, ⟨479, true, (247/1600)⟩, ⟨467, true, (11747/125000)⟩, ⟨379, true, (142627/1000000)⟩, ⟨79, true, (298037/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 100, [9, 35, 66, 4, 42], ⟨457, true, (14031/100000)⟩⟩, ⟨.polynomial 133, [67, 48, 35, 36, 43], ⟨157, true, (234689/1000000)⟩⟩, ⟨.polynomial 134, [36, 60, 2, 49, 44], ⟨178, true, (40443/125000)⟩⟩, ⟨.polynomial 134, [45, 42, 37, 61, 50], ⟨278, false, (48057/125000)⟩⟩, ⟨.polynomial 194, [12, 62, 44, 8, 5], ⟨478, true, (223901/1000000)⟩⟩, ⟨.polynomial 135, [67, 2, 45, 3, 46], ⟨578, true, (35379/250000)⟩⟩, ⟨.polynomial 171, [8, 64, 46, 53, 45], ⟨379, true, (76171/500000)⟩⟩, ⟨.polynomial 195, [5, 65, 1, 54, 46], ⟨579, true, (67917/500000)⟩⟩]
def state82 : List Endpoint := [⟨579, true, (67917/500000)⟩, ⟨379, true, (76171/500000)⟩, ⟨578, true, (35379/250000)⟩, ⟨478, true, (223901/1000000)⟩, ⟨278, false, (48057/125000)⟩, ⟨178, true, (40443/125000)⟩, ⟨157, true, (234689/1000000)⟩, ⟨457, true, (14031/100000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 196, [75, 5, 23, 48, 4], ⟨138, true, (42007/200000)⟩⟩, ⟨.polynomial 197, [72, 21, 0, 30, 64], ⟨389, true, (93509/500000)⟩⟩, ⟨.polynomial 173, [29, 57, 36, 3, 52], ⟨139, true, (25471/62500)⟩⟩, ⟨.polynomial 198, [9, 78, 8, 40, 5, 39, 65], ⟨237, true, (66031/250000)⟩⟩, ⟨.polynomial 199, [7, 38, 70, 39, 16, 27, 64], ⟨489, true, (457933/1000000)⟩⟩, ⟨.polynomial 154, [10, 31, 53, 78, 4, 46, 54], ⟨268, true, (214819/1000000)⟩⟩, ⟨.polynomial 200, [11, 78, 72, 79, 61, 0, 57], ⟨189, true, (86951/200000)⟩⟩, ⟨.polynomial 201, [37, 3, 6, 24, 78, 49, 61], ⟨278, true, (334093/1000000)⟩⟩]
def state83 : List Endpoint := [⟨278, true, (334093/1000000)⟩, ⟨189, true, (86951/200000)⟩, ⟨268, true, (214819/1000000)⟩, ⟨489, true, (457933/1000000)⟩, ⟨237, true, (66031/250000)⟩, ⟨139, true, (25471/62500)⟩, ⟨389, true, (93509/500000)⟩, ⟨138, true, (42007/200000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 201, [62, 12, 7, 25, 79, 50, 38], ⟨237, false, (82013/250000)⟩⟩, ⟨.polynomial 202, [76, 5, 6, 83, 42, 51, 59], ⟨135, true, (87727/125000)⟩⟩, ⟨.polynomial 106, [63, 60, 77, 27, 31, 84, 52], ⟨459, false, (16527/100000)⟩⟩, ⟨.polynomial 203, [39, 28, 6, 85, 0, 15, 61], ⟨458, true, (12197/62500)⟩⟩, ⟨.polynomial 204, [5, 86, 40, 54, 79, 4, 74], ⟨279, true, (287593/1000000)⟩⟩, ⟨.polynomial 204, [75, 63, 6, 87, 80, 5, 55], ⟨589, false, (8057/20000)⟩⟩, ⟨.polynomial 205, [45, 1, 27, 48, 82, 86, 78], ⟨167, true, (210039/1000000)⟩⟩, ⟨.polynomial 206, [53, 69, 47, 14, 3, 84, 5], ⟨468, false, (488653/1000000)⟩⟩]
def state84 : List Endpoint := [⟨468, false, (488653/1000000)⟩, ⟨167, true, (210039/1000000)⟩, ⟨589, false, (8057/20000)⟩, ⟨279, true, (287593/1000000)⟩, ⟨458, true, (12197/62500)⟩, ⟨459, false, (16527/100000)⟩, ⟨135, true, (87727/125000)⟩, ⟨237, false, (82013/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨468, false, (488653/1000000)⟩, ⟨167, true, (210039/1000000)⟩, ⟨589, false, (8057/20000)⟩, ⟨135, true, (87727/125000)⟩, ⟨237, false, (82013/250000)⟩, ⟨278, true, (334093/1000000)⟩, ⟨268, true, (214819/1000000)⟩, ⟨139, true, (25471/62500)⟩, ⟨389, true, (93509/500000)⟩, ⟨138, true, (42007/200000)⟩, ⟨579, true, (67917/500000)⟩, ⟨379, true, (76171/500000)⟩, ⟨578, true, (35379/250000)⟩, ⟨457, true, (14031/100000)⟩, ⟨479, true, (247/1600)⟩, ⟨247, true, (61551/250000)⟩, ⟨169, true, (104369/500000)⟩, ⟨156, true, (302169/1000000)⟩, ⟨128, true, (439109/1000000)⟩, ⟨248, true, (312413/1000000)⟩, ⟨246, true, (274061/1000000)⟩, ⟨236, true, (141383/1000000)⟩, ⟨129, true, (47879/125000)⟩, ⟨124, true, (393993/500000)⟩, ⟨123, true, (40409/125000)⟩, ⟨568, false, (36213/62500)⟩, ⟨127, true, (457733/1000000)⟩, ⟨567, true, (121907/1000000)⟩, ⟨368, true, (7323/62500)⟩, ⟨137, false, (8079/20000)⟩, ⟨279, false, (323191/1000000)⟩, ⟨356, true, (56083/125000)⟩, ⟨134, false, (374087/500000)⟩, ⟨179, true, (196063/1000000)⟩, ⟨125, false, (146617/200000)⟩, ⟨259, true, (20631/62500)⟩, ⟨148, false, (697147/1000000)⟩, ⟨124, false, (833917/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 6, 7, 8, 10, 13, 14, 15, 16, 17, 18, 23, 28, 33, 35, 38, 39, 40, 41, 42, 50, 51, 52, 54, 58, 60, 61, 65, 66, 68, 70, 71, 72, 75, 79, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 207, [2, 29, 38, 3, 10, 9, 7], ⟨578, false, (33829/200000)⟩⟩, ⟨.polynomial 208, [40, 22, 23, 32, 36, 42, 35], ⟨369, true, (73559/250000)⟩⟩, ⟨.polynomial 209, [14, 0, 40, 33, 12, 30, 4], ⟨367, true, (61611/250000)⟩⟩, ⟨.polynomial 210, [20, 14, 19, 45, 42, 0, 32], ⟨569, true, (3418/15625)⟩⟩, ⟨.polynomial 211, [44, 50, 30, 47, 19, 13, 41], ⟨378, true, (123429/1000000)⟩⟩, ⟨.polynomial 212, [0, 1, 43, 36, 13, 32, 30], ⟨379, true, (78981/500000)⟩⟩, ⟨.polynomial 213, [49, 51, 25, 48, 52, 19, 5], ⟨234, true, (300051/1000000)⟩⟩, ⟨.polynomial 214, [2, 51, 12, 48, 53, 8, 11], ⟨168, true, (189247/1000000)⟩⟩]
def state85 : List Endpoint := [⟨168, true, (189247/1000000)⟩, ⟨234, true, (300051/1000000)⟩, ⟨379, true, (78981/500000)⟩, ⟨378, true, (123429/1000000)⟩, ⟨569, true, (3418/15625)⟩, ⟨367, true, (61611/250000)⟩, ⟨369, true, (73559/250000)⟩, ⟨578, false, (33829/200000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨168, true, (189247/1000000)⟩, ⟨234, true, (300051/1000000)⟩, ⟨379, true, (78981/500000)⟩, ⟨468, false, (488653/1000000)⟩, ⟨268, true, (214819/1000000)⟩, ⟨479, true, (247/1600)⟩, ⟨128, true, (439109/1000000)⟩, ⟨246, true, (274061/1000000)⟩, ⟨124, true, (393993/500000)⟩, ⟨123, true, (40409/125000)⟩, ⟨279, false, (323191/1000000)⟩, ⟨134, false, (374087/500000)⟩, ⟨179, true, (196063/1000000)⟩, ⟨148, false, (697147/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 8, 14, 22, 26, 28, 31, 32, 38, 40, 41, 44, 46, 51, 52, 54] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 157, [1, 12, 8, 2, 9, 5, 11], ⟨279, true, (3117/10000)⟩⟩, ⟨.polynomial 157, [12, 11, 2, 13, 10, 6, 9], ⟨379, false, (168873/1000000)⟩⟩, ⟨.polynomial 180, [3, 16, 17, 1, 19, 7, 0], ⟨248, true, (421913/1000000)⟩⟩, ⟨.polynomial 181, [11, 17, 9, 8, 0, 15, 16], ⟨279, true, (32101/100000)⟩⟩, ⟨.polynomial 181, [17, 14, 12, 18, 1, 16, 9], ⟨128, false, (89791/200000)⟩⟩, ⟨.polynomial 215, [8, 15, 12, 19, 9, 10, 2], ⟨679, false, (47061/200000)⟩⟩, ⟨.polynomial 216, [1, 0, 6, 2, 10, 18, 20], ⟨126, false, (29819/1000000)⟩⟩]
def state86 : List Endpoint := [⟨126, false, (29819/1000000)⟩, ⟨679, false, (47061/200000)⟩, ⟨128, false, (89791/200000)⟩, ⟨279, true, (32101/100000)⟩, ⟨248, true, (421913/1000000)⟩, ⟨379, false, (168873/1000000)⟩, ⟨279, true, (3117/10000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hQRS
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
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
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  exact false_of_endpoints (index := areaIndex (2,1,6))
    (l := 23) (u := 0) (low := (93/1000)) (high := (29819/1000000))
    hstate86 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rppmmmppm
