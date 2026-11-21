module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHABoundsRmmppp

/-! The scalar contradiction of the HA/CR route Rmmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmmpppm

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

open MixedSigns.CR_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,4,7) false, Bracket.fact (0,8,6) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,7,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 4 7 true
            [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((-19885264377/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,4,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-134246131897/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((12260359487/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-46595465149/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((38018775543/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((43469026687/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-39176026229/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-26168400031/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-35964560121/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-169273/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((67/125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((1688947263/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-221741/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,1,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-24753/62500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,1,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-49510307771/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-49278392631/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-18375282851/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-24591923211/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-26768006057/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-35298751883/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (7,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,8,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 0) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 0 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,3,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (3,8,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,8,6) true
    change 0 < sarea (W 0) (W 8) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (0,8,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    apply Bracket.fact_intro (2,4,7) false
    change sarea (W 2) (W 4) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,4,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,4,7) true) :: tb21
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hp,ht21⟩
    have hl := p.domain.triangle_checked (t := (0,2,4)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 4 true
          [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((609553371973/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb22 := (Bracket.fact (2,4,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨458, false, (153569767557/1000000000000)⟩, ⟨145, false, (260861/1000000)⟩, ⟨139, false, (567864815971/1000000000000)⟩, ⟨138, false, (26589670333/50000000000)⟩, ⟨358, false, (260861/1000000)⟩, ⟨135, false, (51961/62500)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨134, false, (84096785897/100000000000)⟩, ⟨345, false, (260861/1000000)⟩, ⟨129, false, (116327648863/250000000000)⟩, ⟨125, false, (387407097029/500000000000)⟩, ⟨124, false, (21587541371/25000000000)⟩, ⟨123, false, (76512745491/125000000000)⟩, ⟨48, false, (547737/1000000)⟩, ⟨38, false, (425372292239/1000000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨29, false, (43574892547/100000000000)⟩, ⟨25, false, (119961988001/200000000000)⟩, ⟨24, false, (609553371973/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (45985034609/100000000000)⟩, ⟨468, true, (41410879549/250000000000)⟩, ⟨148, true, (326053/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15903214103/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨349, true, (413029747581/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (739139/1000000)⟩, ⟨345, true, (10539/62500)⟩, ⟨289, true, (55470067653/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (814402399/1600000000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (579275292509/1000000000000)⟩, ⟨249, true, (234822448497/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨239, true, (4665361527/15625000000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (67552116517/125000000000)⟩, ⟨15, true, (103092890303/500000000000)⟩, ⟨49, true, (50049477157/200000000000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (139477/500000)⟩, ⟨45, true, (14450981949/62500000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (739139/1000000)⟩, ⟨34, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (153569767557/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((153569767557/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (260861/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((260861/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (567864815971/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((567864815971/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (26589670333/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((26589670333/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (260861/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((260861/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (51961/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((51961/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (142883221557/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((142883221557/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (84096785897/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((84096785897/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (260861/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((260861/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (116327648863/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((116327648863/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (387407097029/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((387407097029/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (21587541371/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((21587541371/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (76512745491/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((76512745491/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (547737/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((547737/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (425372292239/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((425372292239/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (51961/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((51961/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (48049018051/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((48049018051/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (43574892547/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((43574892547/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (119961988001/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((119961988001/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (609553371973/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((609553371973/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (45985034609/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-45985034609/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,6,8) true (41410879549/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 6 8 false
              [(-1,[6, 11]), (1,[3, 6]), (1,[11]), (1,[7, 10]), (-1,[7]), (-1,[3, 10])] ((-41410879549/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,1,8) true (326053/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 1 8 false
              [(1,[11]), (1,[5, 10]), (-1,[5]), (-1,[3, 10])] ((-326053/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (15903214103/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-15903214103/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (739139/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-739139/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (413029747581/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-413029747581/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (739139/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-739139/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (10539/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-10539/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (55470067653/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-55470067653/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (814402399/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-814402399/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (579275292509/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-579275292509/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (234822448497/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-234822448497/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (739139/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-739139/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (15059946447/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-15059946447/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,9) true (4665361527/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-4665361527/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (67552116517/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-67552116517/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,1) true (103092890303/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-103092890303/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,9) true (50049477157/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-50049477157/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (139477/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-139477/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (14450981949/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-14450981949/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (739139/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-739139/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,1,6,9⟩
def clause : Clause := [[(-1,[123, 269]), (1,[236, 129]), (-1,[239, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(-1,[126, 289]), (-1,[128, 269]), (1,[129, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,3,1,6⟩
def clause : Clause := [[(1,[34, 146]), (-1,[14, 346]), (-1,[46, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,5,6,8⟩
def clause : Clause := [[(1,[135, 168]), (-1,[136, 158]), (-1,[138, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,2,4,8⟩
def clause : Clause := [[(1,[26, 468]), (-1,[46, 268]), (-1,[68, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [[(1,[36, 468]), (-1,[46, 368]), (-1,[68, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(-1,[46, 168]), (1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(-1,[46, 378]), (1,[468, 37]), (-1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 3 4 1 8
def clause : Clause := [[(-1,[134, 678]), (-1,[148, 367]), (1,[138, 467]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (-1,[158, 367]), (1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,4,5)
def clause : Clause := [[(-1,[34]), (-1,[45]), (1,[35]), (1,[345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,5,1)
def clause : Clause := [[(1,[35]), (1,[15]), (-1,[13]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(-1,[134]), (-1,[136]), (1,[346]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(-1,[135]), (-1,[136]), (1,[356]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.quad (2,3,8,4) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨0,2,4,6,7⟩
def clause : Clause := [[(-1,[24, 67]), (1,[26, 47]), (-1,[27, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (1,[35, 347]), (-1,[37, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,4,5,6,8⟩
def clause : Clause := [[(-1,[345, 368]), (1,[346, 358]), (-1,[348, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(-1,[46, 167]), (1,[16, 467]), (-1,[67, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [[(1,[256, 169]), (-1,[126, 569]), (-1,[269, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,0,3,4,6⟩
def clause : Clause := [[(1,[37, 467]), (-1,[47, 367]), (-1,[67, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 7 3 4 1 9
def clause : Clause := [[(1,[134, 279]), (-1,[149, 237]), (-1,[139, 247]), (-1,[349, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 9 0 4 6 7
def clause : Clause := [[(-1,[46, 279]), (1,[467, 29]), (-1,[67, 249]), (-1,[47, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 9 3 4 6 8
def clause : Clause := [[(1,[346, 289]), (-1,[468, 239]), (-1,[368, 249]), (-1,[348, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 6 2 4 5 7
def clause : Clause := [[(-1,[245, 367]), (-1,[457, 236]), (1,[257, 346]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 7 0 2 3 4
def clause : Clause := [[(-1,[23, 467]), (-1,[234, 67]), (1,[34, 267]), (-1,[24, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,3,5,8)
def clause : Clause := [[(1,[35]), (-1,[58]), (-1,[38]), (1,[358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (1,[57]), (-1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (3,4,6,8)
def clause : Clause := [[(1,[346]), (-1,[368]), (1,[348]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.quad (2,3,8,6) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [[(-1,[34, 68]), (1,[36, 48]), (-1,[38, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,2,5,6,7⟩
def clause : Clause := [[(-1,[235, 367]), (-1,[236, 357]), (1,[237, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,4,5,6,7⟩
def clause : Clause := [[(-1,[345, 367]), (-1,[346, 357]), (1,[347, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [[(-1,[36, 456]), (-1,[46, 356]), (1,[56, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 4 3 5 6 8
def clause : Clause := [[(-1,[356, 48]), (1,[568, 34]), (-1,[368, 45]), (-1,[358, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(1,[57]), (-1,[78]), (-1,[58]), (1,[578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨0,4,6,7,9⟩
def clause : Clause := [[(-1,[46, 79]), (1,[47, 69]), (-1,[49, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (-1,[256, 34]), (1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (1,[356, 29]), (-1,[56, 239]), (-1,[36, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 7 8 3 4 5 6
def clause : Clause := [[(-1,[345, 678]), (-1,[456, 378]), (-1,[356, 478]), (1,[346, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 7 8 3 5 1 6
def clause : Clause := [[(-1,[135, 678]), (-1,[156, 378]), (-1,[136, 578]), (1,[356, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,3,4,8)
def clause : Clause := [[(1,[34]), (-1,[48]), (-1,[38]), (1,[348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,3,1,9)
def clause : Clause := [[(-1,[123]), (1,[129]), (1,[239]), (-1,[139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(1,[157]), (1,[578]), (-1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C106

namespace C107
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,0,5,1,7⟩
def clause : Clause := [[(-1,[56, 167]), (1,[16, 567]), (-1,[67, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (-1,[47, 357]), (1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 7 2 4 5 6
def clause : Clause := [[(-1,[245, 67]), (-1,[456, 27]), (-1,[256, 47]), (1,[246, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (-1,[259, 47]), (1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (-1,[135, 47]), (1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 0 7 3 4 5 9
def clause : Clause := [[(-1,[345, 79]), (-1,[459, 37]), (-1,[359, 47]), (1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 8 3 4 6 7
def clause : Clause := [[(-1,[346, 78]), (1,[467, 38]), (-1,[367, 48]), (-1,[347, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 9 0 3 4 8
def clause : Clause := [[(1,[34, 289]), (-1,[348, 29]), (-1,[48, 239]), (-1,[38, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 2 9 0 5 6 7
def clause : Clause := [[(-1,[56, 279]), (1,[567, 29]), (-1,[67, 259]), (-1,[57, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(1,[35, 147]), (-1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(1,[147]), (1,[478]), (-1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [[(-1,[34, 67]), (1,[36, 47]), (-1,[37, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨0,4,5,1,7⟩
def clause : Clause := [[(-1,[45, 17]), (1,[14, 57]), (-1,[47, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨0,4,1,6,7⟩
def clause : Clause := [[(-1,[14, 67]), (-1,[46, 17]), (1,[47, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(1,[134, 369]), (-1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨4,3,5,1,6⟩
def clause : Clause := [[(-1,[345, 146]), (1,[134, 456]), (-1,[346, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨4,5,1,7,8⟩
def clause : Clause := [[(-1,[145, 478]), (1,[457, 148]), (-1,[458, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨5,1,6,8,9⟩
def clause : Clause := [[(-1,[156, 589]), (1,[158, 569]), (-1,[159, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨6,0,2,4,7⟩
def clause : Clause := [[(1,[26, 467]), (-1,[46, 267]), (-1,[67, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [[(1,[26, 169]), (-1,[16, 269]), (-1,[69, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [[(1,[36, 467]), (-1,[46, 367]), (-1,[67, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(-1,[36, 569]), (-1,[56, 369]), (1,[69, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨6,0,4,5,7⟩
def clause : Clause := [[(-1,[46, 567]), (1,[56, 467]), (-1,[67, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨6,0,5,1,9⟩
def clause : Clause := [[(-1,[56, 169]), (-1,[16, 569]), (1,[69, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨6,3,4,5,9⟩
def clause : Clause := [[(-1,[346, 569]), (1,[356, 469]), (-1,[369, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(1,[356, 167]), (-1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (1,[57, 147]), (-1,[17, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [[(-1,[47, 167]), (1,[17, 467]), (-1,[67, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 0 6 3 4 5 9
def clause : Clause := [[(-1,[345, 69]), (-1,[459, 36]), (-1,[359, 46]), (1,[349, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,3,8,4) [7] true (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,3,8,6) [7] true (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    signed_clause hs C106.terms (by
      have h := p.upper_area.1
      norm_num [C106.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 65, 61], ⟨346, false, (116557/200000)⟩⟩, ⟨.polynomial 1, [62, 56, 25], ⟨48, true, (351643/1000000)⟩⟩, ⟨.polynomial 1, [15, 63, 57], ⟨468, false, (361737/1000000)⟩⟩, ⟨.polynomial 2, [66, 58, 64, 61, 16], ⟨56, true, (26203/200000)⟩⟩, ⟨.polynomial 3, [57, 45, 55, 49, 13], ⟨236, true, (115439/1000000)⟩⟩, ⟨.polynomial 4, [54, 46, 52, 50, 14], ⟨246, true, (48319/200000)⟩⟩, ⟨.polynomial 5, [51, 46, 49, 47, 15], ⟨268, true, (7617/40000)⟩⟩, ⟨.polynomial 6, [73, 44, 71, 46, 23], ⟨358, true, (150609/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (150609/1000000)⟩, ⟨268, true, (7617/40000)⟩, ⟨246, true, (48319/200000)⟩, ⟨236, true, (115439/1000000)⟩, ⟨56, true, (26203/200000)⟩, ⟨468, false, (361737/1000000)⟩, ⟨48, true, (351643/1000000)⟩, ⟨346, false, (116557/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [47, 40, 46, 42, 13], ⟨347, true, (12693/125000)⟩⟩, ⟨.polynomial 8, [47, 39, 46, 42, 12], ⟨346, true, (80809/200000)⟩⟩, ⟨.polynomial 8, [48, 40, 47, 43, 9], ⟨138, true, (368693/1000000)⟩⟩, ⟨.polynomial 9, [46, 41, 3, 44, 14], ⟨356, true, (10353/25000)⟩⟩, ⟨.polynomial 10, [74, 2, 73, 50, 28], ⟨146, true, (236021/1000000)⟩⟩, ⟨.polynomial 11, [72, 1, 9, 48, 28], ⟨156, true, (219183/1000000)⟩⟩, ⟨.polynomial 12, [64, 36, 60, 40, 15], ⟨259, true, (292423/1000000)⟩⟩, ⟨.polynomial 13, [54, 37, 50, 41, 16], ⟨359, true, (80907/250000)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (80907/250000)⟩, ⟨259, true, (292423/1000000)⟩, ⟨156, true, (219183/1000000)⟩, ⟨146, true, (236021/1000000)⟩, ⟨356, true, (10353/25000)⟩, ⟨138, true, (368693/1000000)⟩, ⟨346, true, (80809/200000)⟩, ⟨347, true, (12693/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [43, 38, 42, 39, 17], ⟨589, true, (197097/1000000)⟩⟩, ⟨.polynomial 15, [70, 39, 59, 52, 27], ⟨139, true, (299641/1000000)⟩⟩, ⟨.polynomial 16, [67, 40, 60, 46, 28], ⟨149, true, (145983/1000000)⟩⟩, ⟨.polynomial 17, [52, 42, 8, 5, 24], ⟨168, true, (148641/1000000)⟩⟩, ⟨.polynomial 18, [81, 13, 75, 14, 17], ⟨26, true, (111069/1000000)⟩⟩, ⟨.polynomial 19, [82, 51, 76, 11, 18], ⟨36, true, (35121/200000)⟩⟩, ⟨.polynomial 20, [83, 2, 77, 9, 19], ⟨16, true, (98893/1000000)⟩⟩, ⟨.polynomial 21, [68, 83, 64, 85, 65, 84, 42], ⟨169, true, (123307/1000000)⟩⟩]
def state2 : List Endpoint := [⟨169, true, (123307/1000000)⟩, ⟨16, true, (98893/1000000)⟩, ⟨36, true, (35121/200000)⟩, ⟨26, true, (111069/1000000)⟩, ⟨168, true, (148641/1000000)⟩, ⟨149, true, (145983/1000000)⟩, ⟨139, true, (299641/1000000)⟩, ⟨589, true, (197097/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [63, 1, 52, 2, 59, 85, 31], ⟨56, true, (16847/125000)⟩⟩, ⟨.polynomial 23, [6, 3, 7, 86, 61, 2, 32], ⟨69, true, (112189/1000000)⟩⟩, ⟨.polynomial 24, [61, 67, 48, 21, 10, 71, 28], ⟨256, true, (48239/250000)⟩⟩, ⟨.polynomial 25, [66, 71, 55, 79, 62, 75, 34], ⟨257, true, (38817/250000)⟩⟩, ⟨.polynomial 26, [89, 68, 83, 75, 26, 69, 45], ⟨468, true, (269993/1000000)⟩⟩, ⟨.polynomial 27, [90, 18, 84, 67, 27, 62, 26], ⟨13, true, (18761/50000)⟩⟩, ⟨.polynomial 28, [91, 59, 85, 21, 28, 61, 27], ⟨37, true, (7021/50000)⟩⟩, ⟨.polynomial 29, [69, 51, 56, 62, 68, 52, 34], ⟨467, true, (12659/62500)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (12659/62500)⟩, ⟨37, true, (7021/50000)⟩, ⟨13, true, (18761/50000)⟩, ⟨468, true, (269993/1000000)⟩, ⟨257, true, (38817/250000)⟩, ⟨256, true, (48239/250000)⟩, ⟨69, true, (112189/1000000)⟩, ⟨56, true, (16847/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [67, 52, 55, 63, 24, 53, 35], ⟨567, true, (236017/1000000)⟩⟩, ⟨.polynomial 31, [12, 94, 27], ⟨24, true, (13927/31250)⟩⟩, ⟨.polynomial 32, [101, 49, 42], ⟨45, false, (398237/1000000)⟩⟩, ⟨.polynomial 33, [51, 13, 96], ⟨346, false, (25009/50000)⟩⟩, ⟨.polynomial 34, [51, 6, 71], ⟨15, true, (282983/1000000)⟩⟩, ⟨.polynomial 35, [52, 15, 12], ⟨356, false, (104199/200000)⟩⟩, ⟨.polynomial 36, [53, 7, 72], ⟨57, false, (149489/250000)⟩⟩, ⟨.polynomial 37, [100, 94, 10], ⟨48, true, (455993/1000000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (455993/1000000)⟩, ⟨57, false, (149489/250000)⟩, ⟨356, false, (104199/200000)⟩, ⟨15, true, (282983/1000000)⟩, ⟨346, false, (25009/50000)⟩, ⟨45, false, (398237/1000000)⟩, ⟨24, true, (13927/31250)⟩, ⟨567, true, (236017/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨48, true, (455993/1000000)⟩, ⟨57, false, (149489/250000)⟩, ⟨356, false, (104199/200000)⟩, ⟨15, true, (282983/1000000)⟩, ⟨346, false, (25009/50000)⟩, ⟨45, false, (398237/1000000)⟩, ⟨24, true, (13927/31250)⟩, ⟨567, true, (236017/1000000)⟩, ⟨467, true, (12659/62500)⟩, ⟨37, true, (7021/50000)⟩, ⟨257, true, (38817/250000)⟩, ⟨256, true, (48239/250000)⟩, ⟨69, true, (112189/1000000)⟩, ⟨56, true, (16847/125000)⟩, ⟨169, true, (123307/1000000)⟩, ⟨36, true, (35121/200000)⟩, ⟨26, true, (111069/1000000)⟩, ⟨589, true, (197097/1000000)⟩, ⟨359, true, (80907/250000)⟩, ⟨259, true, (292423/1000000)⟩, ⟨358, true, (150609/1000000)⟩, ⟨246, true, (48319/200000)⟩, ⟨468, false, (361737/1000000)⟩, ⟨458, false, (153569767557/1000000000000)⟩, ⟨145, false, (260861/1000000)⟩, ⟨139, false, (567864815971/1000000000000)⟩, ⟨138, false, (26589670333/50000000000)⟩, ⟨358, false, (260861/1000000)⟩, ⟨135, false, (51961/62500)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨134, false, (84096785897/100000000000)⟩, ⟨345, false, (260861/1000000)⟩, ⟨129, false, (116327648863/250000000000)⟩, ⟨125, false, (387407097029/500000000000)⟩, ⟨124, false, (21587541371/25000000000)⟩, ⟨123, false, (76512745491/125000000000)⟩, ⟨48, false, (547737/1000000)⟩, ⟨38, false, (425372292239/1000000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨29, false, (43574892547/100000000000)⟩, ⟨25, false, (119961988001/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (45985034609/100000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15903214103/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨349, true, (413029747581/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (739139/1000000)⟩, ⟨345, true, (10539/62500)⟩, ⟨289, true, (55470067653/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (234822448497/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨239, true, (4665361527/15625000000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (14450981949/62500000000)⟩, ⟨35, true, (739139/1000000)⟩, ⟨34, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 19, 23, 24, 25, 32, 34, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 62, 63, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 101, 103, 106, 107, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [13, 69, 7], ⟨57, true, (463793/1000000)⟩⟩, ⟨.polynomial 39, [67, 11, 53], ⟨235, true, (85317/250000)⟩⟩, ⟨.polynomial 40, [62, 61, 16], ⟨129, true, (309307/1000000)⟩⟩, ⟨.polynomial 41, [59, 7, 54], ⟨146, true, (331959/1000000)⟩⟩, ⟨.polynomial 42, [57, 6, 55], ⟨156, true, (38893/125000)⟩⟩, ⟨.polynomial 43, [57, 55, 12], ⟨356, true, (422017/1000000)⟩⟩, ⟨.polynomial 44, [35], ⟨234, true, (76529/250000)⟩⟩, ⟨.polynomial 45, [0], ⟨123, true, (76529/250000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (76529/250000)⟩, ⟨234, true, (76529/250000)⟩, ⟨356, true, (422017/1000000)⟩, ⟨156, true, (38893/125000)⟩, ⟨146, true, (331959/1000000)⟩, ⟨129, true, (309307/1000000)⟩, ⟨235, true, (85317/250000)⟩, ⟨57, true, (463793/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [49, 19, 21, 24, 78, 5, 51], ⟨169, true, (141603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [49, 68, 21, 25, 83, 2, 63], ⟨346, true, (416151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,2, false⟩, [49, 0, 81, 25, 85, 16], ⟨26, true, (14131/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,5, true⟩, [50, 1, 82, 26, 84, 83], ⟨56, true, (142227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,5, true⟩, [51, 2, 83, 27, 53, 10, 76], ⟨256, false, (1837/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [51, 7, 1, 28, 52, 85], ⟨46, false, (83659/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [52, 8, 2, 29, 52], ⟨56, false, (116877/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [53, 9, 3, 30, 15, 70, 61], ⟨468, true, (277259/1000000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (277259/1000000)⟩, ⟨56, false, (116877/500000)⟩, ⟨46, false, (83659/500000)⟩, ⟨256, false, (1837/6250)⟩, ⟨56, true, (142227/1000000)⟩, ⟨26, true, (14131/125000)⟩, ⟨346, true, (416151/1000000)⟩, ⟨169, true, (141603/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,4, false⟩, [54, 68, 15, 25, 90, 73], ⟨347, true, (106113/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [53, 1, 85, 88, 56, 72], ⟨346, false, (491931/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [54, 2, 86, 89, 56, 75, 38], ⟨356, false, (61857/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,8, true⟩, [55, 3, 87, 90, 56, 48], ⟨368, false, (61037/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [56, 4, 88, 91, 25, 43], ⟨456, false, (289079/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [22, 28, 90, 9, 96, 19, 87], ⟨236, true, (131613/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [57, 73, 82, 0, 86, 79, 69], ⟨456, true, (172937/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [57, 19, 83, 44, 42, 68, 66], ⟨569, true, (2651/15625)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (2651/15625)⟩, ⟨456, true, (172937/1000000)⟩, ⟨236, true, (131613/1000000)⟩, ⟨456, false, (289079/1000000)⟩, ⟨368, false, (61037/200000)⟩, ⟨356, false, (61857/125000)⟩, ⟨346, false, (491931/1000000)⟩, ⟨347, true, (106113/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [56, 15, 83, 84, 57, 67], ⟨156, false, (111627/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [7, 33, 75, 8, 100, 31, 14], ⟨27, true, (32799/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 2,1, true⟩, [8, 34, 76, 9, 18, 89, 86], ⟨127, true, (302899/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [8, 34, 77, 79, 100, 42], ⟨37, true, (171911/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, false⟩, [9, 35, 78, 80, 67, 100, 14], ⟨47, false, (58477/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, false⟩, [10, 36, 79, 81, 67, 14], ⟨57, false, (28141/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, true⟩, [11, 37, 80, 82, 61, 9], ⟨457, false, (110647/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,6, true⟩, [12, 38, 81, 83, 13, 8], ⟨467, false, (27453/100000)⟩⟩]
def state8 : List Endpoint := [⟨467, false, (27453/100000)⟩, ⟨457, false, (110647/500000)⟩, ⟨57, false, (28141/50000)⟩, ⟨47, false, (58477/125000)⟩, ⟨37, true, (171911/1000000)⟩, ⟨127, true, (302899/1000000)⟩, ⟨27, true, (32799/200000)⟩, ⟨156, false, (111627/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,6, false⟩, [13, 39, 82, 84, 83, 27], ⟨167, true, (102829/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,5, false⟩, [13, 75, 81, 83, 90, 10, 79], ⟨457, true, (35101/250000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,6, false⟩, [14, 76, 82, 84, 24, 18], ⟨467, true, (42261/200000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 5,9, false⟩, [15, 77, 83, 85, 53, 11, 52], ⟨579, true, (224941/1000000)⟩⟩, ⟨.polynomial 46, [25, 107, 57], ⟨24, true, (447643/1000000)⟩⟩, ⟨.polynomial 47, [52, 25, 31], ⟨35, true, (739849/1000000)⟩⟩, ⟨.polynomial 48, [10, 105, 86], ⟨38, true, (357911/1000000)⟩⟩, ⟨.polynomial 49, [110, 108, 4], ⟨47, true, (79461/200000)⟩⟩]
def state9 : List Endpoint := [⟨47, true, (79461/200000)⟩, ⟨38, true, (357911/1000000)⟩, ⟨35, true, (739849/1000000)⟩, ⟨24, true, (447643/1000000)⟩, ⟨579, true, (224941/1000000)⟩, ⟨467, true, (42261/200000)⟩, ⟨457, true, (35101/250000)⟩, ⟨167, true, (102829/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨47, true, (79461/200000)⟩, ⟨38, true, (357911/1000000)⟩, ⟨35, true, (739849/1000000)⟩, ⟨24, true, (447643/1000000)⟩, ⟨579, true, (224941/1000000)⟩, ⟨457, true, (35101/250000)⟩, ⟨167, true, (102829/1000000)⟩, ⟨467, false, (27453/100000)⟩, ⟨457, false, (110647/500000)⟩, ⟨57, false, (28141/50000)⟩, ⟨47, false, (58477/125000)⟩, ⟨37, true, (171911/1000000)⟩, ⟨127, true, (302899/1000000)⟩, ⟨27, true, (32799/200000)⟩, ⟨156, false, (111627/250000)⟩, ⟨456, true, (172937/1000000)⟩, ⟨236, true, (131613/1000000)⟩, ⟨368, false, (61037/200000)⟩, ⟨356, false, (61857/125000)⟩, ⟨346, false, (491931/1000000)⟩, ⟨468, true, (277259/1000000)⟩, ⟨256, false, (1837/6250)⟩, ⟨346, true, (416151/1000000)⟩, ⟨169, true, (141603/1000000)⟩, ⟨234, true, (76529/250000)⟩, ⟨356, true, (422017/1000000)⟩, ⟨156, true, (38893/125000)⟩, ⟨146, true, (331959/1000000)⟩, ⟨15, true, (282983/1000000)⟩, ⟨359, true, (80907/250000)⟩, ⟨246, true, (48319/200000)⟩, ⟨468, false, (361737/1000000)⟩, ⟨145, false, (260861/1000000)⟩, ⟨139, false, (567864815971/1000000000000)⟩, ⟨138, false, (26589670333/50000000000)⟩, ⟨358, false, (260861/1000000)⟩, ⟨135, false, (51961/62500)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨134, false, (84096785897/100000000000)⟩, ⟨345, false, (260861/1000000)⟩, ⟨129, false, (116327648863/250000000000)⟩, ⟨125, false, (387407097029/500000000000)⟩, ⟨124, false, (21587541371/25000000000)⟩, ⟨48, false, (547737/1000000)⟩, ⟨38, false, (425372292239/1000000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨29, false, (43574892547/100000000000)⟩, ⟨25, false, (119961988001/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (45985034609/100000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15903214103/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨349, true, (413029747581/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (739139/1000000)⟩, ⟨345, true, (10539/62500)⟩, ⟨289, true, (55470067653/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (234822448497/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨239, true, (4665361527/15625000000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (14450981949/62500000000)⟩, ⟨34, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 24, 27, 30, 31, 33, 34, 35, 36, 43, 58, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 114, 115] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 1, [77, 75, 20], ⟨48, true, (463259/1000000)⟩⟩, ⟨.polynomial 50, [17, 68, 59], ⟨123, true, (317613/1000000)⟩⟩, ⟨.polynomial 51, [69, 68, 25], ⟨129, true, (327603/1000000)⟩⟩, ⟨.polynomial 52, [6, 79, 16, 80, 13], ⟨26, true, (121591/1000000)⟩⟩, ⟨.polynomial 53, [83, 63, 15, 68, 49], ⟨347, true, (9/80)⟩⟩, ⟨.polynomial 54, [69, 61, 67, 30, 24], ⟨358, true, (87709/500000)⟩⟩, ⟨.polynomial 9, [66, 62, 0, 64, 24], ⟨138, true, (449693/1000000)⟩⟩, ⟨.polynomial 55, [9, 57, 35, 36, 43], ⟨59, true, (192917/1000000)⟩⟩]
def state10 : List Endpoint := [⟨59, true, (192917/1000000)⟩, ⟨138, true, (449693/1000000)⟩, ⟨358, true, (87709/500000)⟩, ⟨347, true, (9/80)⟩, ⟨26, true, (121591/1000000)⟩, ⟨129, true, (327603/1000000)⟩, ⟨123, true, (317613/1000000)⟩, ⟨48, true, (463259/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [23, 58, 60, 34, 40], ⟨569, true, (8629/50000)⟩⟩, ⟨.polynomial 15, [7, 59, 6, 69, 50], ⟨139, true, (350641/1000000)⟩⟩, ⟨.polynomial 16, [80, 60, 7, 64, 51], ⟨149, true, (155959/1000000)⟩⟩, ⟨.polynomial 19, [88, 67, 86, 33, 42], ⟨36, true, (89359/500000)⟩⟩, ⟨.polynomial 57, [89, 18, 88, 39, 19], ⟨16, true, (147289/1000000)⟩⟩, ⟨.polynomial 58, [80, 4, 79, 39, 34], ⟨169, true, (4783/31250)⟩⟩, ⟨.polynomial 59, [14, 71, 90, 9, 21], ⟨37, true, (172701/1000000)⟩⟩, ⟨.polynomial 22, [79, 2, 69, 3, 75, 92, 53], ⟨56, true, (36267/250000)⟩⟩]
def state11 : List Endpoint := [⟨56, true, (36267/250000)⟩, ⟨37, true, (172701/1000000)⟩, ⟨169, true, (4783/31250)⟩, ⟨16, true, (147289/1000000)⟩, ⟨36, true, (89359/500000)⟩, ⟨149, true, (155959/1000000)⟩, ⟨139, true, (350641/1000000)⟩, ⟨569, true, (8629/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [5, 4, 6, 93, 77, 3, 54], ⟨69, true, (72129/500000)⟩⟩, ⟨.polynomial 24, [77, 83, 67, 33, 46, 84, 38], ⟨139, true, (94479/250000)⟩⟩, ⟨.polynomial 24, [78, 84, 68, 34, 47, 85, 51], ⟨256, true, (39121/200000)⟩⟩, ⟨.polynomial 60, [73, 85, 69, 49, 71, 86, 40], ⟨149, true, (156189/1000000)⟩⟩, ⟨.polynomial 61, [0, 93, 2, 89, 81, 32, 58], ⟨279, true, (207829/1000000)⟩⟩, ⟨.polynomial 62, [98, 0, 97, 89, 21, 87, 68], ⟨467, true, (45877/200000)⟩⟩, ⟨.polynomial 26, [99, 87, 97, 90, 21, 88, 69], ⟨468, true, (58763/200000)⟩⟩, ⟨.polynomial 63, [0, 95, 79, 91, 85, 89, 42], ⟨289, true, (115569/250000)⟩⟩]
def state12 : List Endpoint := [⟨289, true, (115569/250000)⟩, ⟨468, true, (58763/200000)⟩, ⟨467, true, (45877/200000)⟩, ⟨279, true, (207829/1000000)⟩, ⟨149, true, (156189/1000000)⟩, ⟨256, true, (39121/200000)⟩, ⟨139, true, (94479/250000)⟩, ⟨69, true, (72129/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [101, 17, 99, 87, 23, 82, 55], ⟨13, true, (21237/50000)⟩⟩, ⟨.polynomial 64, [96, 82, 30, 41, 94, 50, 44], ⟨257, true, (1629/10000)⟩⟩, ⟨.polynomial 65, [106, 4, 50, 102, 29, 83, 72], ⟨267, true, (118931/1000000)⟩⟩, ⟨.polynomial 30, [87, 76, 78, 84, 21, 33, 61], ⟨567, true, (121799/500000)⟩⟩, ⟨.polynomial 31, [24, 105, 58], ⟨24, true, (228093/500000)⟩⟩, ⟨.polynomial 66, [25, 13, 10], ⟨25, true, (57783/125000)⟩⟩, ⟨.polynomial 34, [75, 5, 90], ⟨15, true, (332503/1000000)⟩⟩, ⟨.polynomial 35, [19, 15, 56], ⟨35, true, (745803/1000000)⟩⟩]
def state13 : List Endpoint := [⟨35, true, (745803/1000000)⟩, ⟨15, true, (332503/1000000)⟩, ⟨25, true, (57783/125000)⟩, ⟨24, true, (228093/500000)⟩, ⟨567, true, (121799/500000)⟩, ⟨267, true, (118931/1000000)⟩, ⟨257, true, (1629/10000)⟩, ⟨13, true, (21237/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨35, true, (745803/1000000)⟩, ⟨15, true, (332503/1000000)⟩, ⟨25, true, (57783/125000)⟩, ⟨24, true, (228093/500000)⟩, ⟨567, true, (121799/500000)⟩, ⟨267, true, (118931/1000000)⟩, ⟨257, true, (1629/10000)⟩, ⟨289, true, (115569/250000)⟩, ⟨468, true, (58763/200000)⟩, ⟨467, true, (45877/200000)⟩, ⟨256, true, (39121/200000)⟩, ⟨139, true, (94479/250000)⟩, ⟨69, true, (72129/500000)⟩, ⟨56, true, (36267/250000)⟩, ⟨37, true, (172701/1000000)⟩, ⟨169, true, (4783/31250)⟩, ⟨59, true, (192917/1000000)⟩, ⟨358, true, (87709/500000)⟩, ⟨347, true, (9/80)⟩, ⟨26, true, (121591/1000000)⟩, ⟨47, true, (79461/200000)⟩, ⟨38, true, (357911/1000000)⟩, ⟨579, true, (224941/1000000)⟩, ⟨457, true, (35101/250000)⟩, ⟨457, false, (110647/500000)⟩, ⟨57, false, (28141/50000)⟩, ⟨47, false, (58477/125000)⟩, ⟨27, true, (32799/200000)⟩, ⟨156, false, (111627/250000)⟩, ⟨456, true, (172937/1000000)⟩, ⟨368, false, (61037/200000)⟩, ⟨356, false, (61857/125000)⟩, ⟨346, false, (491931/1000000)⟩, ⟨234, true, (76529/250000)⟩, ⟨359, true, (80907/250000)⟩, ⟨246, true, (48319/200000)⟩, ⟨145, false, (260861/1000000)⟩, ⟨139, false, (567864815971/1000000000000)⟩, ⟨358, false, (260861/1000000)⟩, ⟨135, false, (51961/62500)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨134, false, (84096785897/100000000000)⟩, ⟨345, false, (260861/1000000)⟩, ⟨129, false, (116327648863/250000000000)⟩, ⟨125, false, (387407097029/500000000000)⟩, ⟨124, false, (21587541371/25000000000)⟩, ⟨48, false, (547737/1000000)⟩, ⟨38, false, (425372292239/1000000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨29, false, (43574892547/100000000000)⟩, ⟨25, false, (119961988001/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15903214103/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨349, true, (413029747581/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (739139/1000000)⟩, ⟨345, true, (10539/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (234822448497/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (14450981949/62500000000)⟩, ⟨34, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 15, 16, 17, 18, 24, 26, 27, 28, 32, 33, 36, 37, 40, 41, 42, 45, 46, 47, 49, 50, 51, 56, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 67, [48, 21, 38], ⟨58, false, (367163/500000)⟩⟩, ⟨.polynomial 68, [15, 75, 58], ⟨38, true, (358701/1000000)⟩⟩, ⟨.polynomial 69, [22, 27, 26], ⟨45, false, (386809/1000000)⟩⟩, ⟨.polynomial 70, [29, 79, 12], ⟨46, false, (145431/1000000)⟩⟩, ⟨.polynomial 70, [81, 80, 13], ⟨47, true, (83077/200000)⟩⟩, ⟨.polynomial 37, [82, 80, 13], ⟨48, true, (95963/200000)⟩⟩, ⟨.polynomial 38, [19, 82, 10], ⟨57, true, (240833/500000)⟩⟩, ⟨.polynomial 39, [80, 13, 68], ⟨235, true, (3489/10000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (3489/10000)⟩, ⟨57, true, (240833/500000)⟩, ⟨48, true, (95963/200000)⟩, ⟨47, true, (83077/200000)⟩, ⟨46, false, (145431/1000000)⟩, ⟨45, false, (386809/1000000)⟩, ⟨38, true, (358701/1000000)⟩, ⟨58, false, (367163/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [76, 75, 23], ⟨129, true, (21191/62500)⟩⟩, ⟨.polynomial 71, [27, 68, 18], ⟨346, true, (86977/200000)⟩⟩, ⟨.polynomial 72, [42, 50, 68], ⟨468, false, (71163/200000)⟩⟩, ⟨.polynomial 42, [73, 42, 71], ⟨156, true, (337283/1000000)⟩⟩, ⟨.polynomial 43, [73, 71, 16], ⟨356, true, (214799/500000)⟩⟩, ⟨.polynomial 73, [43], ⟨236, true, (28763/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 81, 26, 33, 7, 20, 36], ⟨567, true, (62061/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [64, 33, 10, 29, 31, 49, 69], ⟨579, true, (29029/125000)⟩⟩]
def state15 : List Endpoint := [⟨579, true, (29029/125000)⟩, ⟨567, true, (62061/250000)⟩, ⟨236, true, (28763/200000)⟩, ⟨356, true, (214799/500000)⟩, ⟨156, true, (337283/1000000)⟩, ⟨468, false, (71163/200000)⟩, ⟨346, true, (86977/200000)⟩, ⟨129, true, (21191/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,7,4), 6, 0,2, false⟩, [42, 25, 92, 93, 19, 43], ⟨26, true, (123289/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,5, true⟩, [43, 26, 93, 94, 68, 89, 23], ⟨256, false, (56209/200000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 4,5, true⟩, [44, 27, 94, 95, 15, 42], ⟨456, false, (27701/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [65, 27, 94, 96, 98, 17], ⟨36, true, (178737/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [66, 28, 95, 97, 68, 86, 37], ⟨356, false, (122661/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [67, 29, 96, 98, 20, 76], ⟨568, false, (234587/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,9, true⟩, [66, 10, 90, 32, 13, 75], ⟨169, true, (39689/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [2, 8, 82, 84, 103, 25, 6], ⟨27, true, (168733/1000000)⟩⟩]
def state16 : List Endpoint := [⟨27, true, (168733/1000000)⟩, ⟨169, true, (39689/250000)⟩, ⟨568, false, (234587/500000)⟩, ⟨356, false, (122661/250000)⟩, ⟨36, true, (178737/1000000)⟩, ⟨456, false, (27701/100000)⟩, ⟨256, false, (56209/200000)⟩, ⟨26, true, (123289/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [3, 9, 83, 85, 24, 4], ⟨37, true, (175243/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, false⟩, [4, 10, 84, 86, 74, 103, 21], ⟨47, false, (461083/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,3, false⟩, [5, 11, 85, 87, 18, 12], ⟨237, true, (5837/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,4, false⟩, [6, 12, 86, 88, 93, 17], ⟨347, true, (114393/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, true⟩, [7, 13, 87, 89, 70, 9], ⟨457, false, (216333/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,6, true⟩, [8, 14, 88, 90, 61, 58], ⟨467, false, (34083/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,6, false⟩, [9, 15, 89, 91, 90, 18], ⟨167, true, (13873/125000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 5,8, false⟩, [61, 83, 88, 90, 69, 9], ⟨578, false, (131361/500000)⟩⟩]
def state17 : List Endpoint := [⟨578, false, (131361/500000)⟩, ⟨167, true, (13873/125000)⟩, ⟨467, false, (34083/125000)⟩, ⟨457, false, (216333/1000000)⟩, ⟨347, true, (114393/1000000)⟩, ⟨237, true, (5837/62500)⟩, ⟨47, false, (461083/1000000)⟩, ⟨37, true, (175243/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨578, false, (131361/500000)⟩, ⟨167, true, (13873/125000)⟩, ⟨467, false, (34083/125000)⟩, ⟨457, false, (216333/1000000)⟩, ⟨347, true, (114393/1000000)⟩, ⟨237, true, (5837/62500)⟩, ⟨47, false, (461083/1000000)⟩, ⟨37, true, (175243/1000000)⟩, ⟨27, true, (168733/1000000)⟩, ⟨169, true, (39689/250000)⟩, ⟨356, false, (122661/250000)⟩, ⟨36, true, (178737/1000000)⟩, ⟨256, false, (56209/200000)⟩, ⟨26, true, (123289/1000000)⟩, ⟨579, true, (29029/125000)⟩, ⟨567, true, (62061/250000)⟩, ⟨236, true, (28763/200000)⟩, ⟨356, true, (214799/500000)⟩, ⟨156, true, (337283/1000000)⟩, ⟨468, false, (71163/200000)⟩, ⟨346, true, (86977/200000)⟩, ⟨48, true, (95963/200000)⟩, ⟨47, true, (83077/200000)⟩, ⟨15, true, (332503/1000000)⟩, ⟨267, true, (118931/1000000)⟩, ⟨257, true, (1629/10000)⟩, ⟨289, true, (115569/250000)⟩, ⟨467, true, (45877/200000)⟩, ⟨139, true, (94479/250000)⟩, ⟨56, true, (36267/250000)⟩, ⟨457, true, (35101/250000)⟩, ⟨156, false, (111627/250000)⟩, ⟨456, true, (172937/1000000)⟩, ⟨346, false, (491931/1000000)⟩, ⟨234, true, (76529/250000)⟩, ⟨359, true, (80907/250000)⟩, ⟨246, true, (48319/200000)⟩, ⟨145, false, (260861/1000000)⟩, ⟨139, false, (567864815971/1000000000000)⟩, ⟨358, false, (260861/1000000)⟩, ⟨135, false, (51961/62500)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨134, false, (84096785897/100000000000)⟩, ⟨345, false, (260861/1000000)⟩, ⟨129, false, (116327648863/250000000000)⟩, ⟨125, false, (387407097029/500000000000)⟩, ⟨124, false, (21587541371/25000000000)⟩, ⟨48, false, (547737/1000000)⟩, ⟨38, false, (425372292239/1000000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨29, false, (43574892547/100000000000)⟩, ⟨25, false, (119961988001/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15903214103/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨349, true, (413029747581/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (739139/1000000)⟩, ⟨345, true, (10539/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (234822448497/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (14450981949/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 33, 37, 38, 39, 41, 43, 45, 55, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 112] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [13, 77, 36], ⟨24, true, (114471/250000)⟩⟩, ⟨.polynomial 0, [12, 78, 21], ⟨34, true, (353311/500000)⟩⟩, ⟨.polynomial 47, [13, 31, 19], ⟨35, true, (753403/1000000)⟩⟩, ⟨.polynomial 48, [10, 77, 61], ⟨38, true, (361243/1000000)⟩⟩, ⟨.polynomial 74, [9, 29, 66], ⟨235, true, (87323/250000)⟩⟩, ⟨.polynomial 50, [21, 74, 66], ⟨123, true, (65963/200000)⟩⟩, ⟨.polynomial 75, [75, 30, 7], ⟨127, true, (64583/200000)⟩⟩, ⟨.polynomial 51, [76, 75, 16], ⟨129, true, (86189/250000)⟩⟩]
def state18 : List Endpoint := [⟨129, true, (86189/250000)⟩, ⟨127, true, (64583/200000)⟩, ⟨123, true, (65963/200000)⟩, ⟨235, true, (87323/250000)⟩, ⟨38, true, (361243/1000000)⟩, ⟨35, true, (753403/1000000)⟩, ⟨34, true, (353311/500000)⟩, ⟨24, true, (114471/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 76, [12, 68, 35], ⟨346, true, (218389/500000)⟩⟩, ⟨.polynomial 77, [71, 69, 24], ⟨356, true, (108561/250000)⟩⟩, ⟨.polynomial 52, [9, 86, 18, 87, 16], ⟨26, true, (31597/250000)⟩⟩, ⟨.polynomial 78, [9, 86, 7, 88, 58], ⟨36, true, (2833/15625)⟩⟩, ⟨.polynomial 79, [46, 4, 6, 82, 58], ⟨239, true, (301599/1000000)⟩⟩, ⟨.polynomial 80, [8, 73, 29, 75, 23], ⟨237, true, (46733/500000)⟩⟩, ⟨.polynomial 81, [81, 74, 5, 76, 24], ⟨347, true, (1793/15625)⟩⟩, ⟨.polynomial 54, [82, 74, 80, 5, 48], ⟨358, true, (177729/1000000)⟩⟩]
def state19 : List Endpoint := [⟨358, true, (177729/1000000)⟩, ⟨347, true, (1793/15625)⟩, ⟨237, true, (46733/500000)⟩, ⟨239, true, (301599/1000000)⟩, ⟨36, true, (2833/15625)⟩, ⟨26, true, (31597/250000)⟩, ⟨356, true, (108561/250000)⟩, ⟨346, true, (218389/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 9, [79, 75, 0, 77, 26], ⟨138, true, (56749/125000)⟩⟩, ⟨.polynomial 55, [14, 71, 40, 52, 57], ⟨59, true, (21371/100000)⟩⟩, ⟨.polynomial 56, [50, 72, 73, 36, 55], ⟨569, true, (181899/1000000)⟩⟩, ⟨.polynomial 16, [91, 73, 11, 76, 64], ⟨149, true, (159479/1000000)⟩⟩, ⟨.polynomial 82, [8, 52, 97, 10, 53], ⟨56, true, (145833/1000000)⟩⟩, ⟨.polynomial 19, [98, 80, 96, 12, 40], ⟨36, true, (46771/250000)⟩⟩, ⟨.polynomial 83, [0, 40, 1, 83, 32], ⟨16, true, (156249/1000000)⟩⟩, ⟨.polynomial 58, [92, 4, 91, 41, 35], ⟨169, true, (171801/1000000)⟩⟩]
def state20 : List Endpoint := [⟨169, true, (171801/1000000)⟩, ⟨16, true, (156249/1000000)⟩, ⟨36, true, (46771/250000)⟩, ⟨56, true, (145833/1000000)⟩, ⟨149, true, (159479/1000000)⟩, ⟨569, true, (181899/1000000)⟩, ⟨59, true, (21371/100000)⟩, ⟨138, true, (56749/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [46, 84, 100, 9, 26], ⟨37, true, (90409/500000)⟩⟩, ⟨.polynomial 84, [15, 46, 84, 103, 9, 102, 75], ⟨568, true, (376431/1000000)⟩⟩, ⟨.polynomial 22, [93, 3, 83, 4, 89, 103, 68], ⟨56, true, (148447/1000000)⟩⟩, ⟨.polynomial 23, [7, 5, 55, 104, 91, 4, 69], ⟨69, true, (15401/100000)⟩⟩, ⟨.polynomial 24, [91, 96, 82, 44, 63, 97, 40], ⟨139, true, (399267/1000000)⟩⟩, ⟨.polynomial 24, [92, 97, 83, 45, 64, 98, 67], ⟨256, true, (197603/1000000)⟩⟩, ⟨.polynomial 60, [87, 98, 84, 66, 85, 99, 42], ⟨149, true, (32669/200000)⟩⟩, ⟨.polynomial 61, [0, 17, 2, 102, 95, 24, 73], ⟨279, true, (220903/1000000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (220903/1000000)⟩, ⟨149, true, (32669/200000)⟩, ⟨256, true, (197603/1000000)⟩, ⟨139, true, (399267/1000000)⟩, ⟨69, true, (15401/100000)⟩, ⟨56, true, (148447/1000000)⟩, ⟨568, true, (376431/1000000)⟩, ⟨37, true, (90409/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨279, true, (220903/1000000)⟩, ⟨149, true, (32669/200000)⟩, ⟨256, true, (197603/1000000)⟩, ⟨139, true, (399267/1000000)⟩, ⟨69, true, (15401/100000)⟩, ⟨56, true, (148447/1000000)⟩, ⟨568, true, (376431/1000000)⟩, ⟨37, true, (90409/500000)⟩, ⟨169, true, (171801/1000000)⟩, ⟨36, true, (46771/250000)⟩, ⟨59, true, (21371/100000)⟩, ⟨138, true, (56749/125000)⟩, ⟨347, true, (1793/15625)⟩, ⟨237, true, (46733/500000)⟩, ⟨239, true, (301599/1000000)⟩, ⟨26, true, (31597/250000)⟩, ⟨356, true, (108561/250000)⟩, ⟨346, true, (218389/500000)⟩, ⟨123, true, (65963/200000)⟩, ⟨35, true, (753403/1000000)⟩, ⟨578, false, (131361/500000)⟩, ⟨167, true, (13873/125000)⟩, ⟨467, false, (34083/125000)⟩, ⟨457, false, (216333/1000000)⟩, ⟨47, false, (461083/1000000)⟩, ⟨27, true, (168733/1000000)⟩, ⟨356, false, (122661/250000)⟩, ⟨579, true, (29029/125000)⟩, ⟨567, true, (62061/250000)⟩, ⟨236, true, (28763/200000)⟩, ⟨468, false, (71163/200000)⟩, ⟨48, true, (95963/200000)⟩, ⟨47, true, (83077/200000)⟩, ⟨15, true, (332503/1000000)⟩, ⟨289, true, (115569/250000)⟩, ⟨457, true, (35101/250000)⟩, ⟨156, false, (111627/250000)⟩, ⟨346, false, (491931/1000000)⟩, ⟨359, true, (80907/250000)⟩, ⟨246, true, (48319/200000)⟩, ⟨145, false, (260861/1000000)⟩, ⟨358, false, (260861/1000000)⟩, ⟨135, false, (51961/62500)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨134, false, (84096785897/100000000000)⟩, ⟨345, false, (260861/1000000)⟩, ⟨129, false, (116327648863/250000000000)⟩, ⟨124, false, (21587541371/25000000000)⟩, ⟨48, false, (547737/1000000)⟩, ⟨38, false, (425372292239/1000000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨29, false, (43574892547/100000000000)⟩, ⟨25, false, (119961988001/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨349, true, (413029747581/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (739139/1000000)⟩, ⟨345, true, (10539/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (234822448497/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (14450981949/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 17, 18, 19, 21, 22, 23, 26, 29, 32, 33, 34, 35, 38, 40, 42, 46, 47, 48, 51, 53, 54, 55, 58, 62, 63, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 62, [77, 0, 76, 70, 32, 68, 52], ⟨467, true, (118017/500000)⟩⟩, ⟨.polynomial 62, [23, 53, 78, 1, 33, 69, 77], ⟨249, false, (80159/125000)⟩⟩, ⟨.polynomial 26, [79, 36, 77, 72, 33, 70, 54], ⟨468, true, (3013/10000)⟩⟩, ⟨.polynomial 63, [0, 17, 62, 73, 68, 71, 40], ⟨289, true, (234333/500000)⟩⟩, ⟨.polynomial 27, [81, 15, 79, 70, 35, 65, 34], ⟨13, true, (21863/50000)⟩⟩, ⟨.polynomial 64, [78, 65, 40, 34, 76, 21, 42], ⟨257, true, (84347/500000)⟩⟩, ⟨.polynomial 85, [25, 7, 39, 70, 1, 62, 48], ⟨49, true, (181063/500000)⟩⟩, ⟨.polynomial 86, [8, 67, 10, 6, 71, 28, 51], ⟨679, true, (92317/500000)⟩⟩]
def state22 : List Endpoint := [⟨679, true, (92317/500000)⟩, ⟨49, true, (181063/500000)⟩, ⟨257, true, (84347/500000)⟩, ⟨13, true, (21863/50000)⟩, ⟨289, true, (234333/500000)⟩, ⟨468, true, (3013/10000)⟩, ⟨249, false, (80159/125000)⟩, ⟨467, true, (118017/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [23, 85, 47], ⟨24, true, (460983/1000000)⟩⟩, ⟨.polynomial 66, [24, 14, 11], ⟨25, true, (236219/500000)⟩⟩, ⟨.polynomial 33, [19, 87, 27], ⟨34, true, (358431/500000)⟩⟩, ⟨.polynomial 33, [62, 20, 88], ⟨346, false, (488701/1000000)⟩⟩, ⟨.polynomial 34, [62, 7, 75], ⟨15, true, (345023/1000000)⟩⟩, ⟨.polynomial 35, [22, 18, 29], ⟨35, true, (30791/40000)⟩⟩, ⟨.polynomial 36, [64, 21, 76], ⟨57, false, (278779/500000)⟩⟩, ⟨.polynomial 69, [47, 0, 38], ⟨45, false, (179253/500000)⟩⟩]
def state23 : List Endpoint := [⟨45, false, (179253/500000)⟩, ⟨57, false, (278779/500000)⟩, ⟨35, true, (30791/40000)⟩, ⟨15, true, (345023/1000000)⟩, ⟨346, false, (488701/1000000)⟩, ⟨34, true, (358431/500000)⟩, ⟨25, true, (236219/500000)⟩, ⟨24, true, (460983/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 70, [40, 92, 15], ⟨46, false, (132049/1000000)⟩⟩, ⟨.polynomial 70, [94, 93, 16], ⟨47, true, (211017/500000)⟩⟩, ⟨.polynomial 37, [95, 93, 15], ⟨48, true, (4873/10000)⟩⟩, ⟨.polynomial 38, [24, 95, 47], ⟨57, true, (489691/1000000)⟩⟩, ⟨.polynomial 87, [5, 94, 40], ⟨58, false, (9091/12500)⟩⟩, ⟨.polynomial 88, [97, 25, 13], ⟨79, true, (107911/250000)⟩⟩, ⟨.polynomial 39, [35, 16, 84], ⟨235, true, (8879/25000)⟩⟩, ⟨.polynomial 40, [92, 91, 31], ⟨129, true, (357801/1000000)⟩⟩]
def state24 : List Endpoint := [⟨129, true, (357801/1000000)⟩, ⟨235, true, (8879/25000)⟩, ⟨79, true, (107911/250000)⟩, ⟨58, false, (9091/12500)⟩, ⟨57, true, (489691/1000000)⟩, ⟨48, true, (4873/10000)⟩, ⟨47, true, (211017/500000)⟩, ⟨46, false, (132049/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 71, [36, 84, 23], ⟨346, true, (221893/500000)⟩⟩, ⟨.polynomial 72, [13, 68, 84], ⟨468, false, (70517/200000)⟩⟩, ⟨.polynomial 42, [89, 52, 87], ⟨156, true, (68299/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [79, 95, 31, 42, 105, 100, 83], ⟨456, true, (174793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [80, 96, 32, 43, 8, 22, 55], ⟨567, true, (15977/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,5, true⟩, [80, 4, 106, 38, 15, 107], ⟨56, true, (74693/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,5, true⟩, [81, 5, 107, 39, 80, 97], ⟨356, false, (243727/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,8, true⟩, [82, 6, 108, 40, 80, 74], ⟨368, false, (76293/250000)⟩⟩]
def state25 : List Endpoint := [⟨368, false, (76293/250000)⟩, ⟨356, false, (243727/500000)⟩, ⟨56, true, (74693/500000)⟩, ⟨567, true, (15977/62500)⟩, ⟨456, true, (174793/1000000)⟩, ⟨156, true, (68299/200000)⟩, ⟨468, false, (70517/200000)⟩, ⟨346, true, (221893/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [83, 7, 109, 41, 42, 70, 88], ⟨569, true, (190579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [84, 45, 15, 40, 43, 71, 89], ⟨579, true, (237623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, false⟩, [84, 96, 14, 41, 23, 101], ⟨347, true, (1826/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [85, 97, 15, 42, 16, 100, 92], ⟨478, true, (137107/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,2, false⟩, [60, 35, 112, 113, 27, 61], ⟨26, true, (127013/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,9, true⟩, [61, 36, 113, 114, 30, 15], ⟨69, true, (80051/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,5, true⟩, [62, 37, 114, 115, 91, 111, 32], ⟨256, false, (137611/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 4,5, true⟩, [63, 38, 115, 116, 23, 62], ⟨456, false, (3219/12500)⟩⟩]
def state26 : List Endpoint := [⟨456, false, (3219/12500)⟩, ⟨256, false, (137611/500000)⟩, ⟨69, true, (80051/500000)⟩, ⟨26, true, (127013/1000000)⟩, ⟨478, true, (137107/1000000)⟩, ⟨347, true, (1826/15625)⟩, ⟨579, true, (237623/1000000)⟩, ⟨569, true, (190579/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨456, false, (3219/12500)⟩, ⟨256, false, (137611/500000)⟩, ⟨69, true, (80051/500000)⟩, ⟨26, true, (127013/1000000)⟩, ⟨478, true, (137107/1000000)⟩, ⟨347, true, (1826/15625)⟩, ⟨579, true, (237623/1000000)⟩, ⟨569, true, (190579/1000000)⟩, ⟨368, false, (76293/250000)⟩, ⟨356, false, (243727/500000)⟩, ⟨56, true, (74693/500000)⟩, ⟨567, true, (15977/62500)⟩, ⟨456, true, (174793/1000000)⟩, ⟨156, true, (68299/200000)⟩, ⟨468, false, (70517/200000)⟩, ⟨346, true, (221893/500000)⟩, ⟨129, true, (357801/1000000)⟩, ⟨235, true, (8879/25000)⟩, ⟨58, false, (9091/12500)⟩, ⟨48, true, (4873/10000)⟩, ⟨47, true, (211017/500000)⟩, ⟨46, false, (132049/1000000)⟩, ⟨45, false, (179253/500000)⟩, ⟨35, true, (30791/40000)⟩, ⟨15, true, (345023/1000000)⟩, ⟨346, false, (488701/1000000)⟩, ⟨25, true, (236219/500000)⟩, ⟨679, true, (92317/500000)⟩, ⟨49, true, (181063/500000)⟩, ⟨257, true, (84347/500000)⟩, ⟨289, true, (234333/500000)⟩, ⟨468, true, (3013/10000)⟩, ⟨249, false, (80159/125000)⟩, ⟨467, true, (118017/500000)⟩, ⟨149, true, (32669/200000)⟩, ⟨256, true, (197603/1000000)⟩, ⟨568, true, (376431/1000000)⟩, ⟨36, true, (46771/250000)⟩, ⟨356, true, (108561/250000)⟩, ⟨123, true, (65963/200000)⟩, ⟨236, true, (28763/200000)⟩, ⟨156, false, (111627/250000)⟩, ⟨359, true, (80907/250000)⟩, ⟨246, true, (48319/200000)⟩, ⟨145, false, (260861/1000000)⟩, ⟨358, false, (260861/1000000)⟩, ⟨135, false, (51961/62500)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨134, false, (84096785897/100000000000)⟩, ⟨345, false, (260861/1000000)⟩, ⟨129, false, (116327648863/250000000000)⟩, ⟨124, false, (21587541371/25000000000)⟩, ⟨48, false, (547737/1000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨29, false, (43574892547/100000000000)⟩, ⟨25, false, (119961988001/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨349, true, (413029747581/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (739139/1000000)⟩, ⟨345, true, (10539/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (234822448497/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (14450981949/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 26, 27, 28, 30, 32, 33, 34, 36, 37, 38, 39, 41, 42, 46, 49, 56, 58, 69, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [52, 31, 78, 80, 18, 60], ⟨568, false, (464521/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 2,1, true⟩, [26, 34, 64, 6, 40, 76, 73], ⟨127, true, (165169/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 4,5, true⟩, [27, 35, 65, 7, 51, 2], ⟨457, false, (210421/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,8, false⟩, [28, 36, 66, 8, 48, 63, 2], ⟨578, false, (260061/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [13, 15, 67, 69, 86, 30, 7], ⟨27, true, (171881/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [14, 16, 68, 70, 28, 42], ⟨37, true, (45639/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, false⟩, [15, 17, 69, 71, 60, 87, 27], ⟨47, false, (456517/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,3, false⟩, [16, 18, 70, 72, 24, 47], ⟨237, true, (47599/500000)⟩⟩]
def state27 : List Endpoint := [⟨237, true, (47599/500000)⟩, ⟨47, false, (456517/1000000)⟩, ⟨37, true, (45639/250000)⟩, ⟨27, true, (171881/1000000)⟩, ⟨578, false, (260061/1000000)⟩, ⟨457, false, (210421/1000000)⟩, ⟨127, true, (165169/500000)⟩, ⟨568, false, (464521/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,6, true⟩, [17, 19, 71, 73, 33, 20], ⟨467, false, (268877/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, true⟩, [18, 20, 72, 74, 55, 50], ⟨157, false, (599333/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,6, false⟩, [19, 21, 73, 75, 74, 23], ⟨167, true, (28481/250000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,5, false⟩, [19, 68, 72, 74, 81, 23, 71], ⟨457, true, (35243/250000)⟩⟩, ⟨.polynomial 46, [15, 92, 55], ⟨24, true, (57701/125000)⟩⟩, ⟨.polynomial 0, [50, 93, 28], ⟨34, true, (72387/100000)⟩⟩, ⟨.polynomial 47, [51, 24, 52], ⟨35, true, (385357/500000)⟩⟩, ⟨.polynomial 48, [9, 92, 76], ⟨38, true, (92139/250000)⟩⟩]
def state28 : List Endpoint := [⟨38, true, (92139/250000)⟩, ⟨35, true, (385357/500000)⟩, ⟨34, true, (72387/100000)⟩, ⟨24, true, (57701/125000)⟩, ⟨457, true, (35243/250000)⟩, ⟨167, true, (28481/250000)⟩, ⟨157, false, (599333/1000000)⟩, ⟨467, false, (268877/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 89, [26, 94, 52], ⟨58, true, (618817/1000000)⟩⟩, ⟨.polynomial 90, [96, 19, 44], ⟨79, true, (54717/125000)⟩⟩, ⟨.polynomial 74, [10, 47, 83], ⟨235, true, (89223/250000)⟩⟩, ⟨.polynomial 91, [54, 91, 32], ⟨125, true, (316049/500000)⟩⟩, ⟨.polynomial 76, [25, 83, 53], ⟨346, true, (222949/500000)⟩⟩, ⟨.polynomial 77, [86, 84, 32], ⟨356, true, (13801/31250)⟩⟩, ⟨.polynomial 52, [9, 101, 17, 102, 15], ⟨26, true, (32263/250000)⟩⟩, ⟨.polynomial 92, [103, 5, 51, 102, 16], ⟨69, true, (32589/200000)⟩⟩]
def state29 : List Endpoint := [⟨69, true, (32589/200000)⟩, ⟨26, true, (32263/250000)⟩, ⟨356, true, (13801/31250)⟩, ⟨346, true, (222949/500000)⟩, ⟨125, true, (316049/500000)⟩, ⟨235, true, (89223/250000)⟩, ⟨79, true, (54717/125000)⟩, ⟨58, true, (618817/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 53, [10, 89, 18, 94, 77], ⟨347, true, (118001/1000000)⟩⟩, ⟨.polynomial 80, [6, 88, 65, 90, 34], ⟨237, true, (11941/125000)⟩⟩, ⟨.polynomial 54, [96, 88, 94, 4, 51], ⟨358, true, (18031/100000)⟩⟩, ⟨.polynomial 9, [93, 89, 0, 91, 36], ⟨138, true, (91491/200000)⟩⟩, ⟨.polynomial 93, [104, 62, 103, 87, 60], ⟨145, true, (16857/100000)⟩⟩, ⟨.polynomial 55, [14, 87, 53, 71, 75], ⟨59, true, (5513/25000)⟩⟩, ⟨.polynomial 94, [13, 89, 0, 90, 52], ⟨589, true, (54433/250000)⟩⟩, ⟨.polynomial 12, [107, 89, 11, 90, 75], ⟨259, true, (62251/200000)⟩⟩]
def state30 : List Endpoint := [⟨259, true, (62251/200000)⟩, ⟨589, true, (54433/250000)⟩, ⟨59, true, (5513/25000)⟩, ⟨145, true, (16857/100000)⟩, ⟨138, true, (91491/200000)⟩, ⟨358, true, (18031/100000)⟩, ⟨237, true, (11941/125000)⟩, ⟨347, true, (118001/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨259, true, (62251/200000)⟩, ⟨589, true, (54433/250000)⟩, ⟨59, true, (5513/25000)⟩, ⟨145, true, (16857/100000)⟩, ⟨138, true, (91491/200000)⟩, ⟨358, true, (18031/100000)⟩, ⟨237, true, (11941/125000)⟩, ⟨347, true, (118001/1000000)⟩, ⟨69, true, (32589/200000)⟩, ⟨26, true, (32263/250000)⟩, ⟨356, true, (13801/31250)⟩, ⟨346, true, (222949/500000)⟩, ⟨38, true, (92139/250000)⟩, ⟨35, true, (385357/500000)⟩, ⟨34, true, (72387/100000)⟩, ⟨457, true, (35243/250000)⟩, ⟨167, true, (28481/250000)⟩, ⟨157, false, (599333/1000000)⟩, ⟨467, false, (268877/1000000)⟩, ⟨47, false, (456517/1000000)⟩, ⟨27, true, (171881/1000000)⟩, ⟨578, false, (260061/1000000)⟩, ⟨457, false, (210421/1000000)⟩, ⟨127, true, (165169/500000)⟩, ⟨256, false, (137611/500000)⟩, ⟨478, true, (137107/1000000)⟩, ⟨579, true, (237623/1000000)⟩, ⟨569, true, (190579/1000000)⟩, ⟨368, false, (76293/250000)⟩, ⟨356, false, (243727/500000)⟩, ⟨567, true, (15977/62500)⟩, ⟨456, true, (174793/1000000)⟩, ⟨156, true, (68299/200000)⟩, ⟨468, false, (70517/200000)⟩, ⟨129, true, (357801/1000000)⟩, ⟨48, true, (4873/10000)⟩, ⟨47, true, (211017/500000)⟩, ⟨15, true, (345023/1000000)⟩, ⟨346, false, (488701/1000000)⟩, ⟨289, true, (234333/500000)⟩, ⟨256, true, (197603/1000000)⟩, ⟨36, true, (46771/250000)⟩, ⟨123, true, (65963/200000)⟩, ⟨236, true, (28763/200000)⟩, ⟨156, false, (111627/250000)⟩, ⟨359, true, (80907/250000)⟩, ⟨145, false, (260861/1000000)⟩, ⟨358, false, (260861/1000000)⟩, ⟨135, false, (51961/62500)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨134, false, (84096785897/100000000000)⟩, ⟨345, false, (260861/1000000)⟩, ⟨129, false, (116327648863/250000000000)⟩, ⟨124, false, (21587541371/25000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨29, false, (43574892547/100000000000)⟩, ⟨25, false, (119961988001/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨349, true, (413029747581/1000000000000)⟩, ⟨134, true, (739139/1000000)⟩, ⟨345, true, (10539/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (234822448497/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (14450981949/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 20, 21, 22, 23, 25, 27, 28, 29, 30, 33, 36, 38, 39, 40, 41, 43, 44, 45, 46, 48, 51, 52, 56, 57, 62, 67, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 82, [41, 31, 80, 10, 38], ⟨56, true, (37739/250000)⟩⟩, ⟨.polynomial 19, [81, 64, 79, 12, 34], ⟨36, true, (191203/1000000)⟩⟩, ⟨.polynomial 83, [0, 34, 1, 67, 31], ⟨16, true, (162751/1000000)⟩⟩, ⟨.polynomial 58, [75, 30, 74, 35, 27], ⟨169, true, (11237/62500)⟩⟩, ⟨.polynomial 59, [40, 68, 83, 11, 22], ⟨37, true, (46697/250000)⟩⟩, ⟨.polynomial 95, [81, 3, 36, 87, 45, 19, 59], ⟨246, true, (12351/50000)⟩⟩, ⟨.polynomial 84, [16, 41, 69, 87, 11, 86, 61], ⟨568, true, (192827/500000)⟩⟩, ⟨.polynomial 22, [77, 4, 10, 5, 74, 87, 57], ⟨56, true, (76349/500000)⟩⟩]
def state31 : List Endpoint := [⟨56, true, (76349/500000)⟩, ⟨568, true, (192827/500000)⟩, ⟨246, true, (12351/50000)⟩, ⟨37, true, (46697/250000)⟩, ⟨169, true, (11237/62500)⟩, ⟨16, true, (162751/1000000)⟩, ⟨36, true, (191203/1000000)⟩, ⟨56, true, (37739/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 24, [75, 79, 67, 51, 53, 80, 32], ⟨139, true, (203857/500000)⟩⟩, ⟨.polynomial 60, [12, 80, 68, 3, 69, 81, 33], ⟨149, true, (171857/1000000)⟩⟩, ⟨.polynomial 61, [0, 16, 1, 84, 78, 33, 60], ⟨279, true, (4537/20000)⟩⟩, ⟨.polynomial 96, [40, 67, 24, 82, 9, 11, 3], ⟨239, false, (531889/1000000)⟩⟩, ⟨.polynomial 62, [92, 1, 91, 85, 48, 83, 68], ⟨467, true, (119361/500000)⟩⟩, ⟨.polynomial 62, [31, 69, 93, 2, 49, 84, 92], ⟨249, false, (152733/250000)⟩⟩, ⟨.polynomial 26, [94, 53, 92, 87, 49, 85, 70], ⟨468, true, (304261/1000000)⟩⟩, ⟨.polynomial 27, [95, 19, 93, 84, 50, 80, 48], ⟨13, true, (222077/500000)⟩⟩]
def state32 : List Endpoint := [⟨13, true, (222077/500000)⟩, ⟨468, true, (304261/1000000)⟩, ⟨249, false, (152733/250000)⟩, ⟨467, true, (119361/500000)⟩, ⟨239, false, (531889/1000000)⟩, ⟨279, true, (4537/20000)⟩, ⟨149, true, (171857/1000000)⟩, ⟨139, true, (203857/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 64, [92, 80, 31, 59, 90, 26, 54], ⟨257, true, (85691/500000)⟩⟩, ⟨.polynomial 97, [7, 60, 51, 28, 90, 82, 70], ⟨369, true, (131983/500000)⟩⟩, ⟨.polynomial 85, [31, 8, 55, 86, 2, 78, 66], ⟨49, true, (380409/1000000)⟩⟩, ⟨.polynomial 86, [9, 83, 10, 6, 87, 35, 69], ⟨679, true, (190693/1000000)⟩⟩, ⟨.polynomial 98, [90, 78, 51, 82, 30, 45, 58], ⟨578, true, (94627/500000)⟩⟩, ⟨.polynomial 99, [88, 79, 53, 83, 86, 0, 50], ⟨178, true, (121139/500000)⟩⟩, ⟨.polynomial 31, [31, 102, 16], ⟨24, true, (29317/62500)⟩⟩, ⟨.polynomial 66, [32, 15, 63], ⟨25, true, (479353/1000000)⟩⟩]
def state33 : List Endpoint := [⟨25, true, (479353/1000000)⟩, ⟨24, true, (29317/62500)⟩, ⟨178, true, (121139/500000)⟩, ⟨578, true, (94627/500000)⟩, ⟨679, true, (190693/1000000)⟩, ⟨49, true, (380409/1000000)⟩, ⟨369, true, (131983/500000)⟩, ⟨257, true, (85691/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 33, [22, 104, 35], ⟨34, true, (730101/1000000)⟩⟩, ⟨.polynomial 33, [80, 23, 105], ⟨346, false, (242291/500000)⟩⟩, ⟨.polynomial 100, [81, 38, 75], ⟨48, false, (67889/125000)⟩⟩, ⟨.polynomial 100, [82, 62, 76], ⟨38, false, (26523/62500)⟩⟩, ⟨.polynomial 34, [82, 12, 95], ⟨15, true, (351917/1000000)⟩⟩, ⟨.polynomial 35, [27, 21, 39], ⟨35, true, (785533/1000000)⟩⟩, ⟨.polynomial 36, [84, 25, 96], ⟨57, false, (137897/250000)⟩⟩, ⟨.polynomial 101, [29, 28, 96], ⟨13, true, (223477/500000)⟩⟩]
def state34 : List Endpoint := [⟨13, true, (223477/500000)⟩, ⟨57, false, (137897/250000)⟩, ⟨35, true, (785533/1000000)⟩, ⟨15, true, (351917/1000000)⟩, ⟨38, false, (26523/62500)⟩, ⟨48, false, (67889/125000)⟩, ⟨346, false, (242291/500000)⟩, ⟨34, true, (730101/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨13, true, (223477/500000)⟩, ⟨57, false, (137897/250000)⟩, ⟨35, true, (785533/1000000)⟩, ⟨15, true, (351917/1000000)⟩, ⟨38, false, (26523/62500)⟩, ⟨48, false, (67889/125000)⟩, ⟨346, false, (242291/500000)⟩, ⟨34, true, (730101/1000000)⟩, ⟨25, true, (479353/1000000)⟩, ⟨24, true, (29317/62500)⟩, ⟨178, true, (121139/500000)⟩, ⟨679, true, (190693/1000000)⟩, ⟨49, true, (380409/1000000)⟩, ⟨369, true, (131983/500000)⟩, ⟨257, true, (85691/500000)⟩, ⟨468, true, (304261/1000000)⟩, ⟨249, false, (152733/250000)⟩, ⟨467, true, (119361/500000)⟩, ⟨239, false, (531889/1000000)⟩, ⟨149, true, (171857/1000000)⟩, ⟨139, true, (203857/500000)⟩, ⟨56, true, (76349/500000)⟩, ⟨568, true, (192827/500000)⟩, ⟨246, true, (12351/50000)⟩, ⟨37, true, (46697/250000)⟩, ⟨169, true, (11237/62500)⟩, ⟨36, true, (191203/1000000)⟩, ⟨589, true, (54433/250000)⟩, ⟨59, true, (5513/25000)⟩, ⟨145, true, (16857/100000)⟩, ⟨237, true, (11941/125000)⟩, ⟨347, true, (118001/1000000)⟩, ⟨69, true, (32589/200000)⟩, ⟨26, true, (32263/250000)⟩, ⟨356, true, (13801/31250)⟩, ⟨157, false, (599333/1000000)⟩, ⟨47, false, (456517/1000000)⟩, ⟨27, true, (171881/1000000)⟩, ⟨578, false, (260061/1000000)⟩, ⟨457, false, (210421/1000000)⟩, ⟨579, true, (237623/1000000)⟩, ⟨368, false, (76293/250000)⟩, ⟨567, true, (15977/62500)⟩, ⟨47, true, (211017/500000)⟩, ⟨256, true, (197603/1000000)⟩, ⟨123, true, (65963/200000)⟩, ⟨156, false, (111627/250000)⟩, ⟨359, true, (80907/250000)⟩, ⟨145, false, (260861/1000000)⟩, ⟨358, false, (260861/1000000)⟩, ⟨135, false, (51961/62500)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨345, false, (260861/1000000)⟩, ⟨129, false, (116327648863/250000000000)⟩, ⟨124, false, (21587541371/25000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨29, false, (43574892547/100000000000)⟩, ⟨25, false, (119961988001/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨349, true, (413029747581/1000000000000)⟩, ⟨345, true, (10539/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (14450981949/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 33, 34, 35, 38, 39, 40, 41, 42, 49, 51, 52, 53, 54, 58, 60, 62, 68, 72, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 102, [26, 32, 13], ⟨39, true, (309057/500000)⟩⟩, ⟨.polynomial 69, [44, 2, 40], ⟨45, false, (13599/40000)⟩⟩, ⟨.polynomial 70, [81, 80, 19], ⟨47, true, (212361/500000)⟩⟩, ⟨.polynomial 37, [82, 80, 18], ⟨48, true, (490261/1000000)⟩⟩, ⟨.polynomial 38, [25, 82, 46], ⟨57, true, (50133/100000)⟩⟩, ⟨.polynomial 103, [26, 82, 27], ⟨58, true, (78919/125000)⟩⟩, ⟨.polynomial 87, [7, 82, 44], ⟨58, false, (718649/1000000)⟩⟩, ⟨.polynomial 39, [37, 21, 74], ⟨235, true, (35991/100000)⟩⟩]
def state35 : List Endpoint := [⟨235, true, (35991/100000)⟩, ⟨58, false, (718649/1000000)⟩, ⟨58, true, (78919/125000)⟩, ⟨57, true, (50133/100000)⟩, ⟨48, true, (490261/1000000)⟩, ⟨47, true, (212361/500000)⟩, ⟨45, false, (13599/40000)⟩, ⟨39, true, (309057/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 104, [26, 61, 28], ⟨123, false, (294743/500000)⟩⟩, ⟨.polynomial 71, [40, 74, 26], ⟨346, true, (449723/1000000)⟩⟩, ⟨.polynomial 72, [16, 74, 25], ⟨348, true, (98679/1000000)⟩⟩, ⟨.polynomial 72, [17, 62, 75], ⟨468, false, (174233/500000)⟩⟩, ⟨.polynomial 105, [47, 50, 22], ⟨158, false, (154279/250000)⟩⟩, ⟨.polynomial 73, [54], ⟨236, true, (35957/250000)⟩⟩, ⟨.polynomial 106, [43], ⟨134, false, (83143/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [72, 86, 47, 48, 10, 29, 55], ⟨567, true, (261419/1000000)⟩⟩]
def state36 : List Endpoint := [⟨567, true, (261419/1000000)⟩, ⟨134, false, (83143/100000)⟩, ⟨236, true, (35957/250000)⟩, ⟨158, false, (154279/250000)⟩, ⟨468, false, (174233/500000)⟩, ⟨348, true, (98679/1000000)⟩, ⟨346, true, (449723/1000000)⟩, ⟨123, false, (294743/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 0,9, true⟩, [72, 6, 95, 42, 15, 28], ⟨69, true, (21173/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,5, true⟩, [73, 7, 96, 43, 72, 87], ⟨356, false, (482097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,8, true⟩, [74, 8, 97, 44, 22, 69], ⟨368, false, (12121/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [75, 9, 98, 45, 22, 87, 48], ⟨156, true, (172423/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [76, 10, 99, 46, 48, 67, 81], ⟨569, true, (39099/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [76, 55, 42, 47, 21, 24], ⟨16, true, (81513/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 56, 43, 48, 18, 11, 84], ⟨468, true, (30507/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, false⟩, [78, 90, 18, 47, 30, 93], ⟨347, true, (29889/250000)⟩⟩]
def state37 : List Endpoint := [⟨347, true, (29889/250000)⟩, ⟨468, true, (30507/100000)⟩, ⟨16, true, (81513/500000)⟩, ⟨569, true, (39099/200000)⟩, ⟨156, true, (172423/500000)⟩, ⟨368, false, (12121/40000)⟩, ⟨356, false, (482097/1000000)⟩, ⟨69, true, (21173/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [79, 91, 19, 48, 20, 13, 86], ⟨478, true, (140863/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,2, false⟩, [61, 42, 103, 104, 34, 62], ⟨26, true, (32643/250000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,5, true⟩, [62, 43, 104, 105, 84, 101, 40], ⟨256, false, (67857/250000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 4,5, true⟩, [63, 44, 105, 106, 25, 66], ⟨456, false, (9773/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [33, 5, 105, 107, 21, 90], ⟨568, false, (14269/31250)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,4, false⟩, [30, 13, 107, 50, 109, 65], ⟨46, false, (62101/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,5, false⟩, [31, 14, 108, 51, 31], ⟨56, false, (197169/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [22, 97, 103, 17, 106, 101, 60], ⟨456, true, (89999/500000)⟩⟩]
def state38 : List Endpoint := [⟨456, true, (89999/500000)⟩, ⟨56, false, (197169/1000000)⟩, ⟨46, false, (62101/500000)⟩, ⟨568, false, (14269/31250)⟩, ⟨456, false, (9773/40000)⟩, ⟨256, false, (67857/250000)⟩, ⟨26, true, (32643/250000)⟩, ⟨478, true, (140863/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨456, true, (89999/500000)⟩, ⟨56, false, (197169/1000000)⟩, ⟨46, false, (62101/500000)⟩, ⟨568, false, (14269/31250)⟩, ⟨456, false, (9773/40000)⟩, ⟨256, false, (67857/250000)⟩, ⟨26, true, (32643/250000)⟩, ⟨478, true, (140863/1000000)⟩, ⟨347, true, (29889/250000)⟩, ⟨468, true, (30507/100000)⟩, ⟨16, true, (81513/500000)⟩, ⟨569, true, (39099/200000)⟩, ⟨156, true, (172423/500000)⟩, ⟨368, false, (12121/40000)⟩, ⟨356, false, (482097/1000000)⟩, ⟨69, true, (21173/125000)⟩, ⟨567, true, (261419/1000000)⟩, ⟨134, false, (83143/100000)⟩, ⟨236, true, (35957/250000)⟩, ⟨158, false, (154279/250000)⟩, ⟨468, false, (174233/500000)⟩, ⟨348, true, (98679/1000000)⟩, ⟨235, true, (35991/100000)⟩, ⟨58, true, (78919/125000)⟩, ⟨47, true, (212361/500000)⟩, ⟨45, false, (13599/40000)⟩, ⟨35, true, (785533/1000000)⟩, ⟨15, true, (351917/1000000)⟩, ⟨346, false, (242291/500000)⟩, ⟨25, true, (479353/1000000)⟩, ⟨679, true, (190693/1000000)⟩, ⟨49, true, (380409/1000000)⟩, ⟨257, true, (85691/500000)⟩, ⟨249, false, (152733/250000)⟩, ⟨467, true, (119361/500000)⟩, ⟨149, true, (171857/1000000)⟩, ⟨139, true, (203857/500000)⟩, ⟨56, true, (76349/500000)⟩, ⟨246, true, (12351/50000)⟩, ⟨169, true, (11237/62500)⟩, ⟨36, true, (191203/1000000)⟩, ⟨589, true, (54433/250000)⟩, ⟨59, true, (5513/25000)⟩, ⟨145, true, (16857/100000)⟩, ⟨256, true, (197603/1000000)⟩, ⟨123, true, (65963/200000)⟩, ⟨156, false, (111627/250000)⟩, ⟨359, true, (80907/250000)⟩, ⟨145, false, (260861/1000000)⟩, ⟨358, false, (260861/1000000)⟩, ⟨135, false, (51961/62500)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨345, false, (260861/1000000)⟩, ⟨129, false, (116327648863/250000000000)⟩, ⟨124, false, (21587541371/25000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨29, false, (43574892547/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨349, true, (413029747581/1000000000000)⟩, ⟨345, true, (10539/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (14450981949/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 29, 30, 34, 35, 38, 40, 43, 44, 46, 48, 49, 51, 52, 53, 55, 57, 58, 59, 60, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [53, 39, 70, 71, 54, 35], ⟨146, false, (30249/62500)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 2,1, true⟩, [29, 35, 65, 9, 46, 74, 72], ⟨127, true, (333669/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 4,5, true⟩, [30, 36, 66, 10, 54, 6], ⟨457, false, (103359/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,8, false⟩, [31, 37, 67, 11, 52, 64, 6], ⟨578, false, (254697/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [18, 20, 68, 70, 84, 33, 10], ⟨27, true, (87389/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [19, 21, 69, 71, 31, 45], ⟨37, true, (188419/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, false⟩, [20, 22, 70, 72, 62, 85, 8], ⟨47, false, (451533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, false⟩, [21, 23, 71, 73, 62, 8], ⟨57, false, (109731/200000)⟩⟩]
def state39 : List Endpoint := [⟨57, false, (109731/200000)⟩, ⟨47, false, (451533/1000000)⟩, ⟨37, true, (188419/1000000)⟩, ⟨27, true, (87389/500000)⟩, ⟨578, false, (254697/1000000)⟩, ⟨457, false, (103359/500000)⟩, ⟨127, true, (333669/1000000)⟩, ⟨146, false, (30249/62500)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 2,3, false⟩, [22, 24, 72, 74, 30, 26], ⟨237, true, (48587/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, true⟩, [23, 25, 73, 75, 26, 52, 8], ⟨147, false, (285749/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,6, true⟩, [24, 26, 74, 76, 38, 10], ⟨467, false, (262901/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, true⟩, [25, 27, 75, 77, 61, 57], ⟨157, false, (298377/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,6, true⟩, [26, 28, 76, 78, 26], ⟨567, false, (296097/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,6, false⟩, [27, 29, 77, 79, 78, 25], ⟨167, true, (14619/125000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,5, false⟩, [27, 72, 76, 78, 83, 14, 75], ⟨457, true, (142909/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,8, false⟩, [28, 73, 77, 79, 66, 35], ⟨478, false, (89213/500000)⟩⟩]
def state40 : List Endpoint := [⟨478, false, (89213/500000)⟩, ⟨457, true, (142909/1000000)⟩, ⟨167, true, (14619/125000)⟩, ⟨567, false, (296097/1000000)⟩, ⟨157, false, (298377/500000)⟩, ⟨467, false, (262901/1000000)⟩, ⟨147, false, (285749/500000)⟩, ⟨237, true, (48587/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,8,6), 7, 5,9, false⟩, [29, 74, 78, 80, 63, 27, 57], ⟨579, true, (60411/250000)⟩⟩, ⟨.polynomial 46, [23, 95, 55], ⟨24, true, (7353/15625)⟩⟩, ⟨.polynomial 107, [24, 33, 88], ⟨29, true, (98239/250000)⟩⟩, ⟨.polynomial 1, [97, 95, 28], ⟨48, true, (49107/100000)⟩⟩, ⟨.polynomial 108, [57, 97, 36], ⟨57, true, (507117/1000000)⟩⟩, ⟨.polynomial 109, [31, 98, 7], ⟨17, true, (186489/500000)⟩⟩, ⟨.polynomial 90, [99, 37, 52], ⟨79, true, (453077/1000000)⟩⟩, ⟨.polynomial 110, [14, 95, 31], ⟨234, true, (30973/100000)⟩⟩]
def state41 : List Endpoint := [⟨234, true, (30973/100000)⟩, ⟨79, true, (453077/1000000)⟩, ⟨17, true, (186489/500000)⟩, ⟨57, true, (507117/1000000)⟩, ⟨48, true, (49107/100000)⟩, ⟨29, true, (98239/250000)⟩, ⟨24, true, (7353/15625)⟩, ⟨579, true, (60411/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 74, [15, 56, 90], ⟨235, true, (90389/250000)⟩⟩, ⟨.polynomial 50, [43, 96, 90], ⟨123, true, (82457/250000)⟩⟩, ⟨.polynomial 91, [70, 97, 38], ⟨125, true, (635449/1000000)⟩⟩, ⟨.polynomial 76, [35, 91, 61], ⟨346, true, (225639/500000)⟩⟩, ⟨.polynomial 77, [94, 92, 44], ⟨356, true, (447419/1000000)⟩⟩, ⟨.polynomial 52, [11, 106, 24, 107, 22], ⟨26, true, (132923/1000000)⟩⟩, ⟨.polynomial 92, [108, 7, 61, 107, 23], ⟨69, true, (42917/250000)⟩⟩, ⟨.polynomial 111, [7, 67, 5, 99, 48], ⟨239, true, (315733/1000000)⟩⟩]
def state42 : List Endpoint := [⟨239, true, (315733/1000000)⟩, ⟨69, true, (42917/250000)⟩, ⟨26, true, (132923/1000000)⟩, ⟨356, true, (447419/1000000)⟩, ⟨346, true, (225639/500000)⟩, ⟨125, true, (635449/1000000)⟩, ⟨123, true, (82457/250000)⟩, ⟨235, true, (90389/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨239, true, (315733/1000000)⟩, ⟨69, true, (42917/250000)⟩, ⟨26, true, (132923/1000000)⟩, ⟨356, true, (447419/1000000)⟩, ⟨346, true, (225639/500000)⟩, ⟨125, true, (635449/1000000)⟩, ⟨235, true, (90389/250000)⟩, ⟨234, true, (30973/100000)⟩, ⟨79, true, (453077/1000000)⟩, ⟨17, true, (186489/500000)⟩, ⟨57, true, (507117/1000000)⟩, ⟨48, true, (49107/100000)⟩, ⟨29, true, (98239/250000)⟩, ⟨24, true, (7353/15625)⟩, ⟨579, true, (60411/250000)⟩, ⟨478, false, (89213/500000)⟩, ⟨457, true, (142909/1000000)⟩, ⟨167, true, (14619/125000)⟩, ⟨567, false, (296097/1000000)⟩, ⟨157, false, (298377/500000)⟩, ⟨467, false, (262901/1000000)⟩, ⟨147, false, (285749/500000)⟩, ⟨57, false, (109731/200000)⟩, ⟨37, true, (188419/1000000)⟩, ⟨27, true, (87389/500000)⟩, ⟨578, false, (254697/1000000)⟩, ⟨457, false, (103359/500000)⟩, ⟨127, true, (333669/1000000)⟩, ⟨456, true, (89999/500000)⟩, ⟨256, false, (67857/250000)⟩, ⟨478, true, (140863/1000000)⟩, ⟨156, true, (172423/500000)⟩, ⟨368, false, (12121/40000)⟩, ⟨356, false, (482097/1000000)⟩, ⟨134, false, (83143/100000)⟩, ⟨236, true, (35957/250000)⟩, ⟨158, false, (154279/250000)⟩, ⟨468, false, (174233/500000)⟩, ⟨348, true, (98679/1000000)⟩, ⟨58, true, (78919/125000)⟩, ⟨47, true, (212361/500000)⟩, ⟨45, false, (13599/40000)⟩, ⟨35, true, (785533/1000000)⟩, ⟨15, true, (351917/1000000)⟩, ⟨346, false, (242291/500000)⟩, ⟨249, false, (152733/250000)⟩, ⟨149, true, (171857/1000000)⟩, ⟨36, true, (191203/1000000)⟩, ⟨59, true, (5513/25000)⟩, ⟨256, true, (197603/1000000)⟩, ⟨145, false, (260861/1000000)⟩, ⟨135, false, (51961/62500)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨129, false, (116327648863/250000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨29, false, (43574892547/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨345, true, (10539/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 32, 37, 39, 44, 45, 46, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 65, 67, 72, 74, 76, 80, 82, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 80, [6, 63, 35, 65, 33], ⟨237, true, (24373/250000)⟩⟩, ⟨.polynomial 54, [68, 63, 39, 4, 45], ⟨358, true, (188197/1000000)⟩⟩, ⟨.polynomial 9, [68, 64, 0, 66, 35], ⟨138, true, (23203/50000)⟩⟩, ⟨.polynomial 93, [75, 49, 74, 62, 48], ⟨145, true, (180299/1000000)⟩⟩, ⟨.polynomial 112, [8, 64, 42, 32, 41], ⟨345, true, (17141/100000)⟩⟩, ⟨.polynomial 113, [47, 1, 48, 0, 56], ⟨45, true, (121457/500000)⟩⟩, ⟨.polynomial 114, [48, 65, 54, 1, 47], ⟨359, true, (20379/62500)⟩⟩, ⟨.polynomial 55, [49, 65, 50, 0, 58], ⟨59, true, (225893/1000000)⟩⟩]
def state43 : List Endpoint := [⟨59, true, (225893/1000000)⟩, ⟨359, true, (20379/62500)⟩, ⟨45, true, (121457/500000)⟩, ⟨345, true, (17141/100000)⟩, ⟨145, true, (180299/1000000)⟩, ⟨138, true, (23203/50000)⟩, ⟨358, true, (188197/1000000)⟩, ⟨237, true, (24373/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 94, [47, 67, 0, 68, 49], ⟨589, true, (117249/500000)⟩⟩, ⟨.polynomial 115, [52, 0, 48, 67, 45], ⟨59, true, (22887/100000)⟩⟩, ⟨.polynomial 12, [82, 68, 15, 69, 60], ⟨259, true, (312449/1000000)⟩⟩, ⟨.polynomial 82, [58, 39, 87, 14, 55], ⟨56, true, (15689/100000)⟩⟩, ⟨.polynomial 19, [88, 74, 86, 16, 49], ⟨36, true, (194899/1000000)⟩⟩, ⟨.polynomial 116, [1, 30, 88, 44, 31], ⟨16, true, (170279/1000000)⟩⟩, ⟨.polynomial 117, [37, 30, 54, 79, 36], ⟨347, true, (12107/100000)⟩⟩, ⟨.polynomial 59, [55, 78, 90, 0, 35], ⟨37, true, (193071/1000000)⟩⟩]
def state44 : List Endpoint := [⟨37, true, (193071/1000000)⟩, ⟨347, true, (12107/100000)⟩, ⟨16, true, (170279/1000000)⟩, ⟨36, true, (194899/1000000)⟩, ⟨56, true, (15689/100000)⟩, ⟨259, true, (312449/1000000)⟩, ⟨59, true, (22887/100000)⟩, ⟨589, true, (117249/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 84, [19, 27, 78, 10, 14, 92, 71], ⟨568, true, (99179/250000)⟩⟩, ⟨.polynomial 22, [12, 3, 13, 4, 83, 93, 51], ⟨56, true, (80023/500000)⟩⟩, ⟨.polynomial 118, [90, 93, 46, 42, 67, 58, 40], ⟨246, true, (5023/20000)⟩⟩, ⟨.polynomial 119, [91, 27, 78, 43, 8, 59, 41], ⟨249, true, (5881/12500)⟩⟩, ⟨.polynomial 120, [15, 29, 16, 4, 86, 60, 42], ⟨134, true, (15043/20000)⟩⟩, ⟨.polynomial 121, [16, 29, 80, 5, 14, 61, 43], ⟨349, true, (426687/1000000)⟩⟩, ⟨.polynomial 122, [26, 95, 85, 33, 7, 96, 42], ⟨38, true, (376179/1000000)⟩⟩, ⟨.polynomial 24, [89, 91, 81, 58, 16, 92, 52], ⟨139, true, (414253/1000000)⟩⟩]
def state45 : List Endpoint := [⟨139, true, (414253/1000000)⟩, ⟨38, true, (376179/1000000)⟩, ⟨349, true, (426687/1000000)⟩, ⟨134, true, (15043/20000)⟩, ⟨249, true, (5881/12500)⟩, ⟨246, true, (5023/20000)⟩, ⟨56, true, (80023/500000)⟩, ⟨568, true, (99179/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 60, [20, 92, 82, 5, 83, 93, 53], ⟨149, true, (179693/1000000)⟩⟩, ⟨.polynomial 61, [0, 24, 1, 95, 3, 52, 59], ⟨279, true, (59661/250000)⟩⟩, ⟨.polynomial 123, [64, 38, 37, 26, 3, 6, 81], ⟨289, true, (48233/100000)⟩⟩, ⟨.polynomial 96, [60, 83, 69, 95, 14, 16, 9], ⟨239, false, (475631/1000000)⟩⟩, ⟨.polynomial 62, [104, 2, 103, 8, 68, 96, 84], ⟨467, true, (241991/1000000)⟩⟩, ⟨.polynomial 62, [49, 85, 105, 3, 69, 97, 104], ⟨249, false, (11369/20000)⟩⟩, ⟨.polynomial 26, [106, 3, 104, 10, 41, 98, 86], ⟨468, true, (308161/1000000)⟩⟩, ⟨.polynomial 124, [13, 5, 106, 20, 41, 99, 87], ⟨567, true, (262567/1000000)⟩⟩]
def state46 : List Endpoint := [⟨567, true, (262567/1000000)⟩, ⟨468, true, (308161/1000000)⟩, ⟨249, false, (11369/20000)⟩, ⟨467, true, (241991/1000000)⟩, ⟨239, false, (475631/1000000)⟩, ⟨289, true, (48233/100000)⟩, ⟨279, true, (59661/250000)⟩, ⟨149, true, (179693/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨567, true, (262567/1000000)⟩, ⟨468, true, (308161/1000000)⟩, ⟨249, false, (11369/20000)⟩, ⟨467, true, (241991/1000000)⟩, ⟨239, false, (475631/1000000)⟩, ⟨149, true, (179693/1000000)⟩, ⟨139, true, (414253/1000000)⟩, ⟨38, true, (376179/1000000)⟩, ⟨349, true, (426687/1000000)⟩, ⟨134, true, (15043/20000)⟩, ⟨246, true, (5023/20000)⟩, ⟨56, true, (80023/500000)⟩, ⟨568, true, (99179/250000)⟩, ⟨37, true, (193071/1000000)⟩, ⟨347, true, (12107/100000)⟩, ⟨16, true, (170279/1000000)⟩, ⟨36, true, (194899/1000000)⟩, ⟨59, true, (22887/100000)⟩, ⟨45, true, (121457/500000)⟩, ⟨345, true, (17141/100000)⟩, ⟨145, true, (180299/1000000)⟩, ⟨138, true, (23203/50000)⟩, ⟨69, true, (42917/250000)⟩, ⟨26, true, (132923/1000000)⟩, ⟨356, true, (447419/1000000)⟩, ⟨346, true, (225639/500000)⟩, ⟨234, true, (30973/100000)⟩, ⟨48, true, (49107/100000)⟩, ⟨24, true, (7353/15625)⟩, ⟨579, true, (60411/250000)⟩, ⟨478, false, (89213/500000)⟩, ⟨457, true, (142909/1000000)⟩, ⟨167, true, (14619/125000)⟩, ⟨157, false, (298377/500000)⟩, ⟨147, false, (285749/500000)⟩, ⟨27, true, (87389/500000)⟩, ⟨578, false, (254697/1000000)⟩, ⟨457, false, (103359/500000)⟩, ⟨456, true, (89999/500000)⟩, ⟨478, true, (140863/1000000)⟩, ⟨156, true, (172423/500000)⟩, ⟨368, false, (12121/40000)⟩, ⟨356, false, (482097/1000000)⟩, ⟨134, false, (83143/100000)⟩, ⟨236, true, (35957/250000)⟩, ⟨468, false, (174233/500000)⟩, ⟨47, true, (212361/500000)⟩, ⟨35, true, (785533/1000000)⟩, ⟨15, true, (351917/1000000)⟩, ⟨346, false, (242291/500000)⟩, ⟨135, false, (51961/62500)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨129, false, (116327648863/250000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨29, false, (43574892547/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 26, 27, 28, 29, 33, 34, 35, 36, 39, 43, 45, 46, 47, 48, 49, 51, 53, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 69, 72, 74, 75, 76, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 27, [74, 21, 72, 9, 27, 63, 45], ⟨13, true, (91129/200000)⟩⟩, ⟨.polynomial 64, [71, 63, 32, 45, 69, 25, 50], ⟨257, true, (2727/15625)⟩⟩, ⟨.polynomial 125, [67, 76, 50, 27, 1, 40, 55], ⟨146, true, (74471/200000)⟩⟩, ⟨.polynomial 126, [68, 49, 51, 17, 2, 34, 56], ⟨147, true, (126793/250000)⟩⟩, ⟨.polynomial 85, [51, 9, 52, 12, 3, 62, 54], ⟨49, true, (50171/125000)⟩⟩, ⟨.polynomial 65, [80, 8, 31, 78, 33, 67, 59], ⟨267, true, (123669/1000000)⟩⟩, ⟨.polynomial 86, [11, 68, 12, 9, 14, 38, 49], ⟨679, true, (12543/62500)⟩⟩, ⟨.polynomial 98, [26, 63, 45, 67, 31, 46, 56], ⟨578, true, (197501/1000000)⟩⟩]
def state47 : List Endpoint := [⟨578, true, (197501/1000000)⟩, ⟨679, true, (12543/62500)⟩, ⟨267, true, (123669/1000000)⟩, ⟨49, true, (50171/125000)⟩, ⟨147, true, (126793/250000)⟩, ⟨146, true, (74471/200000)⟩, ⟨257, true, (2727/15625)⟩, ⟨13, true, (91129/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 99, [73, 64, 48, 68, 71, 0, 50], ⟨178, true, (247207/1000000)⟩⟩, ⟨.polynomial 31, [32, 83, 19], ⟨24, true, (477073/1000000)⟩⟩, ⟨.polynomial 33, [64, 26, 84], ⟨346, false, (240443/500000)⟩⟩, ⟨.polynomial 100, [65, 18, 62], ⟨48, false, (535489/1000000)⟩⟩, ⟨.polynomial 34, [65, 11, 77], ⟨15, true, (22713/62500)⟩⟩, ⟨.polynomial 35, [29, 24, 37], ⟨35, true, (200591/250000)⟩⟩, ⟨.polynomial 35, [67, 30, 25], ⟨356, false, (476431/1000000)⟩⟩, ⟨.polynomial 36, [68, 28, 79], ⟨57, false, (109061/200000)⟩⟩]
def state48 : List Endpoint := [⟨57, false, (109061/200000)⟩, ⟨356, false, (476431/1000000)⟩, ⟨35, true, (200591/250000)⟩, ⟨15, true, (22713/62500)⟩, ⟨48, false, (535489/1000000)⟩, ⟨346, false, (240443/500000)⟩, ⟨24, true, (477073/1000000)⟩, ⟨178, true, (247207/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 69, [62, 0, 53], ⟨45, false, (327301/1000000)⟩⟩, ⟨.polynomial 70, [91, 90, 20], ⟨47, true, (427991/1000000)⟩⟩, ⟨.polynomial 37, [92, 90, 19], ⟨48, true, (494161/1000000)⟩⟩, ⟨.polynomial 38, [30, 92, 19], ⟨57, true, (515613/1000000)⟩⟩, ⟨.polynomial 103, [31, 92, 32], ⟨58, true, (324881/500000)⟩⟩, ⟨.polynomial 87, [5, 92, 57], ⟨58, false, (353501/500000)⟩⟩, ⟨.polynomial 127, [37, 95, 54], ⟨17, true, (380231/1000000)⟩⟩, ⟨.polynomial 88, [96, 45, 16], ⟨79, true, (116339/250000)⟩⟩]
def state49 : List Endpoint := [⟨79, true, (116339/250000)⟩, ⟨17, true, (380231/1000000)⟩, ⟨58, false, (353501/500000)⟩, ⟨58, true, (324881/500000)⟩, ⟨57, true, (515613/1000000)⟩, ⟨48, true, (494161/1000000)⟩, ⟨47, true, (427991/1000000)⟩, ⟨45, false, (327301/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨79, true, (116339/250000)⟩, ⟨17, true, (380231/1000000)⟩, ⟨58, false, (353501/500000)⟩, ⟨58, true, (324881/500000)⟩, ⟨57, true, (515613/1000000)⟩, ⟨48, true, (494161/1000000)⟩, ⟨47, true, (427991/1000000)⟩, ⟨45, false, (327301/1000000)⟩, ⟨57, false, (109061/200000)⟩, ⟨356, false, (476431/1000000)⟩, ⟨35, true, (200591/250000)⟩, ⟨15, true, (22713/62500)⟩, ⟨48, false, (535489/1000000)⟩, ⟨346, false, (240443/500000)⟩, ⟨24, true, (477073/1000000)⟩, ⟨178, true, (247207/1000000)⟩, ⟨679, true, (12543/62500)⟩, ⟨267, true, (123669/1000000)⟩, ⟨49, true, (50171/125000)⟩, ⟨147, true, (126793/250000)⟩, ⟨146, true, (74471/200000)⟩, ⟨257, true, (2727/15625)⟩, ⟨468, true, (308161/1000000)⟩, ⟨249, false, (11369/20000)⟩, ⟨467, true, (241991/1000000)⟩, ⟨239, false, (475631/1000000)⟩, ⟨149, true, (179693/1000000)⟩, ⟨139, true, (414253/1000000)⟩, ⟨349, true, (426687/1000000)⟩, ⟨56, true, (80023/500000)⟩, ⟨568, true, (99179/250000)⟩, ⟨37, true, (193071/1000000)⟩, ⟨347, true, (12107/100000)⟩, ⟨36, true, (194899/1000000)⟩, ⟨59, true, (22887/100000)⟩, ⟨45, true, (121457/500000)⟩, ⟨345, true, (17141/100000)⟩, ⟨145, true, (180299/1000000)⟩, ⟨69, true, (42917/250000)⟩, ⟨26, true, (132923/1000000)⟩, ⟨579, true, (60411/250000)⟩, ⟨478, false, (89213/500000)⟩, ⟨157, false, (298377/500000)⟩, ⟨147, false, (285749/500000)⟩, ⟨27, true, (87389/500000)⟩, ⟨578, false, (254697/1000000)⟩, ⟨368, false, (12121/40000)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨129, false, (116327648863/250000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨29, false, (43574892547/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 32, 35, 36, 37, 38, 40, 41, 42, 43, 44, 46, 47, 53, 54, 57, 58, 59, 60, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 97, 98] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 104, [25, 48, 27], ⟨123, false, (526689/1000000)⟩⟩, ⟨.polynomial 71, [33, 58, 25], ⟨346, true, (456061/1000000)⟩⟩, ⟨.polynomial 71, [15, 59, 26], ⟨347, false, (29179/200000)⟩⟩, ⟨.polynomial 72, [16, 59, 25], ⟨348, true, (4251/40000)⟩⟩, ⟨.polynomial 72, [17, 51, 60], ⟨468, false, (34477/100000)⟩⟩, ⟨.polynomial 128, [14, 61, 35], ⟨358, true, (39857/200000)⟩⟩, ⟨.polynomial 129, [49, 47, 21], ⟨148, false, (502717/1000000)⟩⟩, ⟨.polynomial 105, [49, 52, 22], ⟨158, false, (151061/250000)⟩⟩]
def state50 : List Endpoint := [⟨158, false, (151061/250000)⟩, ⟨148, false, (502717/1000000)⟩, ⟨358, true, (39857/200000)⟩, ⟨468, false, (34477/100000)⟩, ⟨348, true, (4251/40000)⟩, ⟨347, false, (29179/200000)⟩, ⟨346, true, (456061/1000000)⟩, ⟨123, false, (526689/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 73, [54], ⟨236, true, (5839/40000)⟩⟩, ⟨.polynomial 106, [46], ⟨134, false, (819701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [61, 71, 48, 49, 14, 31, 50], ⟨567, true, (267797/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [61, 9, 77, 44, 22, 71, 48], ⟨156, true, (178263/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [62, 44, 18, 43, 61, 48], ⟨357, false, (58351/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [63, 45, 19, 44, 24, 73, 50], ⟨157, true, (65031/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,4, false⟩, [63, 73, 18, 45, 64, 49], ⟨47, false, (447839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [64, 74, 19, 46, 20, 11, 70], ⟨478, true, (36527/250000)⟩⟩]
def state51 : List Endpoint := [⟨478, true, (36527/250000)⟩, ⟨47, false, (447839/1000000)⟩, ⟨157, true, (65031/125000)⟩, ⟨357, false, (58351/500000)⟩, ⟨156, true, (178263/500000)⟩, ⟨567, true, (267797/1000000)⟩, ⟨134, false, (819701/1000000)⟩, ⟨236, true, (5839/40000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,7,4), 6, 0,2, false⟩, [1, 40, 81, 82, 30, 60], ⟨26, true, (27073/200000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,9, true⟩, [2, 41, 82, 83, 35, 17], ⟨69, true, (179987/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 3,4, true⟩, [3, 42, 83, 84, 68, 15], ⟨346, false, (59973/125000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 3,5, true⟩, [4, 43, 84, 85, 68, 55, 6], ⟨356, false, (237361/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,4, false⟩, [28, 9, 85, 49, 55, 5], ⟨46, false, (55051/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,5, false⟩, [29, 10, 86, 50, 29], ⟨56, false, (46127/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,1, true⟩, [30, 11, 87, 51, 33, 23], ⟨16, true, (6943/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [22, 81, 85, 14, 87, 59, 60], ⟨456, true, (93077/500000)⟩⟩]
def state52 : List Endpoint := [⟨456, true, (93077/500000)⟩, ⟨16, true, (6943/40000)⟩, ⟨56, false, (46127/250000)⟩, ⟨46, false, (55051/500000)⟩, ⟨356, false, (237361/500000)⟩, ⟨346, false, (59973/125000)⟩, ⟨69, true, (179987/1000000)⟩, ⟨26, true, (27073/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,3, false⟩, [4, 13, 81, 83, 34, 57], ⟨37, true, (195367/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, false⟩, [5, 14, 82, 84, 75, 60, 4], ⟨47, false, (8831/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, false⟩, [6, 15, 83, 85, 75, 4], ⟨57, false, (270891/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,4, false⟩, [7, 16, 84, 86, 63, 25], ⟨347, true, (30731/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,8, false⟩, [8, 17, 85, 87, 22, 84], ⟨378, true, (46849/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,6, true⟩, [9, 18, 86, 88, 10, 5], ⟨467, false, (255333/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,6, true⟩, [10, 19, 87, 89, 10], ⟨567, false, (144361/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,6, false⟩, [11, 20, 88, 90, 89, 19], ⟨167, true, (122307/1000000)⟩⟩]
def state53 : List Endpoint := [⟨167, true, (122307/1000000)⟩, ⟨567, false, (144361/500000)⟩, ⟨467, false, (255333/1000000)⟩, ⟨378, true, (46849/500000)⟩, ⟨347, true, (30731/250000)⟩, ⟨57, false, (270891/500000)⟩, ⟨47, false, (8831/20000)⟩, ⟨37, true, (195367/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨167, true, (122307/1000000)⟩, ⟨567, false, (144361/500000)⟩, ⟨467, false, (255333/1000000)⟩, ⟨378, true, (46849/500000)⟩, ⟨347, true, (30731/250000)⟩, ⟨57, false, (270891/500000)⟩, ⟨47, false, (8831/20000)⟩, ⟨37, true, (195367/1000000)⟩, ⟨16, true, (6943/40000)⟩, ⟨356, false, (237361/500000)⟩, ⟨346, false, (59973/125000)⟩, ⟨69, true, (179987/1000000)⟩, ⟨26, true, (27073/200000)⟩, ⟨478, true, (36527/250000)⟩, ⟨157, true, (65031/125000)⟩, ⟨156, true, (178263/500000)⟩, ⟨567, true, (267797/1000000)⟩, ⟨134, false, (819701/1000000)⟩, ⟨236, true, (5839/40000)⟩, ⟨158, false, (151061/250000)⟩, ⟨148, false, (502717/1000000)⟩, ⟨468, false, (34477/100000)⟩, ⟨348, true, (4251/40000)⟩, ⟨58, false, (353501/500000)⟩, ⟨58, true, (324881/500000)⟩, ⟨57, true, (515613/1000000)⟩, ⟨47, true, (427991/1000000)⟩, ⟨45, false, (327301/1000000)⟩, ⟨15, true, (22713/62500)⟩, ⟨48, false, (535489/1000000)⟩, ⟨679, true, (12543/62500)⟩, ⟨267, true, (123669/1000000)⟩, ⟨49, true, (50171/125000)⟩, ⟨147, true, (126793/250000)⟩, ⟨146, true, (74471/200000)⟩, ⟨249, false, (11369/20000)⟩, ⟨467, true, (241991/1000000)⟩, ⟨149, true, (179693/1000000)⟩, ⟨139, true, (414253/1000000)⟩, ⟨349, true, (426687/1000000)⟩, ⟨568, true, (99179/250000)⟩, ⟨36, true, (194899/1000000)⟩, ⟨59, true, (22887/100000)⟩, ⟨45, true, (121457/500000)⟩, ⟨345, true, (17141/100000)⟩, ⟨145, true, (180299/1000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨29, false, (43574892547/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 27, 28, 34, 35, 36, 38, 39, 43, 44, 48, 49, 50, 51, 52, 55, 56, 58, 59, 60, 62, 65, 66, 67, 68, 69, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 107, [47, 11, 56], ⟨26, false, (81381/500000)⟩⟩, ⟨.polynomial 107, [48, 13, 57], ⟨69, false, (25923/125000)⟩⟩, ⟨.polynomial 130, [9, 28, 6], ⟨34, true, (373141/500000)⟩⟩, ⟨.polynomial 131, [10, 28, 57], ⟨35, true, (40199/50000)⟩⟩, ⟨.polynomial 132, [45, 12, 57], ⟨13, true, (230737/500000)⟩⟩, ⟨.polynomial 108, [10, 65, 21], ⟨56, false, (36197/200000)⟩⟩, ⟨.polynomial 109, [14, 66, 6], ⟨17, true, (194441/500000)⟩⟩, ⟨.polynomial 90, [67, 18, 37], ⟨79, true, (18947/40000)⟩⟩]
def state54 : List Endpoint := [⟨79, true, (18947/40000)⟩, ⟨17, true, (194441/500000)⟩, ⟨56, false, (36197/200000)⟩, ⟨13, true, (230737/500000)⟩, ⟨35, true, (40199/50000)⟩, ⟨34, true, (373141/500000)⟩, ⟨69, false, (25923/125000)⟩, ⟨26, false, (81381/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 76, [12, 60, 44], ⟨346, true, (91583/200000)⟩⟩, ⟨.polynomial 77, [63, 61, 25], ⟨356, true, (453797/1000000)⟩⟩, ⟨.polynomial 133, [62, 13, 58], ⟨368, true, (139849/500000)⟩⟩, ⟨.polynomial 134, [8, 71, 18, 72, 17], ⟨36, true, (198331/1000000)⟩⟩, ⟨.polynomial 135, [55, 5, 38, 40, 17], ⟨14, true, (1442/3125)⟩⟩, ⟨.polynomial 136, [0, 73, 74, 6, 19], ⟨16, true, (22387/125000)⟩⟩, ⟨.polynomial 92, [75, 6, 46, 74, 20], ⟨69, true, (184303/1000000)⟩⟩, ⟨.polynomial 137, [61, 32, 10, 59, 12], ⟨135, false, (807173/1000000)⟩⟩]
def state55 : List Endpoint := [⟨135, false, (807173/1000000)⟩, ⟨69, true, (184303/1000000)⟩, ⟨16, true, (22387/125000)⟩, ⟨14, true, (1442/3125)⟩, ⟨36, true, (198331/1000000)⟩, ⟨368, true, (139849/500000)⟩, ⟨356, true, (453797/1000000)⟩, ⟨346, true, (91583/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 138, [12, 68, 4, 70, 25], ⟨37, true, (49089/250000)⟩⟩, ⟨.polynomial 54, [61, 6, 39, 7, 27], ⟨358, true, (40089/200000)⟩⟩, ⟨.polynomial 139, [9, 56, 57, 71, 35], ⟨369, true, (279827/1000000)⟩⟩, ⟨.polynomial 140, [16, 64, 6, 63, 36], ⟨45, true, (260643/1000000)⟩⟩, ⟨.polynomial 141, [17, 71, 0, 42, 49], ⟨345, true, (181337/1000000)⟩⟩, ⟨.polynomial 93, [80, 58, 79, 71, 56], ⟨145, true, (98547/500000)⟩⟩, ⟨.polynomial 142, [1, 56, 13, 0, 39], ⟨456, true, (192477/1000000)⟩⟩, ⟨.polynomial 112, [14, 74, 45, 0, 44], ⟨345, true, (182851/1000000)⟩⟩]
def state56 : List Endpoint := [⟨345, true, (182851/1000000)⟩, ⟨456, true, (192477/1000000)⟩, ⟨145, true, (98547/500000)⟩, ⟨345, true, (181337/1000000)⟩, ⟨45, true, (260643/1000000)⟩, ⟨369, true, (279827/1000000)⟩, ⟨358, true, (40089/200000)⟩, ⟨37, true, (49089/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨345, true, (182851/1000000)⟩, ⟨456, true, (192477/1000000)⟩, ⟨145, true, (98547/500000)⟩, ⟨369, true, (279827/1000000)⟩, ⟨358, true, (40089/200000)⟩, ⟨37, true, (49089/250000)⟩, ⟨135, false, (807173/1000000)⟩, ⟨69, true, (184303/1000000)⟩, ⟨16, true, (22387/125000)⟩, ⟨36, true, (198331/1000000)⟩, ⟨356, true, (453797/1000000)⟩, ⟨346, true, (91583/200000)⟩, ⟨17, true, (194441/500000)⟩, ⟨56, false, (36197/200000)⟩, ⟨35, true, (40199/50000)⟩, ⟨69, false, (25923/125000)⟩, ⟨26, false, (81381/500000)⟩, ⟨167, true, (122307/1000000)⟩, ⟨567, false, (144361/500000)⟩, ⟨467, false, (255333/1000000)⟩, ⟨57, false, (270891/500000)⟩, ⟨356, false, (237361/500000)⟩, ⟨346, false, (59973/125000)⟩, ⟨478, true, (36527/250000)⟩, ⟨157, true, (65031/125000)⟩, ⟨156, true, (178263/500000)⟩, ⟨567, true, (267797/1000000)⟩, ⟨134, false, (819701/1000000)⟩, ⟨236, true, (5839/40000)⟩, ⟨158, false, (151061/250000)⟩, ⟨148, false, (502717/1000000)⟩, ⟨58, false, (353501/500000)⟩, ⟨58, true, (324881/500000)⟩, ⟨47, true, (427991/1000000)⟩, ⟨45, false, (327301/1000000)⟩, ⟨15, true, (22713/62500)⟩, ⟨267, true, (123669/1000000)⟩, ⟨147, true, (126793/250000)⟩, ⟨139, true, (414253/1000000)⟩, ⟨568, true, (99179/250000)⟩, ⟨59, true, (22887/100000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 20, 22, 23, 24, 25, 26, 29, 33, 34, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 50, 51, 52, 55, 57, 62, 64, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 143, [2, 23, 43, 37, 30], ⟨457, true, (75553/500000)⟩⟩, ⟨.polynomial 113, [15, 3, 36, 1, 7], ⟨45, true, (139319/500000)⟩⟩, ⟨.polynomial 144, [16, 45, 0, 6, 33], ⟨345, true, (92377/500000)⟩⟩, ⟨.polynomial 114, [17, 45, 43, 0, 37], ⟨359, true, (89409/250000)⟩⟩, ⟨.polynomial 55, [18, 45, 39, 0, 10], ⟨59, true, (15853/62500)⟩⟩, ⟨.polynomial 94, [37, 47, 0, 48, 39], ⟨589, true, (32087/125000)⟩⟩, ⟨.polynomial 145, [31, 0, 47, 45, 35], ⟨569, true, (212519/1000000)⟩⟩, ⟨.polynomial 146, [23, 26, 58, 43, 57], ⟨246, false, (323197/1000000)⟩⟩]
def state57 : List Endpoint := [⟨246, false, (323197/1000000)⟩, ⟨569, true, (212519/1000000)⟩, ⟨589, true, (32087/125000)⟩, ⟨59, true, (15853/62500)⟩, ⟨359, true, (89409/250000)⟩, ⟨345, true, (92377/500000)⟩, ⟨45, true, (139319/500000)⟩, ⟨457, true, (75553/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 147, [16, 56, 15, 57, 24], ⟨169, true, (207641/1000000)⟩⟩, ⟨.polynomial 82, [18, 10, 60, 19, 31], ⟨56, true, (20941/125000)⟩⟩, ⟨.polynomial 148, [61, 54, 60, 21, 29], ⟨36, true, (200659/1000000)⟩⟩, ⟨.polynomial 149, [0, 4, 1, 14, 32], ⟨69, true, (188579/1000000)⟩⟩, ⟨.polynomial 149, [27, 33, 2, 15, 1], ⟨569, false, (16063/62500)⟩⟩, ⟨.polynomial 150, [64, 39, 63, 14, 32], ⟨56, true, (33529/200000)⟩⟩, ⟨.polynomial 116, [0, 31, 64, 39, 32], ⟨16, true, (185857/1000000)⟩⟩, ⟨.polynomial 151, [1, 6, 0, 8, 30], ⟨156, true, (358311/1000000)⟩⟩]
def state58 : List Endpoint := [⟨156, true, (358311/1000000)⟩, ⟨16, true, (185857/1000000)⟩, ⟨56, true, (33529/200000)⟩, ⟨569, false, (16063/62500)⟩, ⟨69, true, (188579/1000000)⟩, ⟨36, true, (200659/1000000)⟩, ⟨56, true, (20941/125000)⟩, ⟨169, true, (207641/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 152, [27, 9, 19, 17, 37], ⟨469, true, (318451/1000000)⟩⟩, ⟨.polynomial 153, [62, 43, 61, 1, 38], ⟨167, true, (122657/1000000)⟩⟩, ⟨.polynomial 117, [23, 17, 51, 64, 38], ⟨347, true, (128231/1000000)⟩⟩, ⟨.polynomial 59, [52, 63, 69, 0, 38], ⟨37, true, (6331/31250)⟩⟩, ⟨.polynomial 154, [53, 44, 32, 19, 40], ⟨147, true, (519441/1000000)⟩⟩, ⟨.polynomial 155, [54, 3, 71, 0, 40], ⟨17, true, (197397/500000)⟩⟩, ⟨.polynomial 156, [64, 13, 5, 63, 9], ⟨149, true, (190369/1000000)⟩⟩, ⟨.polynomial 22, [20, 8, 25, 12, 70, 74, 50], ⟨56, true, (86999/500000)⟩⟩]
def state59 : List Endpoint := [⟨56, true, (86999/500000)⟩, ⟨149, true, (190369/1000000)⟩, ⟨17, true, (197397/500000)⟩, ⟨147, true, (519441/1000000)⟩, ⟨37, true, (6331/31250)⟩, ⟨347, true, (128231/1000000)⟩, ⟨167, true, (122657/1000000)⟩, ⟨469, true, (318451/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨56, true, (86999/500000)⟩, ⟨149, true, (190369/1000000)⟩, ⟨17, true, (197397/500000)⟩, ⟨37, true, (6331/31250)⟩, ⟨16, true, (185857/1000000)⟩, ⟨69, true, (188579/1000000)⟩, ⟨36, true, (200659/1000000)⟩, ⟨246, false, (323197/1000000)⟩, ⟨359, true, (89409/250000)⟩, ⟨345, true, (92377/500000)⟩, ⟨145, true, (98547/500000)⟩, ⟨56, false, (36197/200000)⟩, ⟨69, false, (25923/125000)⟩, ⟨57, false, (270891/500000)⟩, ⟨134, false, (819701/1000000)⟩, ⟨236, true, (5839/40000)⟩, ⟨47, true, (427991/1000000)⟩, ⟨139, true, (414253/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 4, 9, 12, 13, 16, 20, 21, 26, 37, 39, 44, 51, 52, 57, 62, 65, 66, 72, 73, 75] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 157, [9, 5, 19, 6, 8, 22, 11], ⟨349, true, (119847/250000)⟩⟩, ⟨.polynomial 23, [15, 13, 2, 7, 0, 5, 23], ⟨139, false, (459097/1000000)⟩⟩, ⟨.polynomial 158, [20, 8, 19, 2, 10, 6, 14], ⟨135, true, (37903/50000)⟩⟩, ⟨.polynomial 120, [17, 16, 12, 5, 13, 6, 19], ⟨135, false, (386959/500000)⟩⟩, ⟨.polynomial 120, [13, 6, 14, 7, 1, 20, 17], ⟨134, true, (807173/1000000)⟩⟩, ⟨.polynomial 159, [1, 12, 14, 26, 15, 20, 0], ⟨256, false, (252951/1000000)⟩⟩, ⟨.polynomial 24, [4, 0, 24, 21, 14, 27, 26], ⟨135, false, (745089/1000000)⟩⟩]
def state60 : List Endpoint := [⟨135, false, (745089/1000000)⟩, ⟨256, false, (252951/1000000)⟩, ⟨134, true, (807173/1000000)⟩, ⟨135, false, (386959/500000)⟩, ⟨135, true, (37903/50000)⟩, ⟨139, false, (459097/1000000)⟩, ⟨349, true, (119847/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEP hBFP hBPS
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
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
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  exact false_of_endpoints (index := areaIndex (3,5,1))
    (l := 4) (u := 0) (low := (37903/50000)) (high := (745089/1000000))
    hstate60 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsRmmppp.bounds_hold p hc  hAFP hAEP hAQR hBEP hBFP
  exact Stage0.excluded p hc hbox hAFP hAEP hAQR hBEP hBFP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmmpppm
