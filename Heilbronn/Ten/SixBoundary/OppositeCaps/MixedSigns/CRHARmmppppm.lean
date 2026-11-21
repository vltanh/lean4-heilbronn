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

/-! The scalar contradiction of the HA/CR route Rmmppppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmmppppm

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

def facts : List SFact := [Bracket.fact (2,4,7) false, Bracket.fact (0,8,6) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,7,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (2,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (2,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) false hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨138, false, (26589670333/50000000000)⟩, ⟨358, false, (260861/1000000)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨134, false, (84096785897/100000000000)⟩, ⟨289, false, (218423/250000)⟩, ⟨258, false, (699869227991/1000000000000)⟩, ⟨248, false, (119638358751/250000000000)⟩, ⟨123, false, (76512745491/125000000000)⟩, ⟨58, false, (151191157377/200000000000)⟩, ⟨48, false, (547737/1000000)⟩, ⟨38, false, (425372292239/1000000000000)⟩, ⟨13, false, (9564617153/15625000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨28, false, (113559004877/250000000000)⟩, ⟨24, false, (609553371973/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (45985034609/100000000000)⟩, ⟨468, true, (41410879549/250000000000)⟩, ⟨148, true, (326053/1000000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (1925232903/12500000000)⟩, ⟨145, true, (15903214103/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (739139/1000000)⟩, ⟨345, true, (10539/62500)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨129, true, (13999631373/125000000000)⟩, ⟨128, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739139/1000000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (14450981949/62500000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (739139/1000000)⟩, ⟨34, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (26589670333/50000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,8,9) true (218423/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((218423/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (699869227991/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((699869227991/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (119638358751/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((119638358751/250000000000))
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
    cap_seed hs (0,5,8) false (151191157377/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((151191157377/200000000000))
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
    cap_seed hs (0,3,1) true (9564617153/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((9564617153/15625000000))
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
    cap_seed hs (0,2,8) true (113559004877/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((113559004877/250000000000))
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
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (1925232903/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-1925232903/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (13999631373/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-13999631373/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [[(-1,[34, 68]), (1,[36, 48]), (-1,[38, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,8⟩
def clause : Clause := [[(-1,[245, 268]), (1,[246, 258]), (-1,[248, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(1,[126, 289]), (-1,[128, 269]), (-1,[129, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,6,8⟩
def clause : Clause := [[(1,[123, 168]), (-1,[126, 138]), (-1,[128, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,2,4,8⟩
def clause : Clause := [[(1,[26, 468]), (-1,[46, 268]), (-1,[68, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [[(1,[36, 468]), (-1,[46, 368]), (-1,[68, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(-1,[46, 168]), (1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,4,7⟩
def clause : Clause := [[(1,[28, 478]), (-1,[48, 278]), (-1,[78, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (-1,[256, 34]), (1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 7 0 3 4 8
def clause : Clause := [[(-1,[34, 278]), (1,[348, 27]), (1,[48, 237]), (-1,[38, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 4 0 2 7 8
def clause : Clause := [[(1,[27, 348]), (-1,[278, 34]), (-1,[78, 234]), (1,[28, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(1,[267, 138]), (-1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 3 4 1 8
def clause : Clause := [[(-1,[134, 678]), (-1,[148, 367]), (1,[138, 467]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (-1,[158, 367]), (1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(-1,[134]), (-1,[136]), (1,[346]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(-1,[135]), (-1,[136]), (1,[356]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.quad (2,3,8,4) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (-1,[36, 347]), (1,[37, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(-1,[46, 167]), (1,[16, 467]), (-1,[67, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨7,0,2,3,8⟩
def clause : Clause := [[(1,[27, 378]), (-1,[37, 278]), (-1,[78, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(-1,[27, 457]), (1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨7,0,2,4,8⟩
def clause : Clause := [[(1,[27, 478]), (-1,[47, 278]), (-1,[78, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨7,2,3,4,8⟩
def clause : Clause := [[(1,[237, 478]), (-1,[247, 378]), (-1,[278, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨7,2,3,6,8⟩
def clause : Clause := [[(-1,[237, 678]), (1,[267, 378]), (-1,[278, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨7,3,4,6,8⟩
def clause : Clause := [[(-1,[347, 678]), (-1,[367, 478]), (1,[378, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (-1,[367, 578]), (1,[378, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 6 7 2 3 4 8
def clause : Clause := [[(-1,[234, 678]), (1,[348, 267]), (-1,[248, 367]), (1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,5,8)
def clause : Clause := [[(1,[35]), (-1,[58]), (-1,[38]), (1,[358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(1,[47]), (-1,[78]), (-1,[48]), (1,[478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(1,[247]), (1,[278]), (-1,[248]), (1,[478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,4,7,8)
def clause : Clause := [[(1,[347]), (-1,[378]), (1,[348]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (-1,[378]), (1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def terms : SignedPoly := [((-2697/5000),[]), (1,[(0,2,8)]), (1,[(0,8,4)]), (1,[(2,6,7)]), (-1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,0,3,4,6⟩
def clause : Clause := [[(1,[37, 467]), (-1,[47, 367]), (-1,[67, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (1,[47, 378]), (-1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨7,3,4,5,8⟩
def clause : Clause := [[(1,[347, 578]), (-1,[357, 478]), (-1,[378, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,3,8,4) [7] true (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    signed_clause hs C57.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 1) (k := 3) (l := 4) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 2)
          (c := 8) (d := 4) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 8) (d := 4) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 8) (d := 4) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (2,4,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (2,4,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (0,8,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (0,8,7)) (sg := false) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := le_abs_self (sarea (W 4) (W 6) (W 7)-sarea (W 2) (W 6) (W 7))
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 46, 34], ⟨27, false, (268237/1000000)⟩⟩, ⟨.polynomial 1, [14, 53, 50], ⟨346, false, (116557/200000)⟩⟩, ⟨.polynomial 2, [51, 49, 21], ⟨48, true, (351643/1000000)⟩⟩, ⟨.polynomial 2, [12, 52, 50], ⟨468, false, (361737/1000000)⟩⟩, ⟨.polynomial 3, [58, 51, 55, 53, 13], ⟨36, true, (33041/200000)⟩⟩, ⟨.polynomial 4, [48, 41, 45, 44, 10], ⟨246, true, (133131/1000000)⟩⟩, ⟨.polynomial 5, [44, 41, 43, 42, 10], ⟨126, true, (109637/1000000)⟩⟩, ⟨.polynomial 6, [60, 38, 58, 40, 20], ⟨358, true, (150609/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (150609/1000000)⟩, ⟨126, true, (109637/1000000)⟩, ⟨246, true, (133131/1000000)⟩, ⟨36, true, (33041/200000)⟩, ⟨468, false, (361737/1000000)⟩, ⟨48, true, (351643/1000000)⟩, ⟨346, false, (116557/200000)⟩, ⟨27, false, (268237/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [62, 36, 3, 40, 6], ⟨13, true, (160137/500000)⟩⟩, ⟨.polynomial 8, [41, 34, 40, 37, 9], ⟨346, true, (80809/200000)⟩⟩, ⟨.polynomial 8, [42, 35, 41, 38, 8], ⟨138, true, (368693/1000000)⟩⟩, ⟨.polynomial 9, [53, 39, 4, 43, 18], ⟨146, true, (61173/250000)⟩⟩, ⟨.polynomial 10, [5, 1, 50, 40, 19], ⟨168, true, (171481/1000000)⟩⟩, ⟨.polynomial 11, [62, 49, 60, 7, 9], ⟨26, true, (21191/200000)⟩⟩, ⟨.polynomial 12, [63, 39, 61, 4, 10], ⟨36, true, (35121/200000)⟩⟩, ⟨.polynomial 13, [64, 2, 62, 3, 11], ⟨16, true, (21399/200000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (21399/200000)⟩, ⟨36, true, (35121/200000)⟩, ⟨26, true, (21191/200000)⟩, ⟨168, true, (171481/1000000)⟩, ⟨146, true, (61173/250000)⟩, ⟨138, true, (368693/1000000)⟩, ⟨346, true, (80809/200000)⟩, ⟨13, true, (160137/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [13, 50, 62, 56, 30], ⟨478, true, (129117/1000000)⟩⟩, ⟨.polynomial 15, [60, 2, 39, 73, 56, 71, 29], ⟨246, true, (145757/1000000)⟩⟩, ⟨.polynomial 16, [51, 2, 41, 3, 48, 67, 21], ⟨56, true, (341/2500)⟩⟩, ⟨.polynomial 17, [73, 53, 70, 60, 21, 18, 28], ⟨237, true, (1488/15625)⟩⟩, ⟨.polynomial 18, [54, 74, 66, 65, 19, 22, 34], ⟨347, true, (22967/200000)⟩⟩, ⟨.polynomial 19, [55, 12, 67, 65, 76, 48, 21], ⟨27, true, (19199/125000)⟩⟩, ⟨.polynomial 20, [71, 11, 69, 54, 19, 50, 33], ⟨468, true, (221733/1000000)⟩⟩, ⟨.polynomial 21, [39, 67, 57, 51, 59, 50, 23], ⟨267, true, (56923/500000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (56923/500000)⟩, ⟨468, true, (221733/1000000)⟩, ⟨27, true, (19199/125000)⟩, ⟨347, true, (22967/200000)⟩, ⟨237, true, (1488/15625)⟩, ⟨56, true, (341/2500)⟩, ⟨246, true, (145757/1000000)⟩, ⟨478, true, (129117/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨267, true, (56923/500000)⟩, ⟨468, true, (221733/1000000)⟩, ⟨27, true, (19199/125000)⟩, ⟨347, true, (22967/200000)⟩, ⟨237, true, (1488/15625)⟩, ⟨56, true, (341/2500)⟩, ⟨246, true, (145757/1000000)⟩, ⟨478, true, (129117/1000000)⟩, ⟨36, true, (35121/200000)⟩, ⟨26, true, (21191/200000)⟩, ⟨358, true, (150609/1000000)⟩, ⟨468, false, (361737/1000000)⟩, ⟨27, false, (268237/1000000)⟩, ⟨138, false, (26589670333/50000000000)⟩, ⟨358, false, (260861/1000000)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨134, false, (84096785897/100000000000)⟩, ⟨248, false, (119638358751/250000000000)⟩, ⟨58, false, (151191157377/200000000000)⟩, ⟨48, false, (547737/1000000)⟩, ⟨38, false, (425372292239/1000000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨34, false, (48049018051/62500000000)⟩, ⟨28, false, (113559004877/250000000000)⟩, ⟨24, false, (609553371973/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (45985034609/100000000000)⟩, ⟨148, true, (326053/1000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15903214103/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (739139/1000000)⟩, ⟨345, true, (10539/62500)⟩, ⟨278, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (15059946447/62500000000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (14450981949/62500000000)⟩, ⟨35, true, (739139/1000000)⟩, ⟨34, true, (347/500)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 16, 20, 23, 24, 25, 26, 27, 30, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 44, 45, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 65, 67, 70, 71, 72, 73, 74, 77, 78] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [37, 25, 28, 32, 36, 26, 13], ⟨467, true, (12659/62500)⟩⟩, ⟨.polynomial 23, [36, 26, 28, 33, 11, 27, 14], ⟨567, true, (236017/1000000)⟩⟩, ⟨.polynomial 24, [11, 47, 8], ⟨24, true, (43089/125000)⟩⟩, ⟨.polynomial 25, [25, 11, 48], ⟨346, false, (25009/50000)⟩⟩, ⟨.polynomial 26, [25, 12, 9], ⟨356, false, (519371/1000000)⟩⟩, ⟨.polynomial 27, [50, 49, 4], ⟨47, true, (6071/15625)⟩⟩, ⟨.polynomial 28, [51, 49, 7], ⟨48, true, (407733/1000000)⟩⟩, ⟨.polynomial 29, [47, 46, 14], ⟨248, true, (315117/1000000)⟩⟩]
def state3 : List Endpoint := [⟨248, true, (315117/1000000)⟩, ⟨48, true, (407733/1000000)⟩, ⟨47, true, (6071/15625)⟩, ⟨356, false, (519371/1000000)⟩, ⟨346, false, (25009/50000)⟩, ⟨24, true, (43089/125000)⟩, ⟨567, true, (236017/1000000)⟩, ⟨467, true, (12659/62500)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [45, 4, 41], ⟨146, true, (331959/1000000)⟩⟩, ⟨.polynomial 31, [12, 41, 8], ⟨346, true, (410379/1000000)⟩⟩, ⟨.polynomial 32, [45, 5, 43], ⟨156, true, (4887/15625)⟩⟩, ⟨.polynomial 33, [45, 43, 9], ⟨356, true, (422017/1000000)⟩⟩, ⟨.polynomial 34, [27], ⟨234, true, (76529/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,4, false⟩, [36, 52, 55, 15, 37, 32], ⟨47, false, (115963/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,4, false⟩, [37, 53, 56, 16, 11, 31], ⟨247, false, (10601/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 3,4, false⟩, [38, 54, 57, 17, 63, 2, 30], ⟨347, true, (120387/1000000)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (120387/1000000)⟩, ⟨247, false, (10601/50000)⟩, ⟨47, false, (115963/250000)⟩, ⟨234, true, (76529/250000)⟩, ⟨356, true, (422017/1000000)⟩, ⟨156, true, (4887/15625)⟩, ⟨346, true, (410379/1000000)⟩, ⟨146, true, (331959/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [39, 55, 58, 18, 62, 57, 45], ⟨457, true, (151591/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,8, true⟩, [40, 56, 59, 19, 10, 9], ⟨478, true, (29599/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,5, true⟩, [40, 8, 63, 26, 65, 64], ⟨56, true, (142227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [40, 7, 0, 27, 12, 55, 48], ⟨468, true, (126381/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,4, true⟩, [6, 19, 64, 65, 44, 60], ⟨246, false, (346483/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,7, true⟩, [40, 1, 64, 66, 33, 6, 60], ⟨267, false, (98679/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,8, true⟩, [41, 2, 65, 67, 45, 39], ⟨268, false, (386079/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [42, 3, 66, 68, 45, 59], ⟨346, false, (491931/1000000)⟩⟩]
def state5 : List Endpoint := [⟨346, false, (491931/1000000)⟩, ⟨268, false, (386079/1000000)⟩, ⟨267, false, (98679/500000)⟩, ⟨246, false, (346483/1000000)⟩, ⟨468, true, (126381/500000)⟩, ⟨56, true, (142227/1000000)⟩, ⟨478, true, (29599/200000)⟩, ⟨457, true, (151591/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [43, 4, 67, 69, 45, 62, 34], ⟨356, false, (61857/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,8, true⟩, [44, 5, 68, 70, 45, 40], ⟨368, false, (61037/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [45, 6, 69, 71, 44, 55], ⟨568, false, (483459/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,6, true⟩, [4, 52, 66, 27, 6, 38], ⟨467, false, (270927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,3, false⟩, [4, 27, 60, 12, 76, 36], ⟨37, true, (6967/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,6, false⟩, [4, 27, 61, 63, 62, 18], ⟨167, true, (20627/200000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 3,4, true⟩, [4, 55, 61, 62, 6, 66], ⟨347, false, (2559/15625)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 3,8, true⟩, [5, 56, 62, 63, 5], ⟨378, false, (23837/200000)⟩⟩]
def state6 : List Endpoint := [⟨378, false, (23837/200000)⟩, ⟨347, false, (2559/15625)⟩, ⟨167, true, (20627/200000)⟩, ⟨37, true, (6967/40000)⟩, ⟨467, false, (270927/1000000)⟩, ⟨568, false, (483459/1000000)⟩, ⟨368, false, (61037/200000)⟩, ⟨356, false, (61857/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨378, false, (23837/200000)⟩, ⟨347, false, (2559/15625)⟩, ⟨167, true, (20627/200000)⟩, ⟨37, true, (6967/40000)⟩, ⟨467, false, (270927/1000000)⟩, ⟨568, false, (483459/1000000)⟩, ⟨368, false, (61037/200000)⟩, ⟨346, false, (491931/1000000)⟩, ⟨267, false, (98679/500000)⟩, ⟨56, true, (142227/1000000)⟩, ⟨478, true, (29599/200000)⟩, ⟨457, true, (151591/1000000)⟩, ⟨347, true, (120387/1000000)⟩, ⟨47, false, (115963/250000)⟩, ⟨146, true, (331959/1000000)⟩, ⟨47, true, (6071/15625)⟩, ⟨567, true, (236017/1000000)⟩, ⟨237, true, (1488/15625)⟩, ⟨468, false, (361737/1000000)⟩, ⟨27, false, (268237/1000000)⟩, ⟨358, false, (260861/1000000)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨134, false, (84096785897/100000000000)⟩, ⟨48, false, (547737/1000000)⟩, ⟨38, false, (425372292239/1000000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨28, false, (113559004877/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15903214103/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739139/1000000)⟩, ⟨345, true, (10539/62500)⟩, ⟨278, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (347/500)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 8, 10, 13, 14, 15, 16, 18, 23, 26, 30, 36, 43, 44, 46, 47, 48, 51, 52, 53, 55, 57, 61, 62, 63, 64, 66, 67, 70, 71, 72, 74, 75, 76, 77, 80] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,8,6), 7, 4,8, false⟩, [6, 27, 30, 31, 21, 18], ⟨478, false, (46203/250000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 5,8, false⟩, [7, 28, 31, 32, 21, 6], ⟨578, false, (2683/10000)⟩⟩, ⟨.polynomial 35, [5, 39, 32], ⟨38, true, (14407/40000)⟩⟩, ⟨.polynomial 36, [12, 42, 19], ⟨57, true, (117811/250000)⟩⟩, ⟨.polynomial 37, [21, 40, 16], ⟨234, true, (308619/1000000)⟩⟩, ⟨.polynomial 38, [41, 40, 15], ⟨248, true, (66799/200000)⟩⟩, ⟨.polynomial 3, [47, 44, 3, 46, 29], ⟨36, true, (178987/1000000)⟩⟩, ⟨.polynomial 39, [48, 38, 0, 19, 14], ⟨37, true, (175003/1000000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (175003/1000000)⟩, ⟨36, true, (178987/1000000)⟩, ⟨248, true, (66799/200000)⟩, ⟨234, true, (308619/1000000)⟩, ⟨57, true, (117811/250000)⟩, ⟨38, true, (14407/40000)⟩, ⟨578, false, (2683/10000)⟩, ⟨478, false, (46203/250000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [48, 10, 47, 22, 12], ⟨16, true, (18669/125000)⟩⟩, ⟨.polynomial 41, [1, 44, 46, 26, 9], ⟨27, true, (13179/62500)⟩⟩, ⟨.polynomial 41, [2, 45, 47, 27, 29], ⟨378, true, (23423/250000)⟩⟩, ⟨.polynomial 42, [1, 22, 7, 47, 24], ⟨257, true, (81697/500000)⟩⟩, ⟨.polynomial 43, [27, 47, 49, 48, 11], ⟨27, true, (242319/1000000)⟩⟩, ⟨.polynomial 43, [28, 48, 50, 49, 32], ⟨478, true, (33391/200000)⟩⟩, ⟨.polynomial 43, [33, 13, 51, 50, 49], ⟨47, false, (27503/62500)⟩⟩, ⟨.polynomial 43, [34, 14, 52, 51, 30], ⟨278, false, (6583/62500)⟩⟩]
def state8 : List Endpoint := [⟨278, false, (6583/62500)⟩, ⟨47, false, (27503/62500)⟩, ⟨478, true, (33391/200000)⟩, ⟨27, true, (242319/1000000)⟩, ⟨257, true, (81697/500000)⟩, ⟨378, true, (23423/250000)⟩, ⟨27, true, (13179/62500)⟩, ⟨16, true, (18669/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [35, 15, 31, 51, 53], ⟨247, false, (18063/125000)⟩⟩, ⟨.polynomial 44, [13, 52, 54, 5, 36], ⟨578, true, (110017/500000)⟩⟩, ⟨.polynomial 45, [54, 7, 53, 30, 17], ⟨237, true, (107727/1000000)⟩⟩, ⟨.polynomial 46, [0, 46, 54, 50, 19], ⟨267, true, (156627/1000000)⟩⟩, ⟨.polynomial 47, [32, 47, 51, 6, 24], ⟨378, true, (49317/500000)⟩⟩, ⟨.polynomial 47, [33, 48, 52, 7, 21], ⟨467, true, (56053/250000)⟩⟩, ⟨.polynomial 48, [54, 49, 53, 4, 22], ⟨567, true, (12213/50000)⟩⟩, ⟨.polynomial 16, [57, 14, 52, 16, 56, 63, 45], ⟨56, true, (145533/1000000)⟩⟩]
def state9 : List Endpoint := [⟨56, true, (145533/1000000)⟩, ⟨567, true, (12213/50000)⟩, ⟨467, true, (56053/250000)⟩, ⟨378, true, (49317/500000)⟩, ⟨267, true, (156627/1000000)⟩, ⟨237, true, (107727/1000000)⟩, ⟨578, true, (110017/500000)⟩, ⟨247, false, (18063/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 17, [65, 59, 21, 60, 45, 43, 47], ⟨237, true, (21803/200000)⟩⟩, ⟨.polynomial 18, [60, 66, 62, 20, 44, 46, 51], ⟨347, true, (120899/1000000)⟩⟩, ⟨.polynomial 49, [21, 53, 20, 57, 47, 34, 30], ⟨238, true, (116503/1000000)⟩⟩, ⟨.polynomial 50, [52, 24, 47], ⟨58, false, (366031/500000)⟩⟩, ⟨.polynomial 27, [68, 13, 67], ⟨467, false, (7939/31250)⟩⟩, ⟨.polynomial 51, [14, 66, 28], ⟨48, false, (26593/50000)⟩⟩, ⟨.polynomial 52, [5, 66, 4], ⟨234, true, (161457/500000)⟩⟩, ⟨.polynomial 53, [14, 15, 30], ⟨248, false, (108661/250000)⟩⟩]
def state10 : List Endpoint := [⟨248, false, (108661/250000)⟩, ⟨234, true, (161457/500000)⟩, ⟨48, false, (26593/50000)⟩, ⟨467, false, (7939/31250)⟩, ⟨58, false, (366031/500000)⟩, ⟨238, true, (116503/1000000)⟩, ⟨347, true, (120899/1000000)⟩, ⟨237, true, (21803/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨248, false, (108661/250000)⟩, ⟨234, true, (161457/500000)⟩, ⟨48, false, (26593/50000)⟩, ⟨467, false, (7939/31250)⟩, ⟨58, false, (366031/500000)⟩, ⟨238, true, (116503/1000000)⟩, ⟨347, true, (120899/1000000)⟩, ⟨56, true, (145533/1000000)⟩, ⟨567, true, (12213/50000)⟩, ⟨467, true, (56053/250000)⟩, ⟨378, true, (49317/500000)⟩, ⟨267, true, (156627/1000000)⟩, ⟨47, false, (27503/62500)⟩, ⟨478, true, (33391/200000)⟩, ⟨27, true, (242319/1000000)⟩, ⟨36, true, (178987/1000000)⟩, ⟨578, false, (2683/10000)⟩, ⟨478, false, (46203/250000)⟩, ⟨378, false, (23837/200000)⟩, ⟨347, false, (2559/15625)⟩, ⟨457, true, (151591/1000000)⟩, ⟨27, false, (268237/1000000)⟩, ⟨358, false, (260861/1000000)⟩, ⟨348, false, (142883221557/1000000000000)⟩, ⟨38, false, (425372292239/1000000000000)⟩, ⟨35, false, (51961/62500)⟩, ⟨28, false, (113559004877/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (347/500)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 17, 18, 19, 25, 30, 31, 32, 33, 43, 51, 52, 53, 56, 57, 58, 59, 60, 63, 64, 67, 68, 69, 70, 71, 72, 73] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 31, [6, 29, 9], ⟨346, true, (438111/1000000)⟩⟩, ⟨.polynomial 54, [20, 11, 14], ⟨348, true, (101813/1000000)⟩⟩, ⟨.polynomial 33, [32, 31, 10], ⟨356, true, (21513/50000)⟩⟩, ⟨.polynomial 55, [32, 13, 30], ⟨368, true, (142317/500000)⟩⟩, ⟨.polynomial 56, [7, 21, 31], ⟨468, false, (17293/50000)⟩⟩, ⟨.polynomial 57, [31, 16, 14], ⟨48, true, (233001/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 3,4, false⟩, [32, 37, 39, 20, 43, 7, 29], ⟨347, true, (61913/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [32, 4, 14, 22, 1, 5, 35], ⟨468, true, (287581/1000000)⟩⟩]
def state11 : List Endpoint := [⟨468, true, (287581/1000000)⟩, ⟨347, true, (61913/500000)⟩, ⟨48, true, (233001/500000)⟩, ⟨468, false, (17293/50000)⟩, ⟨368, true, (142317/500000)⟩, ⟨356, true, (21513/50000)⟩, ⟨348, true, (101813/1000000)⟩, ⟨346, true, (438111/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,7,4), 6, 3,8, true⟩, [20, 17, 43, 44, 32, 31, 26], ⟨368, false, (150481/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 5,8, false⟩, [21, 18, 44, 45, 13, 37, 25], ⟨568, false, (229841/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,8, true⟩, [12, 2, 44, 46, 36, 10], ⟨268, false, (46423/125000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 3,8, false⟩, [0, 38, 42, 22, 16, 7], ⟨378, true, (2009/20000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 3,8, true⟩, [3, 39, 0, 41, 3], ⟨378, false, (57481/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,6, false⟩, [4, 40, 1, 42, 12, 5], ⟨467, true, (44849/200000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,8, false⟩, [5, 41, 2, 43, 37, 9], ⟨478, false, (35253/200000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 5,8, false⟩, [6, 42, 3, 44, 37, 5], ⟨578, false, (256199/1000000)⟩⟩]
def state12 : List Endpoint := [⟨578, false, (256199/1000000)⟩, ⟨478, false, (35253/200000)⟩, ⟨467, true, (44849/200000)⟩, ⟨378, false, (57481/500000)⟩, ⟨378, true, (2009/20000)⟩, ⟨268, false, (46423/125000)⟩, ⟨568, false, (229841/500000)⟩, ⟨368, false, (150481/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨578, false, (256199/1000000)⟩, ⟨478, false, (35253/200000)⟩, ⟨467, true, (44849/200000)⟩, ⟨378, false, (57481/500000)⟩, ⟨347, true, (61913/500000)⟩, ⟨467, false, (7939/31250)⟩, ⟨457, true, (151591/1000000)⟩, ⟨27, false, (268237/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 9, 19, 36, 37, 43, 45, 46, 47, 48, 49, 51, 52] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 58, [15, 14, 2], ⟨47, true, (82049/200000)⟩⟩, ⟨.polynomial 43, [0, 12, 14, 13, 8], ⟨478, true, (174479/1000000)⟩⟩, ⟨.polynomial 43, [9, 3, 15, 14, 13], ⟨47, false, (103849/250000)⟩⟩, ⟨.polynomial 59, [2, 12, 17, 7, 8], ⟨37, true, (48877/250000)⟩⟩, ⟨.polynomial 60, [0, 2, 17, 8, 1], ⟨378, true, (109841/1000000)⟩⟩, ⟨.polynomial 61, [15, 3, 0, 11, 5], ⟨347, true, (128327/1000000)⟩⟩, ⟨.polynomial 47, [0, 14, 15, 4, 9], ⟨467, true, (122479/500000)⟩⟩, ⟨.polynomial 27, [4, 21, 0], ⟨46, false, (38719/500000)⟩⟩]
def state13 : List Endpoint := [⟨46, false, (38719/500000)⟩, ⟨467, true, (122479/500000)⟩, ⟨347, true, (128327/1000000)⟩, ⟨378, true, (109841/1000000)⟩, ⟨37, true, (48877/250000)⟩, ⟨47, false, (103849/250000)⟩, ⟨478, true, (174479/1000000)⟩, ⟨47, true, (82049/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEP hBFP hBPS hBQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  exact false_of_endpoints (index := areaIndex (0,4,6))
    (l := 23) (u := 0) (low := (93/1000)) (high := (38719/500000))
    hstate13 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : False := by
  have hbox := BoundsRmmppp.bounds_hold p hc  hAFP hAEP hAQR hBEP hBFP
  exact Stage0.excluded p hc hbox hAFP hAEP hAQR hBEP hBFP hBPS hBQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmmppppm
