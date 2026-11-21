module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmpmppmpp

/-! The scalar contradiction of the RE/HA route BoundsRmpmppmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmppmppp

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

open UpperSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (8,9,7) true, Bracket.fact (7,4,0) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-4135638356293/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-26315917993/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-37489694827/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-33759429/393756250))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-1355217083627/7843750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((432046061183/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((118198909719/2510000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-894372519/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3408860088741/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-185791/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((1377750096597/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-1443293614091/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((485960494773/7843750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-18216990663/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb16 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (8,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨158, false, (51394447821/63001000000)⟩, ⟨136, false, (8808496476579/15687500000000)⟩, ⟨358, false, (171203/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨126, false, (10445698909/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (68767093635527/125500000000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (7432077383/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨25, false, (21101237540141/31375000000000)⟩, ⟨24, false, (20735150790141/31375000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (56732906364473/125500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5641427399/31500500000)⟩, ⟨36, true, (4135638356293/25100000000000)⟩, ⟨35, true, (328797/500000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmppmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (51394447821/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51394447821/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (8808496476579/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((8808496476579/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (171203/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((171203/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (10445698909/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((10445698909/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (68767093635527/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((68767093635527/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (7432077383/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((7432077383/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (25859072601/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25859072601/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (21101237540141/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((21101237540141/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (20735150790141/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((20735150790141/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (56732906364473/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-56732906364473/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5641427399/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5641427399/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (4135638356293/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-4135638356293/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (328797/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-328797/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(1,[34, 56]), (-1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 2 3 4 1 6
def clause : Clause := [[(1,[134, 26]), (-1,[146, 23]), (-1,[136, 24]), (-1,[346, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    signed_clause hs C65.terms (by
      have h := p.upper_area.1
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.2
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 36, 35], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [70, 61, 68, 66, 18], ⟨13, true, (16189/125000)⟩⟩, ⟨.polynomial 2, [67, 63, 66, 65, 18], ⟨56, true, (110443/1000000)⟩⟩, ⟨.polynomial 3, [71, 46, 70, 50, 11], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [54, 45, 52, 47, 11], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [70, 40, 3, 41, 8], ⟨36, true, (111531/500000)⟩⟩, ⟨.polynomial 6, [46, 41, 45, 42, 9], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 7, [69, 56, 68, 57, 25], ⟨146, true, (136921/1000000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (136921/1000000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (111531/500000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨56, true, (110443/1000000)⟩, ⟨13, true, (16189/125000)⟩, ⟨156, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 36, 63, 58, 20], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 9, [46, 1, 44, 42, 13], ⟨156, true, (73863/500000)⟩⟩, ⟨.polynomial 10, [49, 32, 44, 2, 11], ⟨147, true, (17203/125000)⟩⟩, ⟨.polynomial 11, [48, 33, 45, 1, 12], ⟨157, true, (139413/1000000)⟩⟩, ⟨.polynomial 12, [57, 47, 56, 48, 11], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 13, [60, 38, 4, 42, 19], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [6, 83, 49, 82, 7, 81, 18], ⟨26, true, (115321/1000000)⟩⟩, ⟨.polynomial 15, [50, 74, 37, 80, 49, 12, 26], ⟨367, true, (147539/1000000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (147539/1000000)⟩, ⟨26, true, (115321/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨157, true, (139413/1000000)⟩, ⟨147, true, (17203/125000)⟩, ⟨156, true, (73863/500000)⟩, ⟨129, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 73, 49, 1, 62, 77, 24], ⟨56, true, (2391/15625)⟩⟩, ⟨.polynomial 17, [68, 70, 46, 83, 64, 76, 23], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 18, [80, 54, 75, 58, 79, 55, 33], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 19, [87, 7, 69, 78, 86, 50, 31], ⟨257, true, (18607/125000)⟩⟩, ⟨.polynomial 20, [68, 41, 61, 1, 67, 42, 25], ⟨479, true, (156431/1000000)⟩⟩, ⟨.polynomial 21, [86, 43, 57, 77, 4, 55, 34], ⟨157, true, (142473/1000000)⟩⟩, ⟨.polynomial 22, [8, 64, 13, 49, 69, 44, 30], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 23, [63, 45, 56, 7, 60, 50, 27], ⟨567, true, (10753/100000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (10753/100000)⟩, ⟨679, true, (47159/500000)⟩, ⟨157, true, (142473/1000000)⟩, ⟨479, true, (156431/1000000)⟩, ⟨257, true, (18607/125000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (2391/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [9, 85, 73], ⟨24, true, (301321/1000000)⟩⟩, ⟨.polynomial 25, [7, 81, 14], ⟨14, true, (362283/1000000)⟩⟩, ⟨.polynomial 26, [8, 79, 5], ⟨49, true, (38109/100000)⟩⟩, ⟨.polynomial 27, [86, 83, 5], ⟨15, true, (328473/1000000)⟩⟩, ⟨.polynomial 28, [15, 73, 64], ⟨235, true, (288863/1000000)⟩⟩, ⟨.polynomial 29, [9, 70, 52], ⟨259, true, (41857/125000)⟩⟩, ⟨.polynomial 30, [25, 72, 52], ⟨126, true, (289239/1000000)⟩⟩, ⟨.polynomial 31, [24, 15, 58], ⟨347, true, (353489/1000000)⟩⟩]
def state3 : List Endpoint := [⟨347, true, (353489/1000000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (41857/125000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨15, true, (328473/1000000)⟩, ⟨49, true, (38109/100000)⟩, ⟨14, true, (362283/1000000)⟩, ⟨24, true, (301321/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [68, 16, 8], ⟨357, true, (348069/1000000)⟩⟩, ⟨.polynomial 33, [67, 17, 55], ⟨136, true, (333539/1000000)⟩⟩, ⟨.polynomial 34, [5, 43], ⟨234, true, (6707/50000)⟩⟩, ⟨.polynomial 35, [0], ⟨123, true, (6707/50000)⟩⟩, ⟨.polynomial 36, [8], ⟨13, true, (328473/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [55, 86, 98, 22, 104, 45], ⟨126, false, (24669/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [56, 87, 99, 23, 34, 45], ⟨269, false, (153821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [57, 88, 100, 24, 13, 89], ⟨146, true, (148641/1000000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (148641/1000000)⟩, ⟨269, false, (153821/250000)⟩, ⟨126, false, (24669/40000)⟩, ⟨13, true, (328473/1000000)⟩, ⟨123, true, (6707/50000)⟩, ⟨234, true, (6707/50000)⟩, ⟨136, true, (333539/1000000)⟩, ⟨357, true, (348069/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [58, 89, 101, 25, 13, 87], ⟨469, true, (151287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [59, 90, 102, 26, 99, 11, 70], ⟨569, true, (19151/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [58, 35, 103, 36, 14, 79, 75], ⟨156, true, (108169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [59, 36, 104, 37, 102, 10, 74], ⟨567, true, (15237/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [59, 80, 27, 38, 58, 55], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [57, 34, 101, 27, 103, 74, 70], ⟨579, true, (25399/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [57, 24, 102, 105, 115, 17, 10], ⟨237, true, (31599/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [58, 25, 103, 106, 22, 98, 97], ⟨247, true, (42787/125000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (42787/125000)⟩, ⟨237, true, (31599/250000)⟩, ⟨579, true, (25399/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨567, true, (15237/125000)⟩, ⟨156, true, (108169/500000)⟩, ⟨569, true, (19151/125000)⟩, ⟨469, true, (151287/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨247, true, (42787/125000)⟩, ⟨237, true, (31599/250000)⟩, ⟨579, true, (25399/200000)⟩, ⟨16, false, (294981/500000)⟩, ⟨567, true, (15237/125000)⟩, ⟨156, true, (108169/500000)⟩, ⟨569, true, (19151/125000)⟩, ⟨469, true, (151287/1000000)⟩, ⟨146, true, (148641/1000000)⟩, ⟨269, false, (153821/250000)⟩, ⟨126, false, (24669/40000)⟩, ⟨13, true, (328473/1000000)⟩, ⟨136, true, (333539/1000000)⟩, ⟨347, true, (353489/1000000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (41857/125000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨15, true, (328473/1000000)⟩, ⟨24, true, (301321/1000000)⟩, ⟨679, true, (47159/500000)⟩, ⟨157, true, (142473/1000000)⟩, ⟨479, true, (156431/1000000)⟩, ⟨257, true, (18607/125000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (2391/15625)⟩, ⟨367, true, (147539/1000000)⟩, ⟨26, true, (115321/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨147, true, (17203/125000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨158, false, (51394447821/63001000000)⟩, ⟨136, false, (8808496476579/15687500000000)⟩, ⟨358, false, (171203/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (68767093635527/125500000000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨24, false, (20735150790141/31375000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5641427399/31500500000)⟩, ⟨35, true, (328797/500000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19, 20, 23, 25, 26, 27, 28, 30, 31, 32, 33, 34, 37, 39, 41, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 63, 64, 66, 67, 68, 70, 72, 73, 74, 77, 78, 80, 81, 82, 84, 86, 87, 88, 89, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 109, 111, 113, 114, 115, 117] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [41, 20, 71, 73, 26, 62, 14], ⟨267, true, (12547/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [41, 3, 69, 74, 75, 55, 8], ⟨467, true, (101213/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [5, 50, 71, 73, 74, 52, 8], ⟨579, true, (131811/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [42, 57, 65, 67, 80, 26, 76], ⟨67, true, (99561/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [41, 25, 65, 4, 69, 33], ⟨127, true, (22319/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [41, 2, 66, 27, 83, 22, 75], ⟨17, true, (61041/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 54, 5, 1, 72, 61, 60], ⟨457, true, (63627/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 55, 6, 2, 70, 34, 14], ⟨479, true, (197329/1000000)⟩⟩]
def state6 : List Endpoint := [⟨479, true, (197329/1000000)⟩, ⟨457, true, (63627/500000)⟩, ⟨17, true, (61041/500000)⟩, ⟨127, true, (22319/200000)⟩, ⟨67, true, (99561/1000000)⟩, ⟨579, true, (131811/1000000)⟩, ⟨467, true, (101213/1000000)⟩, ⟨267, true, (12547/100000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 56, 7, 3, 23, 58, 14], ⟨579, true, (28073/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 17, 21, 39, 88, 27, 87], ⟨26, true, (172273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [45, 38, 66, 23, 70, 44], ⟨357, false, (316383/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,8, false⟩, [46, 39, 67, 24, 44, 64, 42], ⟨578, false, (645021/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [46, 17, 24, 69, 88, 23], ⟨36, true, (285091/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 17, 38, 70, 71, 66, 64], ⟨468, true, (120337/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [46, 62, 39, 70, 73, 22], ⟨147, true, (27913/200000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [3, 61, 64, 19, 31, 16, 82], ⟨236, true, (63027/500000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (63027/500000)⟩, ⟨147, true, (27913/200000)⟩, ⟨468, true, (120337/1000000)⟩, ⟨36, true, (285091/1000000)⟩, ⟨578, false, (645021/1000000)⟩, ⟨357, false, (316383/500000)⟩, ⟨26, true, (172273/1000000)⟩, ⟨579, true, (28073/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨236, true, (63027/500000)⟩, ⟨147, true, (27913/200000)⟩, ⟨468, true, (120337/1000000)⟩, ⟨36, true, (285091/1000000)⟩, ⟨26, true, (172273/1000000)⟩, ⟨579, true, (28073/200000)⟩, ⟨479, true, (197329/1000000)⟩, ⟨457, true, (63627/500000)⟩, ⟨17, true, (61041/500000)⟩, ⟨67, true, (99561/1000000)⟩, ⟨467, true, (101213/1000000)⟩, ⟨267, true, (12547/100000)⟩, ⟨247, true, (42787/125000)⟩, ⟨16, false, (294981/500000)⟩, ⟨567, true, (15237/125000)⟩, ⟨156, true, (108169/500000)⟩, ⟨269, false, (153821/250000)⟩, ⟨126, false, (24669/40000)⟩, ⟨13, true, (328473/1000000)⟩, ⟨136, true, (333539/1000000)⟩, ⟨679, true, (47159/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (2391/15625)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨136, false, (8808496476579/15687500000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨24, false, (20735150790141/31375000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5641427399/31500500000)⟩, ⟨35, true, (328797/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 6, 7, 8, 9, 10, 12, 14, 15, 16, 19, 20, 21, 25, 26, 27, 28, 35, 39, 40, 43, 45, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 80, 82, 86, 89, 90, 91, 92, 94, 95] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [10, 39], ⟨124, true, (701063/1000000)⟩⟩, ⟨.polynomial 38, [11, 21], ⟨249, true, (702381/1000000)⟩⟩, ⟨.polynomial 39, [12, 41], ⟨134, true, (701063/1000000)⟩⟩, ⟨.polynomial 40, [17, 42], ⟨135, true, (360873/500000)⟩⟩, ⟨.polynomial 41, [8, 59, 55], ⟨24, true, (358273/1000000)⟩⟩, ⟨.polynomial 42, [26, 13, 6], ⟨14, true, (196653/500000)⟩⟩, ⟨.polynomial 43, [14, 15, 45], ⟨16, true, (314643/1000000)⟩⟩, ⟨.polynomial 44, [7, 57, 53], ⟨235, true, (156027/500000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (156027/500000)⟩, ⟨16, true, (314643/1000000)⟩, ⟨14, true, (196653/500000)⟩, ⟨24, true, (358273/1000000)⟩, ⟨135, true, (360873/500000)⟩, ⟨134, true, (701063/1000000)⟩, ⟨249, true, (702381/1000000)⟩, ⟨124, true, (701063/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [18, 10, 45], ⟨478, true, (6291/20000)⟩⟩, ⟨.polynomial 4, [8, 58, 21, 33, 38], ⟨127, true, (22469/200000)⟩⟩, ⟨.polynomial 46, [69, 6, 28, 2, 44], ⟨123, true, (7741/40000)⟩⟩, ⟨.polynomial 47, [3, 30, 0, 57, 37], ⟨236, true, (69641/500000)⟩⟩, ⟨.polynomial 6, [60, 31, 9, 58, 38], ⟨346, true, (15173/125000)⟩⟩, ⟨.polynomial 7, [7, 64, 68, 12, 49], ⟨146, true, (77/500)⟩⟩, ⟨.polynomial 8, [72, 37, 67, 13, 47], ⟨129, true, (19731/200000)⟩⟩, ⟨.polynomial 11, [11, 54, 60, 30, 40], ⟨157, true, (155373/1000000)⟩⟩]
def state9 : List Endpoint := [⟨157, true, (155373/1000000)⟩, ⟨129, true, (19731/200000)⟩, ⟨146, true, (77/500)⟩, ⟨346, true, (15173/125000)⟩, ⟨236, true, (69641/500000)⟩, ⟨123, true, (7741/40000)⟩, ⟨127, true, (22469/200000)⟩, ⟨478, true, (6291/20000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 13, [14, 56, 1, 57, 44], ⟨149, true, (49467/500000)⟩⟩, ⟨.polynomial 15, [36, 71, 56, 74, 62, 39, 49], ⟨367, true, (20153/125000)⟩⟩, ⟨.polynomial 48, [4, 67, 57, 16, 28, 3, 34], ⟨147, true, (14567/100000)⟩⟩, ⟨.polynomial 18, [13, 65, 12, 67, 74, 15, 53], ⟨146, true, (20331/125000)⟩⟩, ⟨.polynomial 49, [15, 39, 71, 38, 75, 9, 47], ⟨26, true, (95861/500000)⟩⟩, ⟨.polynomial 50, [77, 40, 64, 39, 76, 17, 48], ⟨56, true, (179583/1000000)⟩⟩, ⟨.polynomial 51, [78, 67, 29, 40, 76, 19, 48], ⟨47, true, (141077/1000000)⟩⟩, ⟨.polynomial 52, [78, 68, 33, 41, 0, 42, 50], ⟨67, true, (101483/1000000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (101483/1000000)⟩, ⟨47, true, (141077/1000000)⟩, ⟨56, true, (179583/1000000)⟩, ⟨26, true, (95861/500000)⟩, ⟨146, true, (20331/125000)⟩, ⟨147, true, (14567/100000)⟩, ⟨367, true, (20153/125000)⟩, ⟨149, true, (49467/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 19, [19, 8, 23, 78, 82, 31, 57], ⟨257, true, (17623/100000)⟩⟩, ⟨.polynomial 22, [8, 36, 10, 35, 23, 64, 55], ⟨679, true, (1251/12500)⟩⟩, ⟨.polynomial 53, [21, 64, 20, 75, 84, 32, 56], ⟨79, true, (100683/1000000)⟩⟩, ⟨.polynomial 24, [6, 82, 78], ⟨24, true, (188861/500000)⟩⟩, ⟨.polynomial 26, [5, 1, 34], ⟨49, true, (439089/1000000)⟩⟩, ⟨.polynomial 27, [83, 37, 13], ⟨15, true, (74091/200000)⟩⟩, ⟨.polynomial 54, [84, 3, 35], ⟨59, true, (10439/31250)⟩⟩, ⟨.polynomial 28, [19, 81, 77], ⟨235, true, (162641/500000)⟩⟩]
def state11 : List Endpoint := [⟨235, true, (162641/500000)⟩, ⟨59, true, (10439/31250)⟩, ⟨15, true, (74091/200000)⟩, ⟨49, true, (439089/1000000)⟩, ⟨24, true, (188861/500000)⟩, ⟨79, true, (100683/1000000)⟩, ⟨679, true, (1251/12500)⟩, ⟨257, true, (17623/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [7, 81, 37], ⟨259, true, (81919/200000)⟩⟩, ⟨.polynomial 30, [23, 44, 72], ⟨126, true, (66163/200000)⟩⟩, ⟨.polynomial 31, [21, 16, 44], ⟨347, true, (383821/1000000)⟩⟩, ⟨.polynomial 32, [81, 17, 49], ⟨357, true, (9403/25000)⟩⟩, ⟨.polynomial 33, [81, 18, 75], ⟨136, true, (43403/125000)⟩⟩, ⟨.polynomial 36, [7], ⟨13, true, (74091/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 89, 93, 17, 0, 27, 65], ⟨136, false, (34403/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [75, 90, 94, 18, 10, 37], ⟨469, true, (160629/1000000)⟩⟩]
def state12 : List Endpoint := [⟨469, true, (160629/1000000)⟩, ⟨136, false, (34403/62500)⟩, ⟨13, true, (74091/200000)⟩, ⟨136, true, (43403/125000)⟩, ⟨357, true, (9403/25000)⟩, ⟨347, true, (383821/1000000)⟩, ⟨126, true, (66163/200000)⟩, ⟨259, true, (81919/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [76, 91, 95, 19, 9, 7, 81], ⟨569, true, (10717/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [76, 28, 96, 44, 11, 37, 85], ⟨156, true, (45559/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [77, 29, 97, 45, 96, 6, 49], ⟨567, true, (13697/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 27, 51, 97, 15, 95, 42], ⟨247, true, (180857/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [76, 28, 52, 98, 23, 94, 10], ⟨267, true, (149751/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [77, 29, 53, 99, 100, 88, 25], ⟨467, true, (51407/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [59, 85, 22, 54, 15, 86, 5], ⟨579, true, (36809/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [77, 27, 13, 98, 76, 32], ⟨269, false, (610379/1000000)⟩⟩]
def state13 : List Endpoint := [⟨269, false, (610379/1000000)⟩, ⟨579, true, (36809/250000)⟩, ⟨467, true, (51407/500000)⟩, ⟨267, true, (149751/1000000)⟩, ⟨247, true, (180857/500000)⟩, ⟨567, true, (13697/100000)⟩, ⟨156, true, (45559/200000)⟩, ⟨569, true, (10717/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨269, false, (610379/1000000)⟩, ⟨579, true, (36809/250000)⟩, ⟨467, true, (51407/500000)⟩, ⟨267, true, (149751/1000000)⟩, ⟨247, true, (180857/500000)⟩, ⟨567, true, (13697/100000)⟩, ⟨156, true, (45559/200000)⟩, ⟨569, true, (10717/62500)⟩, ⟨469, true, (160629/1000000)⟩, ⟨136, false, (34403/62500)⟩, ⟨13, true, (74091/200000)⟩, ⟨136, true, (43403/125000)⟩, ⟨347, true, (383821/1000000)⟩, ⟨259, true, (81919/200000)⟩, ⟨235, true, (162641/500000)⟩, ⟨15, true, (74091/200000)⟩, ⟨24, true, (188861/500000)⟩, ⟨679, true, (1251/12500)⟩, ⟨257, true, (17623/100000)⟩, ⟨47, true, (141077/1000000)⟩, ⟨56, true, (179583/1000000)⟩, ⟨146, true, (20331/125000)⟩, ⟨147, true, (14567/100000)⟩, ⟨367, true, (20153/125000)⟩, ⟨149, true, (49467/500000)⟩, ⟨129, true, (19731/200000)⟩, ⟨346, true, (15173/125000)⟩, ⟨123, true, (7741/40000)⟩, ⟨478, true, (6291/20000)⟩, ⟨135, true, (360873/500000)⟩, ⟨134, true, (701063/1000000)⟩, ⟨249, true, (702381/1000000)⟩, ⟨124, true, (701063/1000000)⟩, ⟨479, true, (197329/1000000)⟩, ⟨126, false, (24669/40000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨24, false, (20735150790141/31375000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (328797/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 20, 22, 23, 25, 26, 28, 29, 30, 31, 33, 35, 37, 39, 44, 45, 46, 47, 54, 65, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [38, 33, 58, 4, 32, 25], ⟨127, true, (115099/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [38, 2, 59, 19, 67, 16, 63], ⟨17, true, (127267/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [36, 50, 5, 1, 63, 55, 54], ⟨457, true, (25691/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [37, 51, 6, 2, 34, 27, 11], ⟨479, true, (40289/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [38, 52, 7, 3, 17, 53, 11], ⟨579, true, (77693/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [41, 26, 16, 31, 72, 21, 71], ⟨26, true, (6431/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [42, 28, 60, 18, 63, 41], ⟨357, false, (7809/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [42, 13, 18, 62, 72, 17], ⟨36, true, (299813/1000000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (299813/1000000)⟩, ⟨357, false, (7809/12500)⟩, ⟨26, true, (6431/31250)⟩, ⟨579, true, (77693/500000)⟩, ⟨479, true, (40289/200000)⟩, ⟨457, true, (25691/200000)⟩, ⟨17, true, (127267/1000000)⟩, ⟨127, true, (115099/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [43, 14, 19, 63, 22, 35], ⟨236, true, (74697/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 14, 32, 64, 65, 60, 37], ⟨468, true, (125981/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 58, 33, 64, 40, 31], ⟨147, true, (72963/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [20, 59, 34, 65, 40, 17], ⟨157, true, (40107/250000)⟩⟩, ⟨.polynomial 37, [14, 60], ⟨124, true, (87833/125000)⟩⟩, ⟨.polynomial 38, [15, 30], ⟨249, true, (44359/62500)⟩⟩, ⟨.polynomial 39, [16, 62], ⟨134, true, (87833/125000)⟩⟩, ⟨.polynomial 40, [20, 63], ⟨135, true, (36841/50000)⟩⟩]
def state15 : List Endpoint := [⟨135, true, (36841/50000)⟩, ⟨134, true, (87833/125000)⟩, ⟨249, true, (44359/62500)⟩, ⟨124, true, (87833/125000)⟩, ⟨157, true, (40107/250000)⟩, ⟨147, true, (72963/500000)⟩, ⟨468, true, (125981/1000000)⟩, ⟨236, true, (74697/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [10, 80, 76], ⟨24, true, (24487/62500)⟩⟩, ⟨.polynomial 42, [36, 15, 6], ⟨14, true, (41427/100000)⟩⟩, ⟨.polynomial 55, [81, 16, 6], ⟨15, true, (76139/200000)⟩⟩, ⟨.polynomial 44, [10, 78, 74], ⟨235, true, (167697/500000)⟩⟩, ⟨.polynomial 45, [22, 10, 66], ⟨478, true, (64359/200000)⟩⟩, ⟨.polynomial 4, [8, 79, 25, 46, 59], ⟨127, true, (115269/1000000)⟩⟩, ⟨.polynomial 46, [89, 6, 32, 2, 65], ⟨123, true, (6873/31250)⟩⟩, ⟨.polynomial 47, [3, 34, 0, 78, 58], ⟨236, true, (78101/500000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (78101/500000)⟩, ⟨123, true, (6873/31250)⟩, ⟨127, true, (115269/1000000)⟩, ⟨478, true, (64359/200000)⟩, ⟨235, true, (167697/500000)⟩, ⟨15, true, (76139/200000)⟩, ⟨14, true, (41427/100000)⟩, ⟨24, true, (24487/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨236, true, (78101/500000)⟩, ⟨123, true, (6873/31250)⟩, ⟨127, true, (115269/1000000)⟩, ⟨478, true, (64359/200000)⟩, ⟨15, true, (76139/200000)⟩, ⟨14, true, (41427/100000)⟩, ⟨24, true, (24487/62500)⟩, ⟨135, true, (36841/50000)⟩, ⟨134, true, (87833/125000)⟩, ⟨249, true, (44359/62500)⟩, ⟨124, true, (87833/125000)⟩, ⟨36, true, (299813/1000000)⟩, ⟨579, true, (77693/500000)⟩, ⟨479, true, (40289/200000)⟩, ⟨457, true, (25691/200000)⟩, ⟨17, true, (127267/1000000)⟩, ⟨269, false, (610379/1000000)⟩, ⟨467, true, (51407/500000)⟩, ⟨267, true, (149751/1000000)⟩, ⟨567, true, (13697/100000)⟩, ⟨156, true, (45559/200000)⟩, ⟨136, false, (34403/62500)⟩, ⟨13, true, (74091/200000)⟩, ⟨136, true, (43403/125000)⟩, ⟨56, true, (179583/1000000)⟩, ⟨146, true, (20331/125000)⟩, ⟨149, true, (49467/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨24, false, (20735150790141/31375000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (328797/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 16, 19, 20, 21, 22, 24, 26, 27, 29, 30, 33, 34, 35, 44, 45, 48, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 6, [49, 23, 8, 47, 27], ⟨346, true, (61741/500000)⟩⟩, ⟨.polynomial 56, [7, 46, 6, 54, 32], ⟨45, true, (93537/500000)⟩⟩, ⟨.polynomial 8, [60, 28, 56, 12, 36], ⟨129, true, (99003/1000000)⟩⟩, ⟨.polynomial 11, [10, 43, 49, 23, 24], ⟨157, true, (81487/500000)⟩⟩, ⟨.polynomial 13, [13, 45, 1, 46, 33], ⟨149, true, (49943/500000)⟩⟩, ⟨.polynomial 15, [28, 60, 45, 62, 51, 29, 38], ⟨367, true, (33379/200000)⟩⟩, ⟨.polynomial 48, [31, 56, 46, 15, 23, 3, 22], ⟨147, true, (149597/1000000)⟩⟩, ⟨.polynomial 49, [13, 30, 59, 29, 63, 8, 35], ⟨26, true, (217851/1000000)⟩⟩]
def state17 : List Endpoint := [⟨26, true, (217851/1000000)⟩, ⟨147, true, (149597/1000000)⟩, ⟨367, true, (33379/200000)⟩, ⟨149, true, (49943/500000)⟩, ⟨157, true, (81487/500000)⟩, ⟨129, true, (99003/1000000)⟩, ⟨45, true, (93537/500000)⟩, ⟨346, true, (61741/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 50, [6, 31, 52, 30, 64, 15, 36], ⟨56, true, (47899/250000)⟩⟩, ⟨.polynomial 51, [7, 55, 23, 31, 64, 17, 36], ⟨47, true, (148697/1000000)⟩⟩, ⟨.polynomial 57, [1, 56, 29, 32, 65, 33, 37], ⟨67, true, (57531/500000)⟩⟩, ⟨.polynomial 58, [18, 67, 15, 10, 33, 55, 46], ⟨146, true, (171119/1000000)⟩⟩, ⟨.polynomial 19, [18, 8, 22, 67, 70, 26, 46], ⟨257, true, (187447/1000000)⟩⟩, ⟨.polynomial 22, [8, 31, 10, 30, 22, 53, 44], ⟨679, true, (51993/500000)⟩⟩, ⟨.polynomial 53, [20, 53, 19, 64, 72, 27, 45], ⟨79, true, (106901/1000000)⟩⟩, ⟨.polynomial 24, [7, 71, 67], ⟨24, true, (403851/1000000)⟩⟩]
def state18 : List Endpoint := [⟨24, true, (403851/1000000)⟩, ⟨79, true, (106901/1000000)⟩, ⟨679, true, (51993/500000)⟩, ⟨257, true, (187447/1000000)⟩, ⟨146, true, (171119/1000000)⟩, ⟨67, true, (57531/500000)⟩, ⟨47, true, (148697/1000000)⟩, ⟨56, true, (47899/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 26, [6, 1, 29], ⟨49, true, (457043/1000000)⟩⟩, ⟨.polynomial 27, [72, 32, 13], ⟨15, true, (383241/1000000)⟩⟩, ⟨.polynomial 54, [73, 3, 30], ⟨59, true, (355287/1000000)⟩⟩, ⟨.polynomial 59, [34, 8, 59], ⟨16, true, (335329/1000000)⟩⟩, ⟨.polynomial 28, [20, 71, 67], ⟨235, true, (171101/500000)⟩⟩, ⟨.polynomial 60, [52, 73, 9], ⟨126, false, (76547/125000)⟩⟩, ⟨.polynomial 29, [9, 72, 34], ⟨259, true, (435833/1000000)⟩⟩, ⟨.polynomial 30, [25, 41, 63], ⟨126, true, (17901/50000)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (17901/50000)⟩, ⟨259, true, (435833/1000000)⟩, ⟨126, false, (76547/125000)⟩, ⟨235, true, (171101/500000)⟩, ⟨16, true, (335329/1000000)⟩, ⟨59, true, (355287/1000000)⟩, ⟨15, true, (383241/1000000)⟩, ⟨49, true, (457043/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 61, [51, 70, 20], ⟨357, false, (620521/1000000)⟩⟩, ⟨.polynomial 32, [72, 19, 44], ⟨357, true, (79373/200000)⟩⟩, ⟨.polynomial 33, [72, 20, 66], ⟨136, true, (70579/200000)⟩⟩, ⟨.polynomial 36, [9], ⟨13, true, (383241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [65, 80, 84, 20, 0, 29, 56], ⟨136, false, (136233/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [66, 81, 85, 21, 12, 38], ⟨469, true, (164191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [67, 82, 86, 22, 11, 7, 72], ⟨569, true, (178153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [67, 30, 87, 42, 13, 38, 76], ⟨156, true, (232057/1000000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (232057/1000000)⟩, ⟨569, true, (178153/1000000)⟩, ⟨469, true, (164191/1000000)⟩, ⟨136, false, (136233/250000)⟩, ⟨13, true, (383241/1000000)⟩, ⟨136, true, (70579/200000)⟩, ⟨357, true, (79373/200000)⟩, ⟨357, false, (620521/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [68, 31, 88, 43, 87, 6, 46], ⟨567, true, (140373/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [66, 29, 48, 88, 17, 86, 43], ⟨247, true, (369529/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [67, 30, 49, 89, 26, 85, 10], ⟨267, true, (80587/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [68, 31, 50, 90, 91, 79, 23], ⟨467, true, (104007/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [67, 24, 12, 88, 66, 33], ⟨269, false, (601871/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [67, 50, 87, 3, 47, 34], ⟨127, true, (23259/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [68, 51, 88, 4, 68], ⟨479, false, (206983/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [17, 79, 4, 1, 92, 84, 83], ⟨457, true, (32319/250000)⟩⟩]
def state21 : List Endpoint := [⟨457, true, (32319/250000)⟩, ⟨479, false, (206983/500000)⟩, ⟨127, true, (23259/200000)⟩, ⟨269, false, (601871/1000000)⟩, ⟨467, true, (104007/1000000)⟩, ⟨267, true, (80587/500000)⟩, ⟨247, true, (369529/1000000)⟩, ⟨567, true, (140373/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨457, true, (32319/250000)⟩, ⟨479, false, (206983/500000)⟩, ⟨127, true, (23259/200000)⟩, ⟨269, false, (601871/1000000)⟩, ⟨467, true, (104007/1000000)⟩, ⟨267, true, (80587/500000)⟩, ⟨247, true, (369529/1000000)⟩, ⟨567, true, (140373/1000000)⟩, ⟨156, true, (232057/1000000)⟩, ⟨569, true, (178153/1000000)⟩, ⟨469, true, (164191/1000000)⟩, ⟨136, false, (136233/250000)⟩, ⟨13, true, (383241/1000000)⟩, ⟨136, true, (70579/200000)⟩, ⟨357, false, (620521/1000000)⟩, ⟨259, true, (435833/1000000)⟩, ⟨126, false, (76547/125000)⟩, ⟨235, true, (171101/500000)⟩, ⟨16, true, (335329/1000000)⟩, ⟨24, true, (403851/1000000)⟩, ⟨679, true, (51993/500000)⟩, ⟨146, true, (171119/1000000)⟩, ⟨47, true, (148697/1000000)⟩, ⟨56, true, (47899/250000)⟩, ⟨147, true, (149597/1000000)⟩, ⟨367, true, (33379/200000)⟩, ⟨149, true, (49943/500000)⟩, ⟨346, true, (61741/500000)⟩, ⟨123, true, (6873/31250)⟩, ⟨478, true, (64359/200000)⟩, ⟨135, true, (36841/50000)⟩, ⟨249, true, (44359/62500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨24, false, (20735150790141/31375000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (328797/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 24, 26, 28, 30, 31, 33, 34, 35, 39, 41, 43, 47, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [16, 45, 5, 2, 31, 26, 10], ⟨479, true, (40943/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [17, 46, 6, 3, 16, 47, 10], ⟨579, true, (40309/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 22, 57, 7, 65, 20, 61], ⟨17, true, (32611/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [36, 24, 16, 30, 67, 22, 66], ⟨26, true, (43631/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [36, 12, 17, 56, 66, 16], ⟨36, true, (19089/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [37, 13, 18, 57, 22, 33], ⟨236, true, (161113/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [20, 13, 31, 58, 59, 54, 35], ⟨468, true, (12729/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 52, 32, 58, 37, 15], ⟨157, true, (165351/1000000)⟩⟩]
def state22 : List Endpoint := [⟨157, true, (165351/1000000)⟩, ⟨468, true, (12729/100000)⟩, ⟨236, true, (161113/1000000)⟩, ⟨36, true, (19089/62500)⟩, ⟨26, true, (43631/200000)⟩, ⟨17, true, (32611/250000)⟩, ⟨579, true, (40309/250000)⟩, ⟨479, true, (40943/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 37, [12, 53], ⟨124, true, (703857/1000000)⟩⟩, ⟨.polynomial 38, [13, 29], ⟨249, true, (714843/1000000)⟩⟩, ⟨.polynomial 39, [14, 55], ⟨134, true, (703857/1000000)⟩⟩, ⟨.polynomial 40, [18, 56], ⟨135, true, (740223/1000000)⟩⟩, ⟨.polynomial 41, [8, 73, 69], ⟨24, true, (80831/200000)⟩⟩, ⟨.polynomial 42, [35, 10, 37], ⟨14, true, (214369/500000)⟩⟩, ⟨.polynomial 55, [74, 11, 6], ⟨15, true, (77759/200000)⟩⟩, ⟨.polynomial 44, [9, 71, 67], ⟨235, true, (347113/1000000)⟩⟩]
def state23 : List Endpoint := [⟨235, true, (347113/1000000)⟩, ⟨15, true, (77759/200000)⟩, ⟨14, true, (214369/500000)⟩, ⟨24, true, (80831/200000)⟩, ⟨135, true, (740223/1000000)⟩, ⟨134, true, (703857/1000000)⟩, ⟨249, true, (714843/1000000)⟩, ⟨124, true, (703857/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 45, [20, 9, 59], ⟨478, true, (324297/1000000)⟩⟩, ⟨.polynomial 46, [81, 5, 29, 1, 57], ⟨123, true, (230313/1000000)⟩⟩, ⟨.polynomial 47, [2, 31, 0, 70, 50], ⟨236, true, (5131/31250)⟩⟩, ⟨.polynomial 6, [73, 32, 8, 71, 51], ⟨346, true, (15551/125000)⟩⟩, ⟨.polynomial 56, [7, 70, 6, 78, 56], ⟨45, true, (96711/500000)⟩⟩, ⟨.polynomial 8, [84, 47, 80, 12, 60], ⟨129, true, (24817/250000)⟩⟩, ⟨.polynomial 11, [10, 67, 73, 30, 33], ⟨157, true, (41483/250000)⟩⟩, ⟨.polynomial 62, [29, 67, 78, 47, 24], ⟨127, true, (7289/62500)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (7289/62500)⟩, ⟨157, true, (41483/250000)⟩, ⟨129, true, (24817/250000)⟩, ⟨45, true, (96711/500000)⟩, ⟨346, true, (15551/125000)⟩, ⟨236, true, (5131/31250)⟩, ⟨123, true, (230313/1000000)⟩, ⟨478, true, (324297/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 13, [14, 70, 2, 71, 58], ⟨149, true, (100549/1000000)⟩⟩, ⟨.polynomial 15, [38, 85, 70, 87, 76, 48, 63], ⟨367, true, (169387/1000000)⟩⟩, ⟨.polynomial 48, [47, 81, 71, 16, 30, 4, 29], ⟨147, true, (154051/1000000)⟩⟩, ⟨.polynomial 49, [14, 40, 84, 39, 88, 9, 60], ⟨26, true, (113911/500000)⟩⟩, ⟨.polynomial 50, [7, 41, 77, 40, 89, 16, 61], ⟨56, true, (4927/25000)⟩⟩, ⟨.polynomial 51, [8, 80, 29, 41, 89, 18, 61], ⟨47, true, (15173/100000)⟩⟩, ⟨.polynomial 57, [1, 81, 37, 42, 90, 43, 62], ⟨67, true, (119731/1000000)⟩⟩, ⟨.polynomial 58, [19, 92, 16, 11, 43, 80, 71], ⟨146, true, (174389/1000000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (174389/1000000)⟩, ⟨67, true, (119731/1000000)⟩, ⟨47, true, (15173/100000)⟩, ⟨56, true, (4927/25000)⟩, ⟨26, true, (113911/500000)⟩, ⟨147, true, (154051/1000000)⟩, ⟨367, true, (169387/1000000)⟩, ⟨149, true, (100549/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨146, true, (174389/1000000)⟩, ⟨67, true, (119731/1000000)⟩, ⟨47, true, (15173/100000)⟩, ⟨56, true, (4927/25000)⟩, ⟨26, true, (113911/500000)⟩, ⟨147, true, (154051/1000000)⟩, ⟨367, true, (169387/1000000)⟩, ⟨149, true, (100549/1000000)⟩, ⟨127, true, (7289/62500)⟩, ⟨157, true, (41483/250000)⟩, ⟨129, true, (24817/250000)⟩, ⟨346, true, (15551/125000)⟩, ⟨236, true, (5131/31250)⟩, ⟨123, true, (230313/1000000)⟩, ⟨478, true, (324297/1000000)⟩, ⟨14, true, (214369/500000)⟩, ⟨24, true, (80831/200000)⟩, ⟨135, true, (740223/1000000)⟩, ⟨249, true, (714843/1000000)⟩, ⟨124, true, (703857/1000000)⟩, ⟨36, true, (19089/62500)⟩, ⟨17, true, (32611/250000)⟩, ⟨579, true, (40309/250000)⟩, ⟨479, true, (40943/200000)⟩, ⟨457, true, (32319/250000)⟩, ⟨467, true, (104007/1000000)⟩, ⟨267, true, (80587/500000)⟩, ⟨567, true, (140373/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨24, false, (20735150790141/31375000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (328797/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 20, 22, 23, 27, 29, 30, 31, 32, 36, 37, 39, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 19, [16, 9, 19, 56, 59, 24, 35], ⟨257, true, (4799/25000)⟩⟩, ⟨.polynomial 22, [8, 27, 11, 26, 19, 42, 33], ⟨679, true, (26529/250000)⟩⟩, ⟨.polynomial 53, [18, 42, 17, 53, 61, 25, 34], ⟨79, true, (55047/500000)⟩⟩, ⟨.polynomial 24, [7, 60, 56], ⟨24, true, (206911/500000)⟩⟩, ⟨.polynomial 26, [6, 1, 27], ⟨49, true, (466539/1000000)⟩⟩, ⟨.polynomial 27, [61, 26, 14], ⟨15, true, (6084/15625)⟩⟩, ⟨.polynomial 54, [62, 3, 28], ⟨59, true, (36433/100000)⟩⟩, ⟨.polynomial 59, [28, 8, 48], ⟨16, true, (13727/40000)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (13727/40000)⟩, ⟨59, true, (36433/100000)⟩, ⟨15, true, (6084/15625)⟩, ⟨49, true, (466539/1000000)⟩, ⟨24, true, (206911/500000)⟩, ⟨79, true, (55047/500000)⟩, ⟨679, true, (26529/250000)⟩, ⟨257, true, (4799/25000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 28, [20, 60, 56], ⟨235, true, (21887/62500)⟩⟩, ⟨.polynomial 60, [41, 62, 9], ⟨126, false, (304553/500000)⟩⟩, ⟨.polynomial 29, [9, 61, 32], ⟨259, true, (111549/250000)⟩⟩, ⟨.polynomial 30, [19, 37, 52], ⟨126, true, (185399/500000)⟩⟩, ⟨.polynomial 63, [41, 59, 17], ⟨347, false, (157361/250000)⟩⟩, ⟨.polynomial 31, [24, 19, 38], ⟨347, true, (198901/500000)⟩⟩, ⟨.polynomial 32, [62, 20, 41], ⟨357, true, (10069/25000)⟩⟩, ⟨.polynomial 33, [62, 21, 56], ⟨136, true, (355387/1000000)⟩⟩]
def state27 : List Endpoint := [⟨136, true, (355387/1000000)⟩, ⟨357, true, (10069/25000)⟩, ⟨347, true, (198901/500000)⟩, ⟨347, false, (157361/250000)⟩, ⟨126, true, (185399/500000)⟩, ⟨259, true, (111549/250000)⟩, ⟨126, false, (304553/500000)⟩, ⟨235, true, (21887/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 36, [10], ⟨13, true, (6084/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [55, 70, 74, 21, 0, 30, 46], ⟨136, false, (542609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [56, 71, 75, 22, 13, 36], ⟨469, true, (33249/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [57, 72, 76, 23, 12, 8, 62], ⟨569, true, (45221/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 31, 77, 40, 76, 5, 44], ⟨567, true, (141589/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [55, 30, 42, 77, 25, 73, 9], ⟨267, true, (166041/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 31, 43, 78, 79, 67, 22], ⟨467, true, (26117/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [56, 45, 20, 79, 19, 77, 41], ⟨247, true, (46669/125000)⟩⟩]
def state28 : List Endpoint := [⟨247, true, (46669/125000)⟩, ⟨467, true, (26117/250000)⟩, ⟨267, true, (166041/1000000)⟩, ⟨567, true, (141589/1000000)⟩, ⟨569, true, (45221/250000)⟩, ⟨469, true, (33249/200000)⟩, ⟨136, false, (542609/1000000)⟩, ⟨13, true, (6084/15625)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [56, 24, 12, 77, 55, 34], ⟨269, false, (598573/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [56, 48, 76, 1, 44, 35], ⟨127, true, (58483/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [57, 49, 77, 2, 57], ⟨479, false, (410143/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [17, 68, 5, 1, 81, 73, 72], ⟨457, true, (64857/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [18, 69, 6, 2, 46, 35, 9], ⟨479, true, (51739/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [19, 70, 7, 3, 18, 71, 9], ⟨579, true, (163803/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 28, 81, 8, 89, 22, 85], ⟨17, true, (131869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [60, 36, 78, 17, 81, 59], ⟨357, false, (616339/1000000)⟩⟩]
def state29 : List Endpoint := [⟨357, false, (616339/1000000)⟩, ⟨17, true, (131869/1000000)⟩, ⟨579, true, (163803/1000000)⟩, ⟨479, true, (51739/250000)⟩, ⟨457, true, (64857/500000)⟩, ⟨479, false, (410143/1000000)⟩, ⟨127, true, (58483/500000)⟩, ⟨269, false, (598573/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [19, 9, 38, 43, 49, 78, 41], ⟨156, true, (234247/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [61, 0, 17, 81, 91, 16], ⟨36, true, (61589/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [62, 1, 18, 82, 25, 47], ⟨236, true, (166427/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 14, 41, 83, 84, 79, 49], ⟨468, true, (1279/10000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 77, 42, 83, 53, 3], ⟨157, true, (83509/500000)⟩⟩, ⟨.polynomial 37, [14, 78], ⟨124, true, (352159/500000)⟩⟩, ⟨.polynomial 38, [15, 36], ⟨249, true, (358717/500000)⟩⟩, ⟨.polynomial 39, [16, 80], ⟨134, true, (352159/500000)⟩⟩]
def state30 : List Endpoint := [⟨134, true, (352159/500000)⟩, ⟨249, true, (358717/500000)⟩, ⟨124, true, (352159/500000)⟩, ⟨157, true, (83509/500000)⟩, ⟨468, true, (1279/10000)⟩, ⟨236, true, (166427/1000000)⟩, ⟨36, true, (61589/200000)⟩, ⟨156, true, (234247/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨134, true, (352159/500000)⟩, ⟨249, true, (358717/500000)⟩, ⟨124, true, (352159/500000)⟩, ⟨157, true, (83509/500000)⟩, ⟨468, true, (1279/10000)⟩, ⟨236, true, (166427/1000000)⟩, ⟨36, true, (61589/200000)⟩, ⟨156, true, (234247/1000000)⟩, ⟨17, true, (131869/1000000)⟩, ⟨579, true, (163803/1000000)⟩, ⟨479, true, (51739/250000)⟩, ⟨457, true, (64857/500000)⟩, ⟨479, false, (410143/1000000)⟩, ⟨269, false, (598573/1000000)⟩, ⟨247, true, (46669/125000)⟩, ⟨467, true, (26117/250000)⟩, ⟨267, true, (166041/1000000)⟩, ⟨567, true, (141589/1000000)⟩, ⟨136, false, (542609/1000000)⟩, ⟨13, true, (6084/15625)⟩, ⟨136, true, (355387/1000000)⟩, ⟨24, true, (206911/500000)⟩, ⟨146, true, (174389/1000000)⟩, ⟨47, true, (15173/100000)⟩, ⟨56, true, (4927/25000)⟩, ⟨147, true, (154051/1000000)⟩, ⟨149, true, (100549/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨24, false, (20735150790141/31375000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (328797/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 24, 36, 40, 42, 43, 45, 47, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 40, [17, 40], ⟨135, true, (741439/1000000)⟩⟩, ⟨.polynomial 42, [24, 9, 26], ⟨14, true, (8753/20000)⟩⟩, ⟨.polynomial 55, [57, 10, 5], ⟨15, true, (391887/1000000)⟩⟩, ⟨.polynomial 44, [8, 54, 50], ⟨235, true, (352427/1000000)⟩⟩, ⟨.polynomial 45, [19, 8, 42], ⟨478, true, (40671/125000)⟩⟩, ⟨.polynomial 46, [64, 4, 24, 1, 40], ⟨123, true, (235233/1000000)⟩⟩, ⟨.polynomial 47, [2, 26, 0, 53, 33], ⟨236, true, (33571/200000)⟩⟩, ⟨.polynomial 6, [56, 27, 7, 54, 34], ⟨346, true, (15601/125000)⟩⟩]
def state31 : List Endpoint := [⟨346, true, (15601/125000)⟩, ⟨236, true, (33571/200000)⟩, ⟨123, true, (235233/1000000)⟩, ⟨478, true, (40671/125000)⟩, ⟨235, true, (352427/1000000)⟩, ⟨15, true, (391887/1000000)⟩, ⟨14, true, (8753/20000)⟩, ⟨135, true, (741439/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 56, [29, 53, 6, 61, 39], ⟨45, true, (197621/1000000)⟩⟩, ⟨.polynomial 8, [67, 35, 63, 11, 43], ⟨129, true, (99407/1000000)⟩⟩, ⟨.polynomial 11, [9, 50, 56, 17, 28], ⟨157, true, (83613/500000)⟩⟩, ⟨.polynomial 62, [25, 50, 61, 36, 23], ⟨127, true, (29897/250000)⟩⟩, ⟨.polynomial 13, [13, 53, 2, 54, 41], ⟨149, true, (50443/500000)⟩⟩, ⟨.polynomial 15, [33, 68, 53, 70, 59, 37, 46], ⟨367, true, (170511/1000000)⟩⟩, ⟨.polynomial 48, [36, 64, 54, 15, 29, 4, 27], ⟨147, true, (155911/1000000)⟩⟩, ⟨.polynomial 49, [36, 35, 67, 34, 71, 9, 43], ⟨26, true, (234063/1000000)⟩⟩]
def state32 : List Endpoint := [⟨26, true, (234063/1000000)⟩, ⟨147, true, (155911/1000000)⟩, ⟨367, true, (170511/1000000)⟩, ⟨149, true, (50443/500000)⟩, ⟨127, true, (29897/250000)⟩, ⟨157, true, (83613/500000)⟩, ⟨129, true, (99407/1000000)⟩, ⟨45, true, (197621/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 50, [7, 36, 60, 35, 72, 15, 44], ⟨56, true, (12507/62500)⟩⟩, ⟨.polynomial 51, [8, 63, 28, 36, 72, 17, 44], ⟨47, true, (38331/250000)⟩⟩, ⟨.polynomial 57, [1, 64, 35, 37, 73, 38, 45], ⟨67, true, (1523/12500)⟩⟩, ⟨.polynomial 58, [18, 75, 16, 11, 38, 63, 54], ⟨146, true, (175787/1000000)⟩⟩, ⟨.polynomial 19, [41, 9, 22, 75, 78, 31, 54], ⟨257, true, (6091/31250)⟩⟩, ⟨.polynomial 22, [8, 37, 11, 36, 22, 61, 52], ⟨679, true, (53541/500000)⟩⟩, ⟨.polynomial 53, [43, 61, 20, 72, 80, 32, 53], ⟨79, true, (7019/62500)⟩⟩, ⟨.polynomial 24, [7, 79, 75], ⟨24, true, (420063/1000000)⟩⟩]
def state33 : List Endpoint := [⟨24, true, (420063/1000000)⟩, ⟨79, true, (7019/62500)⟩, ⟨679, true, (53541/500000)⟩, ⟨257, true, (6091/31250)⟩, ⟨146, true, (175787/1000000)⟩, ⟨67, true, (1523/12500)⟩, ⟨47, true, (38331/250000)⟩, ⟨56, true, (12507/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 26, [6, 1, 34], ⟨49, true, (59073/125000)⟩⟩, ⟨.polynomial 27, [80, 33, 14], ⟨15, true, (78419/200000)⟩⟩, ⟨.polynomial 54, [81, 3, 35], ⟨59, true, (369107/1000000)⟩⟩, ⟨.polynomial 59, [35, 8, 67], ⟨16, true, (346709/1000000)⟩⟩, ⟨.polynomial 28, [21, 79, 75], ⟨235, true, (70771/200000)⟩⟩, ⟨.polynomial 60, [60, 81, 9], ⟨126, false, (151927/250000)⟩⟩, ⟨.polynomial 29, [9, 80, 39], ⟨259, true, (90343/200000)⟩⟩, ⟨.polynomial 30, [19, 47, 71], ⟨126, true, (378629/1000000)⟩⟩]
def state34 : List Endpoint := [⟨126, true, (378629/1000000)⟩, ⟨259, true, (90343/200000)⟩, ⟨126, false, (151927/250000)⟩, ⟨235, true, (70771/200000)⟩, ⟨16, true, (346709/1000000)⟩, ⟨59, true, (369107/1000000)⟩, ⟨15, true, (78419/200000)⟩, ⟨49, true, (59073/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 63, [60, 78, 17], ⟨347, false, (9806/15625)⟩⟩, ⟨.polynomial 31, [25, 19, 48], ⟨347, true, (399787/1000000)⟩⟩, ⟨.polynomial 32, [81, 20, 51], ⟨357, true, (4051/10000)⟩⟩, ⟨.polynomial 33, [81, 21, 75], ⟨136, true, (356511/1000000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (78419/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 89, 93, 21, 0, 31, 65], ⟨136, false, (270767/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [75, 90, 94, 22, 13, 39], ⟨469, true, (8373/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [76, 91, 95, 23, 12, 8, 81], ⟨569, true, (45583/250000)⟩⟩]
def state35 : List Endpoint := [⟨569, true, (45583/250000)⟩, ⟨469, true, (8373/50000)⟩, ⟨136, false, (270767/500000)⟩, ⟨13, true, (78419/200000)⟩, ⟨136, true, (356511/1000000)⟩, ⟨357, true, (4051/10000)⟩, ⟨347, true, (399787/1000000)⟩, ⟨347, false, (9806/15625)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [76, 32, 96, 46, 95, 5, 51], ⟨567, true, (142129/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 30, 49, 96, 25, 92, 9], ⟨267, true, (16899/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [75, 31, 50, 97, 98, 86, 22], ⟨467, true, (20933/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [75, 52, 20, 98, 19, 96, 44], ⟨247, true, (37579/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [75, 24, 12, 96, 74, 34], ⟨269, false, (14929/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [75, 55, 95, 1, 75], ⟨479, false, (81541/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 86, 4, 34, 99, 91, 90], ⟨457, true, (129947/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 87, 5, 35, 48, 34, 8], ⟨479, true, (208339/1000000)⟩⟩]
def state36 : List Endpoint := [⟨479, true, (208339/1000000)⟩, ⟨457, true, (129947/1000000)⟩, ⟨479, false, (81541/200000)⟩, ⟨269, false, (14929/25000)⟩, ⟨247, true, (37579/100000)⟩, ⟨467, true, (20933/200000)⟩, ⟨267, true, (16899/100000)⟩, ⟨567, true, (142129/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨479, true, (208339/1000000)⟩, ⟨457, true, (129947/1000000)⟩, ⟨479, false, (81541/200000)⟩, ⟨269, false, (14929/25000)⟩, ⟨247, true, (37579/100000)⟩, ⟨467, true, (20933/200000)⟩, ⟨267, true, (16899/100000)⟩, ⟨567, true, (142129/1000000)⟩, ⟨569, true, (45583/250000)⟩, ⟨136, false, (270767/500000)⟩, ⟨13, true, (78419/200000)⟩, ⟨136, true, (356511/1000000)⟩, ⟨347, true, (399787/1000000)⟩, ⟨347, false, (9806/15625)⟩, ⟨259, true, (90343/200000)⟩, ⟨126, false, (151927/250000)⟩, ⟨235, true, (70771/200000)⟩, ⟨16, true, (346709/1000000)⟩, ⟨24, true, (420063/1000000)⟩, ⟨679, true, (53541/500000)⟩, ⟨146, true, (175787/1000000)⟩, ⟨47, true, (38331/250000)⟩, ⟨56, true, (12507/62500)⟩, ⟨147, true, (155911/1000000)⟩, ⟨367, true, (170511/1000000)⟩, ⟨149, true, (50443/500000)⟩, ⟨127, true, (29897/250000)⟩, ⟨157, true, (83613/500000)⟩, ⟨346, true, (15601/125000)⟩, ⟨123, true, (235233/1000000)⟩, ⟨478, true, (40671/125000)⟩, ⟨135, true, (741439/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨24, false, (20735150790141/31375000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (328797/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 18, 19, 20, 24, 26, 28, 30, 31, 33, 34, 35, 36, 37, 40, 42, 43, 47, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [15, 45, 6, 26, 14, 46, 8], ⟨579, true, (82737/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 20, 56, 7, 64, 18, 60], ⟨17, true, (132511/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [35, 25, 53, 14, 56, 34], ⟨357, false, (614479/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [16, 8, 27, 31, 34, 53, 30], ⟨156, true, (29407/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [36, 0, 15, 56, 66, 14], ⟨36, true, (309077/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [37, 1, 16, 57, 21, 34], ⟨236, true, (21111/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 13, 30, 58, 59, 54, 36], ⟨468, true, (16021/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 52, 31, 58, 38, 3], ⟨157, true, (41933/250000)⟩⟩]
def state37 : List Endpoint := [⟨157, true, (41933/250000)⟩, ⟨468, true, (16021/125000)⟩, ⟨236, true, (21111/125000)⟩, ⟨36, true, (309077/1000000)⟩, ⟨156, true, (29407/125000)⟩, ⟨357, false, (614479/1000000)⟩, ⟨17, true, (132511/1000000)⟩, ⟨579, true, (82737/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [13, 53], ⟨124, true, (140903/200000)⟩⟩, ⟨.polynomial 38, [14, 28], ⟨249, true, (718597/1000000)⟩⟩, ⟨.polynomial 39, [15, 55], ⟨134, true, (140903/200000)⟩⟩, ⟨.polynomial 40, [18, 56], ⟨135, true, (741979/1000000)⟩⟩, ⟨.polynomial 42, [33, 10, 35], ⟨14, true, (220873/500000)⟩⟩, ⟨.polynomial 55, [73, 11, 5], ⟨15, true, (393243/1000000)⟩⟩, ⟨.polynomial 44, [8, 70, 66], ⟨235, true, (44361/125000)⟩⟩, ⟨.polynomial 45, [20, 8, 58], ⟨478, true, (325833/1000000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (325833/1000000)⟩, ⟨235, true, (44361/125000)⟩, ⟨15, true, (393243/1000000)⟩, ⟨14, true, (220873/500000)⟩, ⟨135, true, (741979/1000000)⟩, ⟨134, true, (140903/200000)⟩, ⟨249, true, (718597/1000000)⟩, ⟨124, true, (140903/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 46, [80, 4, 26, 1, 56], ⟨123, true, (59371/250000)⟩⟩, ⟨.polynomial 47, [2, 28, 0, 69, 49], ⟨236, true, (169547/1000000)⟩⟩, ⟨.polynomial 6, [72, 29, 7, 70, 50], ⟨346, true, (124987/1000000)⟩⟩, ⟨.polynomial 56, [37, 69, 6, 77, 55], ⟨45, true, (49951/250000)⟩⟩, ⟨.polynomial 8, [83, 45, 79, 11, 59], ⟨129, true, (99473/1000000)⟩⟩, ⟨.polynomial 11, [9, 66, 72, 17, 30], ⟨157, true, (10489/62500)⟩⟩, ⟨.polynomial 62, [26, 66, 77, 45, 24], ⟨127, true, (30321/250000)⟩⟩, ⟨.polynomial 13, [13, 69, 2, 70, 57], ⟨149, true, (50519/500000)⟩⟩]
def state39 : List Endpoint := [⟨149, true, (50519/500000)⟩, ⟨127, true, (30321/250000)⟩, ⟨157, true, (10489/62500)⟩, ⟨129, true, (99473/1000000)⟩, ⟨45, true, (49951/250000)⟩, ⟨346, true, (124987/1000000)⟩, ⟨236, true, (169547/1000000)⟩, ⟨123, true, (59371/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 15, [35, 84, 69, 86, 75, 46, 62], ⟨367, true, (21387/125000)⟩⟩, ⟨.polynomial 48, [45, 80, 70, 15, 30, 4, 28], ⟨147, true, (156723/1000000)⟩⟩, ⟨.polynomial 49, [44, 37, 83, 36, 87, 9, 59], ⟨26, true, (11883/50000)⟩⟩, ⟨.polynomial 50, [7, 38, 76, 37, 88, 15, 60], ⟨56, true, (126/625)⟩⟩, ⟨.polynomial 51, [8, 79, 29, 38, 88, 17, 60], ⟨47, true, (154083/1000000)⟩⟩, ⟨.polynomial 57, [1, 80, 36, 39, 89, 40, 61], ⟨67, true, (61399/500000)⟩⟩, ⟨.polynomial 58, [18, 91, 16, 11, 40, 79, 70], ⟨146, true, (88203/500000)⟩⟩, ⟨.polynomial 19, [49, 9, 22, 91, 94, 32, 70], ⟨257, true, (39337/200000)⟩⟩]
def state40 : List Endpoint := [⟨257, true, (39337/200000)⟩, ⟨146, true, (88203/500000)⟩, ⟨67, true, (61399/500000)⟩, ⟨47, true, (154083/1000000)⟩, ⟨56, true, (126/625)⟩, ⟨26, true, (11883/50000)⟩, ⟨147, true, (156723/1000000)⟩, ⟨367, true, (21387/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨257, true, (39337/200000)⟩, ⟨146, true, (88203/500000)⟩, ⟨67, true, (61399/500000)⟩, ⟨47, true, (154083/1000000)⟩, ⟨56, true, (126/625)⟩, ⟨26, true, (11883/50000)⟩, ⟨147, true, (156723/1000000)⟩, ⟨367, true, (21387/125000)⟩, ⟨149, true, (50519/500000)⟩, ⟨127, true, (30321/250000)⟩, ⟨157, true, (10489/62500)⟩, ⟨129, true, (99473/1000000)⟩, ⟨346, true, (124987/1000000)⟩, ⟨236, true, (169547/1000000)⟩, ⟨123, true, (59371/250000)⟩, ⟨478, true, (325833/1000000)⟩, ⟨14, true, (220873/500000)⟩, ⟨135, true, (741979/1000000)⟩, ⟨249, true, (718597/1000000)⟩, ⟨36, true, (309077/1000000)⟩, ⟨17, true, (132511/1000000)⟩, ⟨579, true, (82737/500000)⟩, ⟨479, true, (208339/1000000)⟩, ⟨457, true, (129947/1000000)⟩, ⟨467, true, (20933/200000)⟩, ⟨267, true, (16899/100000)⟩, ⟨567, true, (142129/1000000)⟩, ⟨24, true, (420063/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨24, false, (20735150790141/31375000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (328797/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 22, 27, 30, 31, 32, 33, 37, 38, 39, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 22, [8, 25, 11, 24, 18, 41, 32], ⟨679, true, (21521/200000)⟩⟩, ⟨.polynomial 53, [28, 41, 17, 52, 60, 23, 33], ⟨79, true, (113547/1000000)⟩⟩, ⟨.polynomial 24, [7, 59, 55], ⟨24, true, (21183/50000)⟩⟩, ⟨.polynomial 26, [6, 1, 25], ⟨49, true, (475969/1000000)⟩⟩, ⟨.polynomial 27, [60, 24, 14], ⟨15, true, (78667/200000)⟩⟩, ⟨.polynomial 54, [61, 3, 26], ⟨59, true, (372021/1000000)⟩⟩, ⟨.polynomial 59, [26, 8, 47], ⟨16, true, (348309/1000000)⟩⟩, ⟨.polynomial 28, [20, 59, 55], ⟨235, true, (355547/1000000)⟩⟩]
def state41 : List Endpoint := [⟨235, true, (355547/1000000)⟩, ⟨16, true, (348309/1000000)⟩, ⟨59, true, (372021/1000000)⟩, ⟨15, true, (78667/200000)⟩, ⟨49, true, (475969/1000000)⟩, ⟨24, true, (21183/50000)⟩, ⟨79, true, (113547/1000000)⟩, ⟨679, true, (21521/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 60, [40, 61, 9], ⟨126, false, (607089/1000000)⟩⟩, ⟨.polynomial 29, [9, 60, 30], ⟨259, true, (455159/1000000)⟩⟩, ⟨.polynomial 30, [19, 35, 51], ⟨126, true, (191637/500000)⟩⟩, ⟨.polynomial 63, [40, 58, 17], ⟨347, false, (156693/250000)⟩⟩, ⟨.polynomial 31, [24, 19, 36], ⟨347, true, (100187/250000)⟩⟩, ⟨.polynomial 32, [61, 20, 39], ⟨357, true, (16249/40000)⟩⟩, ⟨.polynomial 33, [61, 21, 55], ⟨136, true, (44637/125000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (78667/200000)⟩⟩]
def state42 : List Endpoint := [⟨13, true, (78667/200000)⟩, ⟨136, true, (44637/125000)⟩, ⟨357, true, (16249/40000)⟩, ⟨347, true, (100187/250000)⟩, ⟨347, false, (156693/250000)⟩, ⟨126, true, (191637/500000)⟩, ⟨259, true, (455159/1000000)⟩, ⟨126, false, (607089/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [54, 69, 73, 21, 12, 34], ⟨469, true, (1681/10000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [55, 70, 74, 22, 11, 7, 60], ⟨569, true, (183227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [55, 30, 75, 37, 74, 4, 41], ⟨567, true, (28479/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [55, 67, 23, 38, 3, 47], ⟨136, false, (1688/3125)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [54, 30, 40, 76, 25, 72, 9], ⟨267, true, (170687/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [55, 31, 41, 77, 78, 66, 22], ⟨467, true, (6547/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [55, 43, 20, 78, 19, 76, 40], ⟨247, true, (377213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [55, 24, 12, 76, 54, 34], ⟨269, false, (298267/500000)⟩⟩]
def state43 : List Endpoint := [⟨269, false, (298267/500000)⟩, ⟨247, true, (377213/1000000)⟩, ⟨467, true, (6547/62500)⟩, ⟨267, true, (170687/1000000)⟩, ⟨136, false, (1688/3125)⟩, ⟨567, true, (28479/200000)⟩, ⟨569, true, (183227/1000000)⟩, ⟨469, true, (1681/10000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [55, 46, 75, 1, 55], ⟨479, false, (203141/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 66, 4, 34, 79, 71, 70], ⟨457, true, (13007/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 67, 5, 35, 44, 34, 9], ⟨479, true, (209039/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 68, 6, 36, 17, 69, 9], ⟨579, true, (20813/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 27, 79, 7, 87, 21, 83], ⟨17, true, (66401/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [58, 35, 76, 16, 79, 57], ⟨357, false, (613667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [18, 8, 37, 42, 47, 76, 40], ⟨156, true, (58927/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [59, 0, 16, 79, 89, 15], ⟨36, true, (309647/1000000)⟩⟩]
def state44 : List Endpoint := [⟨36, true, (309647/1000000)⟩, ⟨156, true, (58927/250000)⟩, ⟨357, false, (613667/1000000)⟩, ⟨17, true, (66401/500000)⟩, ⟨579, true, (20813/125000)⟩, ⟨479, true, (209039/1000000)⟩, ⟨457, true, (13007/100000)⟩, ⟨479, false, (203141/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨36, true, (309647/1000000)⟩, ⟨156, true, (58927/250000)⟩, ⟨357, false, (613667/1000000)⟩, ⟨17, true, (66401/500000)⟩, ⟨579, true, (20813/125000)⟩, ⟨479, true, (209039/1000000)⟩, ⟨457, true, (13007/100000)⟩, ⟨479, false, (203141/500000)⟩, ⟨269, false, (298267/500000)⟩, ⟨247, true, (377213/1000000)⟩, ⟨467, true, (6547/62500)⟩, ⟨267, true, (170687/1000000)⟩, ⟨136, false, (1688/3125)⟩, ⟨567, true, (28479/200000)⟩, ⟨13, true, (78667/200000)⟩, ⟨136, true, (44637/125000)⟩, ⟨235, true, (355547/1000000)⟩, ⟨24, true, (21183/50000)⟩, ⟨679, true, (21521/200000)⟩, ⟨146, true, (88203/500000)⟩, ⟨47, true, (154083/1000000)⟩, ⟨56, true, (126/625)⟩, ⟨147, true, (156723/1000000)⟩, ⟨367, true, (21387/125000)⟩, ⟨149, true, (50519/500000)⟩, ⟨123, true, (59371/250000)⟩, ⟨478, true, (325833/1000000)⟩, ⟨135, true, (741979/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨24, false, (20735150790141/31375000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (328797/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 24, 29, 31, 33, 35, 36, 38, 39, 40, 46, 47, 49, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [28, 1, 15, 48, 16, 25], ⟨236, true, (42513/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 14, 24, 49, 50, 45, 27], ⟨468, true, (25657/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 43, 25, 49, 29, 3], ⟨157, true, (168329/1000000)⟩⟩, ⟨.polynomial 37, [13, 44], ⟨124, true, (352301/500000)⟩⟩, ⟨.polynomial 38, [14, 22], ⟨249, true, (719207/1000000)⟩⟩, ⟨.polynomial 39, [15, 46], ⟨134, true, (352301/500000)⟩⟩, ⟨.polynomial 40, [19, 47], ⟨135, true, (148449/200000)⟩⟩, ⟨.polynomial 42, [27, 10, 29], ⟨14, true, (55451/125000)⟩⟩]
def state45 : List Endpoint := [⟨14, true, (55451/125000)⟩, ⟨135, true, (148449/200000)⟩, ⟨134, true, (352301/500000)⟩, ⟨249, true, (719207/1000000)⟩, ⟨124, true, (352301/500000)⟩, ⟨157, true, (168329/1000000)⟩, ⟨468, true, (25657/200000)⟩, ⟨236, true, (42513/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 55, [64, 11, 5], ⟨15, true, (394131/1000000)⟩⟩, ⟨.polynomial 44, [8, 61, 57], ⟨235, true, (89013/250000)⟩⟩, ⟨.polynomial 45, [20, 8, 49], ⟨478, true, (326037/1000000)⟩⟩, ⟨.polynomial 46, [71, 4, 25, 1, 47], ⟨123, true, (238537/1000000)⟩⟩, ⟨.polynomial 47, [2, 27, 0, 60, 40], ⟨236, true, (17037/100000)⟩⟩, ⟨.polynomial 6, [63, 28, 7, 61, 41], ⟨346, true, (125079/1000000)⟩⟩, ⟨.polynomial 56, [31, 60, 6, 68, 46], ⟨45, true, (25113/125000)⟩⟩, ⟨.polynomial 8, [74, 39, 70, 11, 50], ⟨129, true, (49751/500000)⟩⟩]
def state46 : List Endpoint := [⟨129, true, (49751/500000)⟩, ⟨45, true, (25113/125000)⟩, ⟨346, true, (125079/1000000)⟩, ⟨236, true, (17037/100000)⟩, ⟨123, true, (238537/1000000)⟩, ⟨478, true, (326037/1000000)⟩, ⟨235, true, (89013/250000)⟩, ⟨15, true, (394131/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 11, [9, 57, 63, 17, 28], ⟨157, true, (1347/8000)⟩⟩, ⟨.polynomial 62, [26, 57, 68, 39, 24], ⟨127, true, (6111/50000)⟩⟩, ⟨.polynomial 13, [13, 60, 2, 61, 48], ⟨149, true, (101117/1000000)⟩⟩, ⟨.polynomial 15, [34, 75, 60, 77, 66, 40, 53], ⟨367, true, (171389/1000000)⟩⟩, ⟨.polynomial 48, [39, 71, 61, 15, 30, 4, 28], ⟨147, true, (157099/1000000)⟩⟩, ⟨.polynomial 49, [38, 36, 74, 35, 78, 9, 50], ⟨26, true, (239649/1000000)⟩⟩, ⟨.polynomial 50, [7, 37, 67, 36, 79, 15, 51], ⟨56, true, (202341/1000000)⟩⟩, ⟨.polynomial 51, [8, 70, 29, 37, 79, 17, 51], ⟨47, true, (9653/62500)⟩⟩]
def state47 : List Endpoint := [⟨47, true, (9653/62500)⟩, ⟨56, true, (202341/1000000)⟩, ⟨26, true, (239649/1000000)⟩, ⟨147, true, (157099/1000000)⟩, ⟨367, true, (171389/1000000)⟩, ⟨149, true, (101117/1000000)⟩, ⟨127, true, (6111/50000)⟩, ⟨157, true, (1347/8000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 57, [1, 71, 37, 38, 80, 39, 52], ⟨67, true, (123259/1000000)⟩⟩, ⟨.polynomial 58, [18, 82, 16, 11, 39, 70, 61], ⟨146, true, (88367/500000)⟩⟩, ⟨.polynomial 19, [43, 9, 22, 82, 85, 32, 61], ⟨257, true, (98911/500000)⟩⟩, ⟨.polynomial 22, [8, 38, 11, 37, 22, 68, 59], ⟨679, true, (53947/500000)⟩⟩, ⟨.polynomial 53, [45, 68, 20, 79, 87, 33, 60], ⟨79, true, (114201/1000000)⟩⟩, ⟨.polynomial 24, [7, 86, 82], ⟨24, true, (425649/1000000)⟩⟩, ⟨.polynomial 26, [6, 1, 35], ⟨49, true, (59711/125000)⟩⟩, ⟨.polynomial 27, [87, 34, 14], ⟨15, true, (394177/1000000)⟩⟩]
def state48 : List Endpoint := [⟨15, true, (394177/1000000)⟩, ⟨49, true, (59711/125000)⟩, ⟨24, true, (425649/1000000)⟩, ⟨79, true, (114201/1000000)⟩, ⟨679, true, (53947/500000)⟩, ⟨257, true, (98911/500000)⟩, ⟨146, true, (88367/500000)⟩, ⟨67, true, (123259/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 54, [88, 3, 36], ⟨59, true, (74741/200000)⟩⟩, ⟨.polynomial 59, [36, 8, 74], ⟨16, true, (349061/1000000)⟩⟩, ⟨.polynomial 28, [21, 86, 82], ⟨235, true, (35637/100000)⟩⟩, ⟨.polynomial 60, [67, 88, 9], ⟨126, false, (606761/1000000)⟩⟩, ⟨.polynomial 29, [9, 87, 40], ⟨259, true, (228663/500000)⟩⟩, ⟨.polynomial 30, [19, 48, 78], ⟨126, true, (385907/1000000)⟩⟩, ⟨.polynomial 63, [67, 85, 17], ⟨347, false, (156599/250000)⟩⟩, ⟨.polynomial 31, [25, 19, 49], ⟨347, true, (20061/50000)⟩⟩]
def state49 : List Endpoint := [⟨347, true, (20061/50000)⟩, ⟨347, false, (156599/250000)⟩, ⟨126, true, (385907/1000000)⟩, ⟨259, true, (228663/500000)⟩, ⟨126, false, (606761/1000000)⟩, ⟨235, true, (35637/100000)⟩, ⟨16, true, (349061/1000000)⟩, ⟨59, true, (74741/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨347, true, (20061/50000)⟩, ⟨347, false, (156599/250000)⟩, ⟨126, true, (385907/1000000)⟩, ⟨259, true, (228663/500000)⟩, ⟨126, false, (606761/1000000)⟩, ⟨235, true, (35637/100000)⟩, ⟨16, true, (349061/1000000)⟩, ⟨59, true, (74741/200000)⟩, ⟨15, true, (394177/1000000)⟩, ⟨49, true, (59711/125000)⟩, ⟨24, true, (425649/1000000)⟩, ⟨79, true, (114201/1000000)⟩, ⟨679, true, (53947/500000)⟩, ⟨146, true, (88367/500000)⟩, ⟨47, true, (9653/62500)⟩, ⟨56, true, (202341/1000000)⟩, ⟨26, true, (239649/1000000)⟩, ⟨147, true, (157099/1000000)⟩, ⟨367, true, (171389/1000000)⟩, ⟨149, true, (101117/1000000)⟩, ⟨127, true, (6111/50000)⟩, ⟨157, true, (1347/8000)⟩, ⟨129, true, (49751/500000)⟩, ⟨346, true, (125079/1000000)⟩, ⟨123, true, (238537/1000000)⟩, ⟨478, true, (326037/1000000)⟩, ⟨135, true, (148449/200000)⟩, ⟨249, true, (719207/1000000)⟩, ⟨36, true, (309647/1000000)⟩, ⟨17, true, (66401/500000)⟩, ⟨579, true, (20813/125000)⟩, ⟨479, true, (209039/1000000)⟩, ⟨457, true, (13007/100000)⟩, ⟨567, true, (28479/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨24, false, (20735150790141/31375000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (328797/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 33, 35, 40, 43, 44, 45, 46, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 32, [54, 18, 33], ⟨357, true, (6356/15625)⟩⟩, ⟨.polynomial 33, [54, 19, 48], ⟨136, true, (357389/1000000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (394177/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [47, 62, 66, 19, 12, 30], ⟨469, true, (42107/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [48, 63, 67, 20, 11, 7, 53], ⟨569, true, (183769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [48, 28, 68, 33, 67, 4, 37], ⟨567, true, (142531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [48, 60, 21, 34, 3, 40], ⟨136, false, (53933/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [47, 28, 36, 69, 23, 65, 9], ⟨267, true, (85843/500000)⟩⟩]
def state50 : List Endpoint := [⟨267, true, (85843/500000)⟩, ⟨136, false, (53933/100000)⟩, ⟨567, true, (142531/1000000)⟩, ⟨569, true, (183769/1000000)⟩, ⟨469, true, (42107/250000)⟩, ⟨13, true, (394177/1000000)⟩, ⟨136, true, (357389/1000000)⟩, ⟨357, true, (6356/15625)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 29, 37, 70, 71, 59, 21], ⟨467, true, (104799/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [48, 39, 20, 71, 19, 69, 36], ⟨247, true, (378027/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [48, 23, 12, 69, 47, 32], ⟨269, false, (596203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [48, 42, 68, 1, 48], ⟨479, false, (101367/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 59, 4, 32, 72, 64, 63], ⟨457, true, (6507/50000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 60, 5, 33, 40, 32, 9], ⟨479, true, (209411/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 61, 6, 34, 17, 62, 9], ⟨579, true, (41781/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 27, 72, 7, 80, 21, 76], ⟨17, true, (66471/500000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (66471/500000)⟩, ⟨579, true, (41781/250000)⟩, ⟨479, true, (209411/1000000)⟩, ⟨457, true, (6507/50000)⟩, ⟨479, false, (101367/250000)⟩, ⟨269, false, (596203/1000000)⟩, ⟨247, true, (378027/1000000)⟩, ⟨467, true, (104799/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [51, 33, 69, 16, 72, 50], ⟨357, false, (613291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [18, 8, 35, 40, 43, 69, 38], ⟨156, true, (235983/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [52, 0, 16, 72, 82, 15], ⟨36, true, (77489/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [53, 1, 17, 73, 24, 43], ⟨236, true, (170619/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 14, 38, 74, 75, 70, 45], ⟨468, true, (128337/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 68, 39, 74, 47, 3], ⟨157, true, (168681/1000000)⟩⟩, ⟨.polynomial 37, [13, 69], ⟨124, true, (704649/1000000)⟩⟩, ⟨.polynomial 38, [14, 35], ⟨249, true, (719543/1000000)⟩⟩]
def state52 : List Endpoint := [⟨249, true, (719543/1000000)⟩, ⟨124, true, (704649/1000000)⟩, ⟨157, true, (168681/1000000)⟩, ⟨468, true, (128337/1000000)⟩, ⟨236, true, (170619/1000000)⟩, ⟨36, true, (77489/250000)⟩, ⟨156, true, (235983/1000000)⟩, ⟨357, false, (613291/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨249, true, (719543/1000000)⟩, ⟨124, true, (704649/1000000)⟩, ⟨157, true, (168681/1000000)⟩, ⟨468, true, (128337/1000000)⟩, ⟨236, true, (170619/1000000)⟩, ⟨36, true, (77489/250000)⟩, ⟨156, true, (235983/1000000)⟩, ⟨17, true, (66471/500000)⟩, ⟨579, true, (41781/250000)⟩, ⟨479, true, (209411/1000000)⟩, ⟨457, true, (6507/50000)⟩, ⟨479, false, (101367/250000)⟩, ⟨269, false, (596203/1000000)⟩, ⟨247, true, (378027/1000000)⟩, ⟨467, true, (104799/1000000)⟩, ⟨267, true, (85843/500000)⟩, ⟨136, false, (53933/100000)⟩, ⟨567, true, (142531/1000000)⟩, ⟨13, true, (394177/1000000)⟩, ⟨136, true, (357389/1000000)⟩, ⟨24, true, (425649/1000000)⟩, ⟨146, true, (88367/500000)⟩, ⟨47, true, (9653/62500)⟩, ⟨56, true, (202341/1000000)⟩, ⟨147, true, (157099/1000000)⟩, ⟨149, true, (101117/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (328797/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 34, 37, 38, 39, 41, 43, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 39, [14, 38], ⟨134, true, (704649/1000000)⟩⟩, ⟨.polynomial 40, [18, 39], ⟨135, true, (742381/1000000)⟩⟩, ⟨.polynomial 42, [24, 9, 26], ⟨14, true, (444489/1000000)⟩⟩, ⟨.polynomial 55, [56, 10, 5], ⟨15, true, (394623/1000000)⟩⟩, ⟨.polynomial 44, [8, 53, 49], ⟨235, true, (356619/1000000)⟩⟩, ⟨.polynomial 45, [19, 8, 41], ⟨478, true, (40767/125000)⟩⟩, ⟨.polynomial 46, [63, 4, 24, 1, 40], ⟨123, true, (59787/250000)⟩⟩, ⟨.polynomial 47, [2, 26, 0, 52, 33], ⟨236, true, (34157/200000)⟩⟩]
def state53 : List Endpoint := [⟨236, true, (34157/200000)⟩, ⟨123, true, (59787/250000)⟩, ⟨478, true, (40767/125000)⟩, ⟨235, true, (356619/1000000)⟩, ⟨15, true, (394623/1000000)⟩, ⟨14, true, (444489/1000000)⟩, ⟨135, true, (742381/1000000)⟩, ⟨134, true, (704649/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 6, [55, 27, 7, 53, 34], ⟨346, true, (1001/8000)⟩⟩, ⟨.polynomial 56, [29, 52, 6, 60, 39], ⟨45, true, (25183/125000)⟩⟩, ⟨.polynomial 8, [66, 35, 62, 11, 43], ⟨129, true, (49759/500000)⟩⟩, ⟨.polynomial 11, [9, 49, 55, 17, 27], ⟨157, true, (33741/200000)⟩⟩, ⟨.polynomial 62, [25, 49, 60, 36, 23], ⟨127, true, (61369/500000)⟩⟩, ⟨.polynomial 13, [13, 52, 2, 53, 41], ⟨149, true, (2529/25000)⟩⟩, ⟨.polynomial 15, [33, 67, 52, 69, 58, 37, 46], ⟨367, true, (85767/500000)⟩⟩, ⟨.polynomial 48, [36, 63, 53, 15, 29, 4, 27], ⟨147, true, (1573/10000)⟩⟩]
def state54 : List Endpoint := [⟨147, true, (1573/10000)⟩, ⟨367, true, (85767/500000)⟩, ⟨149, true, (2529/25000)⟩, ⟨127, true, (61369/500000)⟩, ⟨157, true, (33741/200000)⟩, ⟨129, true, (49759/500000)⟩, ⟨45, true, (25183/125000)⟩, ⟨346, true, (1001/8000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 49, [36, 35, 66, 34, 70, 9, 43], ⟨26, true, (60189/250000)⟩⟩, ⟨.polynomial 50, [7, 36, 59, 35, 71, 15, 44], ⟨56, true, (10137/50000)⟩⟩, ⟨.polynomial 51, [8, 62, 28, 36, 71, 17, 44], ⟨47, true, (154669/1000000)⟩⟩, ⟨.polynomial 57, [1, 63, 36, 37, 72, 38, 45], ⟨67, true, (123531/1000000)⟩⟩, ⟨.polynomial 58, [18, 74, 16, 11, 38, 62, 54], ⟨146, true, (5529/31250)⟩⟩, ⟨.polynomial 22, [7, 36, 10, 35, 21, 59, 51], ⟨679, true, (5403/50000)⟩⟩, ⟨.polynomial 53, [42, 59, 19, 70, 78, 31, 52], ⟨79, true, (22909/200000)⟩⟩, ⟨.polynomial 24, [6, 77, 73], ⟨24, true, (106689/250000)⟩⟩]
def state55 : List Endpoint := [⟨24, true, (106689/250000)⟩, ⟨79, true, (22909/200000)⟩, ⟨679, true, (5403/50000)⟩, ⟨146, true, (5529/31250)⟩, ⟨67, true, (123531/1000000)⟩, ⟨47, true, (154669/1000000)⟩, ⟨56, true, (10137/50000)⟩, ⟨26, true, (60189/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 27, [77, 31, 12], ⟨15, true, (394647/1000000)⟩⟩, ⟨.polynomial 59, [32, 5, 63], ⟨16, true, (349473/1000000)⟩⟩, ⟨.polynomial 28, [18, 75, 71], ⟨235, true, (71357/200000)⟩⟩, ⟨.polynomial 60, [57, 77, 6], ⟨126, false, (606567/1000000)⟩⟩, ⟨.polynomial 30, [15, 43, 66], ⟨126, true, (12107/31250)⟩⟩, ⟨.polynomial 63, [56, 73, 13], ⟨347, false, (125239/200000)⟩⟩, ⟨.polynomial 31, [21, 15, 44], ⟨347, true, (200729/500000)⟩⟩, ⟨.polynomial 32, [76, 16, 48], ⟨357, true, (81413/200000)⟩⟩]
def state56 : List Endpoint := [⟨357, true, (81413/200000)⟩, ⟨347, true, (200729/500000)⟩, ⟨347, false, (125239/200000)⟩, ⟨126, true, (12107/31250)⟩, ⟨126, false, (606567/1000000)⟩, ⟨235, true, (71357/200000)⟩, ⟨16, true, (349473/1000000)⟩, ⟨15, true, (394647/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 33, [76, 17, 70], ⟨136, true, (178767/500000)⟩⟩, ⟨.polynomial 36, [8], ⟨13, true, (394647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [69, 25, 88, 39, 87, 2, 44], ⟨567, true, (142603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [69, 80, 17, 40, 1, 61], ⟨136, false, (538881/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 24, 43, 89, 19, 85, 7], ⟨267, true, (5383/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 25, 44, 90, 91, 79, 16], ⟨467, true, (52413/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 46, 15, 91, 14, 89, 38], ⟨247, true, (94623/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [69, 18, 10, 89, 68, 28], ⟨269, false, (596007/1000000)⟩⟩]
def state57 : List Endpoint := [⟨269, false, (596007/1000000)⟩, ⟨247, true, (94623/250000)⟩, ⟨467, true, (52413/500000)⟩, ⟨267, true, (5383/31250)⟩, ⟨136, false, (538881/1000000)⟩, ⟨567, true, (142603/1000000)⟩, ⟨13, true, (394647/1000000)⟩, ⟨136, true, (178767/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨269, false, (596007/1000000)⟩, ⟨247, true, (94623/250000)⟩, ⟨467, true, (52413/500000)⟩, ⟨267, true, (5383/31250)⟩, ⟨136, false, (538881/1000000)⟩, ⟨567, true, (142603/1000000)⟩, ⟨13, true, (394647/1000000)⟩, ⟨136, true, (178767/500000)⟩, ⟨347, true, (200729/500000)⟩, ⟨347, false, (125239/200000)⟩, ⟨126, false, (606567/1000000)⟩, ⟨235, true, (71357/200000)⟩, ⟨16, true, (349473/1000000)⟩, ⟨24, true, (106689/250000)⟩, ⟨679, true, (5403/50000)⟩, ⟨146, true, (5529/31250)⟩, ⟨47, true, (154669/1000000)⟩, ⟨56, true, (10137/50000)⟩, ⟨147, true, (1573/10000)⟩, ⟨367, true, (85767/500000)⟩, ⟨149, true, (2529/25000)⟩, ⟨127, true, (61369/500000)⟩, ⟨157, true, (33741/200000)⟩, ⟨346, true, (1001/8000)⟩, ⟨123, true, (59787/250000)⟩, ⟨478, true, (40767/125000)⟩, ⟨135, true, (742381/1000000)⟩, ⟨479, true, (209411/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (328797/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 16, 18, 19, 21, 22, 24, 25, 26, 27, 28, 31, 33, 34, 38, 49, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [31, 27, 49, 1, 31], ⟨479, false, (405003/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [11, 40, 4, 22, 53, 45, 44], ⟨457, true, (130181/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [2, 16, 51, 5, 59, 14, 55], ⟨17, true, (133019/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [32, 21, 48, 11, 51, 31], ⟨357, false, (61309/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [13, 6, 23, 27, 30, 48, 26], ⟨156, true, (118069/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [33, 0, 12, 51, 61, 11], ⟨36, true, (62023/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [34, 1, 13, 52, 17, 30], ⟨236, true, (5341/31250)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 12, 26, 53, 54, 49, 32], ⟨468, true, (32091/250000)⟩⟩]
def state58 : List Endpoint := [⟨468, true, (32091/250000)⟩, ⟨236, true, (5341/31250)⟩, ⟨36, true, (62023/200000)⟩, ⟨156, true, (118069/500000)⟩, ⟨357, false, (61309/100000)⟩, ⟨17, true, (133019/1000000)⟩, ⟨457, true, (130181/1000000)⟩, ⟨479, false, (405003/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 47, 27, 53, 34, 3], ⟨157, true, (21109/125000)⟩⟩, ⟨.polynomial 37, [11, 48], ⟨124, true, (176169/250000)⟩⟩, ⟨.polynomial 38, [12, 24], ⟨249, true, (89967/125000)⟩⟩, ⟨.polynomial 39, [13, 50], ⟨134, true, (176169/250000)⟩⟩, ⟨.polynomial 40, [17, 51], ⟨135, true, (742453/1000000)⟩⟩, ⟨.polynomial 42, [29, 10, 31], ⟨14, true, (111247/250000)⟩⟩, ⟨.polynomial 55, [68, 11, 5], ⟨15, true, (394891/1000000)⟩⟩, ⟨.polynomial 44, [8, 65, 61], ⟨235, true, (22307/62500)⟩⟩]
def state59 : List Endpoint := [⟨235, true, (22307/62500)⟩, ⟨15, true, (394891/1000000)⟩, ⟨14, true, (111247/250000)⟩, ⟨135, true, (742453/1000000)⟩, ⟨134, true, (176169/250000)⟩, ⟨249, true, (89967/125000)⟩, ⟨124, true, (176169/250000)⟩, ⟨157, true, (21109/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 45, [18, 8, 53], ⟨478, true, (32619/100000)⟩⟩, ⟨.polynomial 46, [75, 4, 23, 1, 52], ⟨123, true, (239479/1000000)⟩⟩, ⟨.polynomial 47, [2, 25, 0, 64, 46], ⟨236, true, (170999/1000000)⟩⟩, ⟨.polynomial 6, [67, 26, 7, 65, 47], ⟨346, true, (125149/1000000)⟩⟩, ⟨.polynomial 56, [33, 64, 6, 72, 52], ⟨45, true, (201779/1000000)⟩⟩, ⟨.polynomial 8, [78, 41, 74, 11, 55], ⟨129, true, (99527/1000000)⟩⟩, ⟨.polynomial 11, [9, 61, 67, 17, 26], ⟨157, true, (33777/200000)⟩⟩, ⟨.polynomial 62, [24, 61, 72, 41, 22], ⟨127, true, (15379/125000)⟩⟩]
def state60 : List Endpoint := [⟨127, true, (15379/125000)⟩, ⟨157, true, (33777/200000)⟩, ⟨129, true, (99527/1000000)⟩, ⟨45, true, (201779/1000000)⟩, ⟨346, true, (125149/1000000)⟩, ⟨236, true, (170999/1000000)⟩, ⟨123, true, (239479/1000000)⟩, ⟨478, true, (32619/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 13, [13, 64, 2, 65, 54], ⟨149, true, (20237/200000)⟩⟩, ⟨.polynomial 15, [32, 79, 64, 81, 70, 42, 58], ⟨367, true, (171611/1000000)⟩⟩, ⟨.polynomial 48, [41, 75, 65, 15, 28, 4, 26], ⟨147, true, (78709/500000)⟩⟩, ⟨.polynomial 49, [40, 34, 78, 33, 82, 9, 56], ⟨26, true, (241363/1000000)⟩⟩, ⟨.polynomial 50, [7, 35, 71, 34, 83, 15, 57], ⟨56, true, (202959/1000000)⟩⟩, ⟨.polynomial 57, [0, 74, 34, 35, 83, 36, 57], ⟨67, true, (61839/500000)⟩⟩, ⟨.polynomial 58, [17, 85, 15, 10, 36, 73, 65], ⟨146, true, (35407/200000)⟩⟩, ⟨.polynomial 22, [6, 34, 9, 33, 20, 70, 63], ⟨679, true, (27039/250000)⟩⟩]
def state61 : List Endpoint := [⟨679, true, (27039/250000)⟩, ⟨146, true, (35407/200000)⟩, ⟨67, true, (61839/500000)⟩, ⟨56, true, (202959/1000000)⟩, ⟨26, true, (241363/1000000)⟩, ⟨147, true, (78709/500000)⟩, ⟨367, true, (171611/1000000)⟩, ⟨149, true, (20237/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨679, true, (27039/250000)⟩, ⟨146, true, (35407/200000)⟩, ⟨67, true, (61839/500000)⟩, ⟨56, true, (202959/1000000)⟩, ⟨26, true, (241363/1000000)⟩, ⟨147, true, (78709/500000)⟩, ⟨367, true, (171611/1000000)⟩, ⟨149, true, (20237/200000)⟩, ⟨127, true, (15379/125000)⟩, ⟨157, true, (33777/200000)⟩, ⟨129, true, (99527/1000000)⟩, ⟨346, true, (125149/1000000)⟩, ⟨236, true, (170999/1000000)⟩, ⟨123, true, (239479/1000000)⟩, ⟨478, true, (32619/100000)⟩, ⟨135, true, (742453/1000000)⟩, ⟨36, true, (62023/200000)⟩, ⟨17, true, (133019/1000000)⟩, ⟨457, true, (130181/1000000)⟩, ⟨467, true, (52413/500000)⟩, ⟨267, true, (5383/31250)⟩, ⟨567, true, (142603/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25859072601/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (328797/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 19, 26, 29, 30, 34, 35, 37, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 27, [46, 17, 9], ⟨15, true, (49363/125000)⟩⟩, ⟨.polynomial 59, [18, 3, 33], ⟨16, true, (349697/1000000)⟩⟩, ⟨.polynomial 28, [14, 45, 41], ⟨235, true, (356999/1000000)⟩⟩, ⟨.polynomial 30, [11, 23, 35], ⟨126, true, (6067/15625)⟩⟩, ⟨.polynomial 63, [27, 42, 9], ⟨347, false, (626077/1000000)⟩⟩, ⟨.polynomial 31, [16, 11, 24], ⟨347, true, (200793/500000)⟩⟩, ⟨.polynomial 32, [45, 12, 27], ⟨357, true, (203607/500000)⟩⟩, ⟨.polynomial 33, [45, 13, 39], ⟨136, true, (357611/1000000)⟩⟩]
def state62 : List Endpoint := [⟨136, true, (357611/1000000)⟩, ⟨357, true, (203607/500000)⟩, ⟨347, true, (200793/500000)⟩, ⟨347, false, (626077/1000000)⟩, ⟨126, true, (6067/15625)⟩, ⟨235, true, (356999/1000000)⟩, ⟨16, true, (349697/1000000)⟩, ⟨15, true, (49363/125000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 36, [7], ⟨13, true, (49363/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [39, 20, 56, 25, 55, 2, 27], ⟨567, true, (71321/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [39, 49, 13, 26, 1, 32], ⟨136, false, (269317/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [38, 20, 28, 57, 15, 54, 7], ⟨267, true, (86287/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 21, 29, 58, 59, 48, 13], ⟨467, true, (104841/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [39, 14, 9, 57, 38, 23], ⟨269, false, (595899/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [0, 14, 56, 2, 63, 12, 59], ⟨17, true, (133061/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [38, 20, 53, 9, 56, 37], ⟨357, false, (153243/250000)⟩⟩]
def state63 : List Endpoint := [⟨357, false, (153243/250000)⟩, ⟨17, true, (133061/1000000)⟩, ⟨269, false, (595899/1000000)⟩, ⟨467, true, (104841/1000000)⟩, ⟨267, true, (86287/500000)⟩, ⟨136, false, (269317/500000)⟩, ⟨567, true, (71321/500000)⟩, ⟨13, true, (49363/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [11, 3, 22, 27, 31, 53, 25], ⟨156, true, (3691/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [39, 0, 9, 56, 14, 30], ⟨236, true, (34213/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 8, 24, 57, 58, 53, 32], ⟨468, true, (128379/1000000)⟩⟩, ⟨.polynomial 37, [6, 51], ⟨124, true, (704691/1000000)⟩⟩, ⟨.polynomial 38, [7, 20], ⟨249, true, (719847/1000000)⟩⟩, ⟨.polynomial 39, [8, 53], ⟨134, true, (704691/1000000)⟩⟩, ⟨.polynomial 40, [12, 54], ⟨135, true, (185623/250000)⟩⟩, ⟨.polynomial 44, [5, 66, 62], ⟨235, true, (71413/200000)⟩⟩]
def state64 : List Endpoint := [⟨235, true, (71413/200000)⟩, ⟨135, true, (185623/250000)⟩, ⟨134, true, (704691/1000000)⟩, ⟨249, true, (719847/1000000)⟩, ⟨124, true, (704691/1000000)⟩, ⟨468, true, (128379/1000000)⟩, ⟨236, true, (34213/200000)⟩, ⟨156, true, (3691/15625)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨235, true, (71413/200000)⟩, ⟨135, true, (185623/250000)⟩, ⟨134, true, (704691/1000000)⟩, ⟨249, true, (719847/1000000)⟩, ⟨124, true, (704691/1000000)⟩, ⟨468, true, (128379/1000000)⟩, ⟨156, true, (3691/15625)⟩, ⟨17, true, (133061/1000000)⟩, ⟨467, true, (104841/1000000)⟩, ⟨267, true, (86287/500000)⟩, ⟨136, false, (269317/500000)⟩, ⟨567, true, (71321/500000)⟩, ⟨13, true, (49363/125000)⟩, ⟨136, true, (357611/1000000)⟩, ⟨56, true, (202959/1000000)⟩, ⟨149, true, (20237/200000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (328797/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 15, 16, 27, 31, 46, 48, 50, 51, 52, 53, 55, 56, 57, 58, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 45, [8, 5, 22], ⟨478, true, (16311/50000)⟩⟩, ⟨.polynomial 46, [37, 2, 13, 1, 22], ⟨123, true, (239657/1000000)⟩⟩, ⟨.polynomial 47, [2, 15, 0, 29, 18], ⟨236, true, (171111/1000000)⟩⟩, ⟨.polynomial 8, [38, 18, 34, 7, 23], ⟨129, true, (24883/250000)⟩⟩, ⟨.polynomial 11, [5, 27, 30, 10, 14], ⟨157, true, (21123/125000)⟩⟩, ⟨.polynomial 13, [8, 29, 1, 30, 22], ⟨149, true, (101199/1000000)⟩⟩, ⟨.polynomial 15, [19, 38, 29, 40, 32, 20, 25], ⟨367, true, (171653/1000000)⟩⟩, ⟨.polynomial 22, [1, 16, 3, 15, 10, 30, 25], ⟨679, true, (108209/1000000)⟩⟩]
def state65 : List Endpoint := [⟨679, true, (108209/1000000)⟩, ⟨367, true, (171653/1000000)⟩, ⟨149, true, (101199/1000000)⟩, ⟨157, true, (21123/125000)⟩, ⟨129, true, (24883/250000)⟩, ⟨236, true, (171111/1000000)⟩, ⟨123, true, (239657/1000000)⟩, ⟨478, true, (16311/50000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 27, [40, 15, 3], ⟨15, true, (79009/200000)⟩⟩, ⟨.polynomial 28, [6, 39, 36], ⟨235, true, (357111/1000000)⟩⟩, ⟨.polynomial 64, [19, 39, 2], ⟨269, true, (373783/1000000)⟩⟩, ⟨.polynomial 32, [38, 4, 22], ⟨357, true, (81459/200000)⟩⟩, ⟨.polynomial 33, [38, 5, 35], ⟨136, true, (357653/1000000)⟩⟩, ⟨.polynomial 36, [4], ⟨13, true, (79009/200000)⟩⟩, ⟨.polynomial 65, [16], ⟨145, false, (295309/1000000)⟩⟩, ⟨.polynomial 66, [16], ⟨345, false, (64377/250000)⟩⟩]
def state66 : List Endpoint := [⟨345, false, (64377/250000)⟩, ⟨145, false, (295309/1000000)⟩, ⟨13, true, (79009/200000)⟩, ⟨136, true, (357653/1000000)⟩, ⟨357, true, (81459/200000)⟩, ⟨269, true, (373783/1000000)⟩, ⟨235, true, (357111/1000000)⟩, ⟨15, true, (79009/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-79009/200000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-357111/1000000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-719847/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [((-185623/250000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor5 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-704691/1000000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-704691/1000000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-357653/1000000),[])]
def factor8 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-16311/50000),[])]
def factor9 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-373783/1000000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-81459/200000),[])]
def factor12 : Polynomial := [(1,[5]),(-1,[3])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (79009/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((79009/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (357111/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((357111/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (719847/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((719847/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (64377/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((64377/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (704691/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((704691/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (295309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((295309/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (357653/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((357653/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (16311/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((16311/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (373783/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((373783/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (81459/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((81459/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(53223/125000)), ((31/251),(64923/125000)), ((658861/1000000),(220/251)), ((76967/125000),(220/251)), ((658861/1000000),(220/251)), ((76967/125000),(220/251)), ((62161/125000),(156699/200000)), ((377013/1000000),(342957/500000)), ((43301/200000),(1173/2500)), ((89223/200000),(176283/250000)), ((813013/1000000),1), ((31/251),(460129/1000000)), ((31/251),(377917/1000000)), ((387989/500000),1)]

def box0 : Box := [((31/251),(53223/125000)), ((31/251),(64923/125000)), ((328797/500000),(220/251)), ((76957/125000),(220/251)), ((32933/50000),(220/251)), ((615159/1000000),(220/251)), ((99283/200000),(156699/200000)), ((46613/125000),(85757/125000)), ((43301/200000),(471803/1000000)), ((89223/200000),(705171/1000000)), ((405973/500000),1), ((31/251),(23011/50000)), ((31/251),(378151/1000000)), ((3879/5000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(53223/125000)⟩, ⟨1,1,false,(64923/125000)⟩, ⟨2,12,false,(378151/1000000)⟩, ⟨2,13,true,(3879/5000)⟩, ⟨3,10,true,(405973/500000)⟩, ⟨4,4,true,(32933/50000)⟩, ⟨5,3,true,(307617/500000)⟩, ⟨6,3,true,(76957/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmppmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(53223/125000)), ((31/251),(64923/125000)), ((32933/50000),(220/251)), ((76957/125000),(220/251)), ((32933/50000),(220/251)), ((76957/125000),(220/251)), ((62161/125000),(156699/200000)), ((37607/100000),(342957/500000)), ((43301/200000),(1173/2500)), ((89223/200000),(705171/1000000)), ((405973/500000),1), ((31/251),(460129/1000000)), ((31/251),(188973/500000)), ((3879/5000),1)]
def cutGroup1 : List Cut := [⟨7,7,true,(37607/100000)⟩, ⟨8,11,false,(460129/1000000)⟩, ⟨9,7,false,(342957/500000)⟩, ⟨10,6,true,(62161/125000)⟩, ⟨11,8,false,(1173/2500)⟩, ⟨12,5,true,(76957/125000)⟩, ⟨13,2,true,(32933/50000)⟩, ⟨2,12,false,(188973/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(53223/125000)), ((31/251),(64923/125000)), ((164709/250000),(220/251)), ((307863/500000),(220/251)), ((164709/250000),(220/251)), ((307863/500000),(220/251)), ((62161/125000),(156699/200000)), ((4711/12500),(342957/500000)), ((43301/200000),(1173/2500)), ((89223/200000),(176283/250000)), ((406431/500000),1), ((31/251),(460129/1000000)), ((31/251),(188973/500000)), ((387959/500000),1)]
def cutGroup2 : List Cut := [⟨3,10,true,(406431/500000)⟩, ⟨4,4,true,(164709/250000)⟩, ⟨6,3,true,(307863/500000)⟩, ⟨14,13,true,(387959/500000)⟩, ⟨7,7,true,(4711/12500)⟩, ⟨15,9,false,(176283/250000)⟩, ⟨12,5,true,(307863/500000)⟩, ⟨13,2,true,(164709/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨2,12,false,(377917/1000000)⟩, ⟨3,10,true,(813013/1000000)⟩, ⟨4,4,true,(658861/1000000)⟩, ⟨6,3,true,(76967/125000)⟩, ⟨14,13,true,(387989/500000)⟩, ⟨7,7,true,(377013/1000000)⟩, ⟨12,5,true,(76967/125000)⟩, ⟨13,2,true,(658861/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  exact coordinate_bounds p hbox hs hstate66


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,7) true, Bracket.fact (7,4,0) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-662756808153/3921875000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-105579667911/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-37919862331/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-55452463/630010000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-5536040564749/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((211885667921/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((5487735736093/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-31238898071/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6886954327017/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-189661/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((673116825329/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-2102562317/313750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((954176046683/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-147846965667/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb16 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (8,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨158, false, (6423744773/7875125000)⟩, ⟨136, false, (70425948986227/125500000000000)⟩, ⟨358, false, (341139/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨126, false, (20890845367/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (17157627798663/31375000000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1486101827/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨25, false, (2633287020921/3921875000000)⟩, ⟨24, false, (2587949520921/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (14217372201337/31375000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (1410996837/7875125000)⟩, ⟨36, true, (662756808153/3921875000000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (6423744773/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((6423744773/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (70425948986227/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((70425948986227/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (341139/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((341139/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (20890845367/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((20890845367/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (17157627798663/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((17157627798663/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (1486101827/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((1486101827/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (6464128163/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((6464128163/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (2633287020921/3921875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((2633287020921/3921875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (2587949520921/3921875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((2587949520921/3921875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (14217372201337/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-14217372201337/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (1410996837/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-1410996837/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (662756808153/3921875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-662756808153/3921875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (658861/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-658861/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(1,[34, 56]), (-1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 2 3 4 1 6
def clause : Clause := [[(1,[134, 26]), (-1,[146, 23]), (-1,[136, 24]), (-1,[346, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    signed_clause hs C65.terms (by
      have h := p.upper_area.1
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.2
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 36, 35], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [70, 61, 68, 66, 18], ⟨13, true, (64951/500000)⟩⟩, ⟨.polynomial 2, [67, 63, 66, 65, 18], ⟨56, true, (6971/62500)⟩⟩, ⟨.polynomial 3, [71, 46, 70, 50, 11], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [54, 45, 52, 47, 11], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [70, 40, 3, 41, 8], ⟨36, true, (223507/1000000)⟩⟩, ⟨.polynomial 6, [46, 41, 45, 42, 9], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 7, [69, 56, 68, 57, 25], ⟨146, true, (13713/100000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (13713/100000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (223507/1000000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨56, true, (6971/62500)⟩, ⟨13, true, (64951/500000)⟩, ⟨156, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 36, 63, 58, 20], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 9, [46, 1, 44, 42, 13], ⟨156, true, (147891/1000000)⟩⟩, ⟨.polynomial 10, [49, 32, 44, 2, 11], ⟨147, true, (6887/50000)⟩⟩, ⟨.polynomial 11, [48, 33, 45, 1, 12], ⟨157, true, (34881/250000)⟩⟩, ⟨.polynomial 12, [57, 47, 56, 48, 11], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 13, [60, 38, 4, 42, 19], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [6, 83, 49, 82, 7, 81, 18], ⟨26, true, (7209/62500)⟩⟩, ⟨.polynomial 15, [50, 74, 37, 80, 49, 12, 26], ⟨367, true, (147871/1000000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (147871/1000000)⟩, ⟨26, true, (7209/62500)⟩, ⟨149, true, (97719/1000000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨157, true, (34881/250000)⟩, ⟨147, true, (6887/50000)⟩, ⟨156, true, (147891/1000000)⟩, ⟨129, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 73, 49, 1, 62, 77, 24], ⟨56, true, (153143/1000000)⟩⟩, ⟨.polynomial 17, [68, 70, 46, 83, 64, 76, 23], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 18, [80, 54, 75, 58, 79, 55, 33], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 19, [87, 7, 69, 78, 86, 50, 31], ⟨257, true, (148897/1000000)⟩⟩, ⟨.polynomial 20, [68, 41, 61, 1, 67, 42, 25], ⟨479, true, (31287/200000)⟩⟩, ⟨.polynomial 21, [86, 43, 57, 77, 4, 55, 34], ⟨157, true, (71361/500000)⟩⟩, ⟨.polynomial 22, [8, 64, 13, 49, 69, 44, 30], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 23, [63, 45, 56, 7, 60, 50, 27], ⟨567, true, (107577/1000000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (107577/1000000)⟩, ⟨679, true, (47159/500000)⟩, ⟨157, true, (71361/500000)⟩, ⟨479, true, (31287/200000)⟩, ⟨257, true, (148897/1000000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (153143/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [9, 85, 73], ⟨24, true, (9417/31250)⟩⟩, ⟨.polynomial 25, [7, 81, 14], ⟨14, true, (362399/1000000)⟩⟩, ⟨.polynomial 26, [8, 79, 5], ⟨49, true, (190547/500000)⟩⟩, ⟨.polynomial 27, [86, 83, 5], ⟨15, true, (164361/500000)⟩⟩, ⟨.polynomial 28, [15, 73, 64], ⟨235, true, (288863/1000000)⟩⟩, ⟨.polynomial 29, [9, 70, 52], ⟨259, true, (334897/1000000)⟩⟩, ⟨.polynomial 30, [25, 72, 52], ⟨126, true, (289239/1000000)⟩⟩, ⟨.polynomial 31, [24, 15, 58], ⟨347, true, (353821/1000000)⟩⟩]
def state3 : List Endpoint := [⟨347, true, (353821/1000000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (334897/1000000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨15, true, (164361/500000)⟩, ⟨49, true, (190547/500000)⟩, ⟨14, true, (362399/1000000)⟩, ⟨24, true, (9417/31250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [68, 16, 8], ⟨357, true, (10889/31250)⟩⟩, ⟨.polynomial 33, [67, 17, 55], ⟨136, true, (333871/1000000)⟩⟩, ⟨.polynomial 34, [5, 43], ⟨234, true, (134447/1000000)⟩⟩, ⟨.polynomial 35, [0], ⟨123, true, (134447/1000000)⟩⟩, ⟨.polynomial 36, [8], ⟨13, true, (164361/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [55, 86, 98, 22, 104, 45], ⟨126, false, (616329/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [56, 87, 99, 23, 34, 45], ⟨269, false, (307443/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [57, 88, 100, 24, 13, 89], ⟨146, true, (37221/250000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (37221/250000)⟩, ⟨269, false, (307443/500000)⟩, ⟨126, false, (616329/1000000)⟩, ⟨13, true, (164361/500000)⟩, ⟨123, true, (134447/1000000)⟩, ⟨234, true, (134447/1000000)⟩, ⟨136, true, (333871/1000000)⟩, ⟨357, true, (10889/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [58, 89, 101, 25, 13, 87], ⟨469, true, (151519/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [59, 90, 102, 26, 99, 11, 70], ⟨569, true, (30661/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [58, 35, 103, 36, 14, 79, 75], ⟨156, true, (216381/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [59, 36, 104, 37, 102, 10, 74], ⟨567, true, (60971/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [59, 80, 27, 38, 58, 55], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [57, 34, 101, 27, 103, 74, 70], ⟨579, true, (127023/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [57, 24, 102, 105, 115, 17, 10], ⟨237, true, (126439/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [58, 25, 103, 106, 22, 98, 97], ⟨247, true, (34231/100000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (34231/100000)⟩, ⟨237, true, (126439/1000000)⟩, ⟨579, true, (127023/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨567, true, (60971/500000)⟩, ⟨156, true, (216381/1000000)⟩, ⟨569, true, (30661/200000)⟩, ⟨469, true, (151519/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨247, true, (34231/100000)⟩, ⟨237, true, (126439/1000000)⟩, ⟨579, true, (127023/1000000)⟩, ⟨16, false, (294981/500000)⟩, ⟨567, true, (60971/500000)⟩, ⟨156, true, (216381/1000000)⟩, ⟨569, true, (30661/200000)⟩, ⟨469, true, (151519/1000000)⟩, ⟨146, true, (37221/250000)⟩, ⟨269, false, (307443/500000)⟩, ⟨126, false, (616329/1000000)⟩, ⟨13, true, (164361/500000)⟩, ⟨136, true, (333871/1000000)⟩, ⟨347, true, (353821/1000000)⟩, ⟨126, true, (289239/1000000)⟩, ⟨259, true, (334897/1000000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨15, true, (164361/500000)⟩, ⟨24, true, (9417/31250)⟩, ⟨679, true, (47159/500000)⟩, ⟨157, true, (71361/500000)⟩, ⟨479, true, (31287/200000)⟩, ⟨257, true, (148897/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (153143/1000000)⟩, ⟨367, true, (147871/1000000)⟩, ⟨26, true, (7209/62500)⟩, ⟨149, true, (97719/1000000)⟩, ⟨147, true, (6887/50000)⟩, ⟨129, true, (243/2500)⟩, ⟨346, true, (2259/20000)⟩, ⟨158, false, (6423744773/7875125000)⟩, ⟨136, false, (70425948986227/125500000000000)⟩, ⟨358, false, (341139/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (17157627798663/31375000000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨24, false, (2587949520921/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1410996837/7875125000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19, 20, 23, 25, 26, 27, 28, 30, 31, 32, 33, 34, 37, 39, 41, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 63, 64, 66, 67, 68, 70, 72, 73, 74, 77, 78, 80, 81, 82, 84, 86, 87, 88, 89, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 109, 111, 113, 114, 115, 117] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [41, 20, 71, 73, 26, 62, 14], ⟨267, true, (31371/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [41, 3, 69, 74, 75, 55, 8], ⟨467, true, (20249/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [5, 50, 71, 73, 74, 52, 8], ⟨579, true, (65913/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [42, 57, 65, 67, 80, 26, 76], ⟨67, true, (49787/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [41, 25, 65, 4, 69, 33], ⟨127, true, (111597/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [41, 2, 66, 27, 83, 22, 75], ⟨17, true, (122113/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 54, 5, 1, 72, 61, 60], ⟨457, true, (127277/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 55, 6, 2, 70, 34, 14], ⟨479, true, (39487/200000)⟩⟩]
def state6 : List Endpoint := [⟨479, true, (39487/200000)⟩, ⟨457, true, (127277/1000000)⟩, ⟨17, true, (122113/1000000)⟩, ⟨127, true, (111597/1000000)⟩, ⟨67, true, (49787/500000)⟩, ⟨579, true, (65913/500000)⟩, ⟨467, true, (20249/200000)⟩, ⟨267, true, (31371/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 56, 7, 3, 23, 58, 14], ⟨579, true, (140419/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 17, 21, 39, 88, 27, 87], ⟨26, true, (172361/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [45, 38, 66, 23, 70, 44], ⟨357, false, (12653/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,8, false⟩, [46, 39, 67, 24, 44, 64, 42], ⟨578, false, (644707/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [46, 17, 24, 69, 88, 23], ⟨36, true, (285849/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 17, 38, 70, 71, 66, 64], ⟨468, true, (60171/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [46, 62, 39, 70, 73, 22], ⟨147, true, (17461/125000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [3, 61, 64, 19, 31, 16, 82], ⟨236, true, (126077/1000000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (126077/1000000)⟩, ⟨147, true, (17461/125000)⟩, ⟨468, true, (60171/500000)⟩, ⟨36, true, (285849/1000000)⟩, ⟨578, false, (644707/1000000)⟩, ⟨357, false, (12653/20000)⟩, ⟨26, true, (172361/1000000)⟩, ⟨579, true, (140419/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨236, true, (126077/1000000)⟩, ⟨147, true, (17461/125000)⟩, ⟨468, true, (60171/500000)⟩, ⟨36, true, (285849/1000000)⟩, ⟨26, true, (172361/1000000)⟩, ⟨579, true, (140419/1000000)⟩, ⟨479, true, (39487/200000)⟩, ⟨457, true, (127277/1000000)⟩, ⟨17, true, (122113/1000000)⟩, ⟨67, true, (49787/500000)⟩, ⟨467, true, (20249/200000)⟩, ⟨267, true, (31371/250000)⟩, ⟨247, true, (34231/100000)⟩, ⟨16, false, (294981/500000)⟩, ⟨567, true, (60971/500000)⟩, ⟨156, true, (216381/1000000)⟩, ⟨269, false, (307443/500000)⟩, ⟨126, false, (616329/1000000)⟩, ⟨13, true, (164361/500000)⟩, ⟨136, true, (333871/1000000)⟩, ⟨679, true, (47159/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨56, true, (153143/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨136, false, (70425948986227/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨24, false, (2587949520921/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1410996837/7875125000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 6, 7, 8, 9, 10, 12, 14, 15, 16, 19, 20, 21, 25, 26, 27, 28, 35, 39, 40, 43, 45, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 80, 82, 86, 89, 90, 91, 92, 94, 95] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [10, 39], ⟨124, true, (140219/200000)⟩⟩, ⟨.polynomial 38, [11, 21], ⟨249, true, (702413/1000000)⟩⟩, ⟨.polynomial 39, [12, 41], ⟨134, true, (140219/200000)⟩⟩, ⟨.polynomial 40, [17, 42], ⟨135, true, (11278/15625)⟩⟩, ⟨.polynomial 41, [8, 59, 55], ⟨24, true, (358361/1000000)⟩⟩, ⟨.polynomial 42, [26, 13, 6], ⟨14, true, (19673/50000)⟩⟩, ⟨.polynomial 43, [14, 15, 45], ⟨16, true, (314687/1000000)⟩⟩, ⟨.polynomial 44, [7, 57, 53], ⟨235, true, (312077/1000000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (312077/1000000)⟩, ⟨16, true, (314687/1000000)⟩, ⟨14, true, (19673/50000)⟩, ⟨24, true, (358361/1000000)⟩, ⟨135, true, (11278/15625)⟩, ⟨134, true, (140219/200000)⟩, ⟨249, true, (702413/1000000)⟩, ⟨124, true, (140219/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [18, 10, 45], ⟨478, true, (314587/1000000)⟩⟩, ⟨.polynomial 4, [8, 58, 21, 33, 38], ⟨127, true, (2247/20000)⟩⟩, ⟨.polynomial 46, [69, 6, 28, 2, 44], ⟨123, true, (193627/1000000)⟩⟩, ⟨.polynomial 47, [3, 30, 0, 57, 37], ⟨236, true, (139419/1000000)⟩⟩, ⟨.polynomial 6, [60, 31, 9, 58, 38], ⟨346, true, (60717/500000)⟩⟩, ⟨.polynomial 7, [7, 64, 68, 12, 49], ⟨146, true, (154261/1000000)⟩⟩, ⟨.polynomial 8, [72, 37, 67, 13, 47], ⟨129, true, (98659/1000000)⟩⟩, ⟨.polynomial 11, [11, 54, 60, 30, 40], ⟨157, true, (3887/25000)⟩⟩]
def state9 : List Endpoint := [⟨157, true, (3887/25000)⟩, ⟨129, true, (98659/1000000)⟩, ⟨146, true, (154261/1000000)⟩, ⟨346, true, (60717/500000)⟩, ⟨236, true, (139419/1000000)⟩, ⟨123, true, (193627/1000000)⟩, ⟨127, true, (2247/20000)⟩, ⟨478, true, (314587/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 13, [14, 56, 1, 57, 44], ⟨149, true, (49469/500000)⟩⟩, ⟨.polynomial 15, [36, 71, 56, 74, 62, 39, 49], ⟨367, true, (80733/500000)⟩⟩, ⟨.polynomial 48, [4, 67, 57, 16, 28, 3, 34], ⟨147, true, (72907/500000)⟩⟩, ⟨.polynomial 18, [13, 65, 12, 67, 74, 15, 53], ⟨146, true, (6507/40000)⟩⟩, ⟨.polynomial 49, [15, 39, 71, 38, 75, 9, 47], ⟨26, true, (191929/1000000)⟩⟩, ⟨.polynomial 50, [77, 40, 64, 39, 76, 17, 48], ⟨56, true, (179713/1000000)⟩⟩, ⟨.polynomial 51, [78, 67, 29, 40, 76, 19, 48], ⟨47, true, (70567/500000)⟩⟩, ⟨.polynomial 52, [78, 68, 33, 41, 0, 42, 50], ⟨67, true, (101599/1000000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (101599/1000000)⟩, ⟨47, true, (70567/500000)⟩, ⟨56, true, (179713/1000000)⟩, ⟨26, true, (191929/1000000)⟩, ⟨146, true, (6507/40000)⟩, ⟨147, true, (72907/500000)⟩, ⟨367, true, (80733/500000)⟩, ⟨149, true, (49469/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 19, [19, 8, 23, 78, 82, 31, 57], ⟨257, true, (88153/500000)⟩⟩, ⟨.polynomial 22, [8, 36, 10, 35, 23, 64, 55], ⟨679, true, (100089/1000000)⟩⟩, ⟨.polynomial 53, [21, 64, 20, 75, 84, 32, 56], ⟨79, true, (1259/12500)⟩⟩, ⟨.polynomial 24, [6, 82, 78], ⟨24, true, (377929/1000000)⟩⟩, ⟨.polynomial 26, [5, 1, 34], ⟨49, true, (439289/1000000)⟩⟩, ⟨.polynomial 27, [83, 37, 13], ⟨15, true, (370593/1000000)⟩⟩, ⟨.polynomial 54, [84, 3, 35], ⟨59, true, (334139/1000000)⟩⟩, ⟨.polynomial 28, [19, 81, 77], ⟨235, true, (325419/1000000)⟩⟩]
def state11 : List Endpoint := [⟨235, true, (325419/1000000)⟩, ⟨59, true, (334139/1000000)⟩, ⟨15, true, (370593/1000000)⟩, ⟨49, true, (439289/1000000)⟩, ⟨24, true, (377929/1000000)⟩, ⟨79, true, (1259/12500)⟩, ⟨679, true, (100089/1000000)⟩, ⟨257, true, (88153/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [7, 81, 37], ⟨259, true, (16389/40000)⟩⟩, ⟨.polynomial 30, [23, 44, 72], ⟨126, true, (165417/500000)⟩⟩, ⟨.polynomial 31, [21, 16, 44], ⟨347, true, (76829/200000)⟩⟩, ⟨.polynomial 32, [81, 17, 49], ⟨357, true, (47051/125000)⟩⟩, ⟨.polynomial 33, [81, 18, 75], ⟨136, true, (173733/500000)⟩⟩, ⟨.polynomial 36, [7], ⟨13, true, (370593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 89, 93, 17, 0, 27, 65], ⟨136, false, (549917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [75, 90, 94, 18, 10, 37], ⟨469, true, (80453/500000)⟩⟩]
def state12 : List Endpoint := [⟨469, true, (80453/500000)⟩, ⟨136, false, (549917/1000000)⟩, ⟨13, true, (370593/1000000)⟩, ⟨136, true, (173733/500000)⟩, ⟨357, true, (47051/125000)⟩, ⟨347, true, (76829/200000)⟩, ⟨126, true, (165417/500000)⟩, ⟨259, true, (16389/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [76, 91, 95, 19, 9, 7, 81], ⟨569, true, (85811/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [76, 28, 96, 44, 11, 37, 85], ⟨156, true, (113923/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [77, 29, 97, 45, 96, 6, 49], ⟨567, true, (68523/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 27, 51, 97, 15, 95, 42], ⟨247, true, (361783/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [76, 28, 52, 98, 23, 94, 10], ⟨267, true, (149819/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [77, 29, 53, 99, 100, 88, 25], ⟨467, true, (102817/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [59, 85, 22, 54, 15, 86, 5], ⟨579, true, (73643/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [77, 27, 13, 98, 76, 32], ⟨269, false, (610351/1000000)⟩⟩]
def state13 : List Endpoint := [⟨269, false, (610351/1000000)⟩, ⟨579, true, (73643/500000)⟩, ⟨467, true, (102817/1000000)⟩, ⟨267, true, (149819/1000000)⟩, ⟨247, true, (361783/1000000)⟩, ⟨567, true, (68523/500000)⟩, ⟨156, true, (113923/500000)⟩, ⟨569, true, (85811/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨269, false, (610351/1000000)⟩, ⟨579, true, (73643/500000)⟩, ⟨467, true, (102817/1000000)⟩, ⟨267, true, (149819/1000000)⟩, ⟨247, true, (361783/1000000)⟩, ⟨567, true, (68523/500000)⟩, ⟨156, true, (113923/500000)⟩, ⟨569, true, (85811/500000)⟩, ⟨469, true, (80453/500000)⟩, ⟨136, false, (549917/1000000)⟩, ⟨13, true, (370593/1000000)⟩, ⟨136, true, (173733/500000)⟩, ⟨347, true, (76829/200000)⟩, ⟨259, true, (16389/40000)⟩, ⟨235, true, (325419/1000000)⟩, ⟨15, true, (370593/1000000)⟩, ⟨24, true, (377929/1000000)⟩, ⟨679, true, (100089/1000000)⟩, ⟨257, true, (88153/500000)⟩, ⟨47, true, (70567/500000)⟩, ⟨56, true, (179713/1000000)⟩, ⟨146, true, (6507/40000)⟩, ⟨147, true, (72907/500000)⟩, ⟨367, true, (80733/500000)⟩, ⟨149, true, (49469/500000)⟩, ⟨129, true, (98659/1000000)⟩, ⟨346, true, (60717/500000)⟩, ⟨123, true, (193627/1000000)⟩, ⟨478, true, (314587/1000000)⟩, ⟨135, true, (11278/15625)⟩, ⟨134, true, (140219/200000)⟩, ⟨249, true, (702413/1000000)⟩, ⟨124, true, (140219/200000)⟩, ⟨479, true, (39487/200000)⟩, ⟨126, false, (616329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨24, false, (2587949520921/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 20, 22, 23, 25, 26, 28, 29, 30, 31, 33, 35, 37, 39, 44, 45, 46, 47, 54, 65, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [38, 33, 58, 4, 32, 25], ⟨127, true, (14389/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [38, 2, 59, 19, 67, 16, 63], ⟨17, true, (31821/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [36, 50, 5, 1, 63, 55, 54], ⟨457, true, (128481/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [37, 51, 6, 2, 34, 27, 11], ⟨479, true, (50393/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [38, 52, 7, 3, 17, 53, 11], ⟨579, true, (6219/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [41, 26, 16, 31, 72, 21, 71], ⟨26, true, (205953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [42, 28, 60, 18, 63, 41], ⟨357, false, (9759/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [42, 13, 18, 62, 72, 17], ⟨36, true, (300511/1000000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (300511/1000000)⟩, ⟨357, false, (9759/15625)⟩, ⟨26, true, (205953/1000000)⟩, ⟨579, true, (6219/40000)⟩, ⟨479, true, (50393/250000)⟩, ⟨457, true, (128481/1000000)⟩, ⟨17, true, (31821/250000)⟩, ⟨127, true, (14389/125000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [43, 14, 19, 63, 22, 35], ⟨236, true, (149549/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 14, 32, 64, 65, 60, 37], ⟨468, true, (62997/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 58, 33, 64, 40, 31], ⟨147, true, (146077/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [20, 59, 34, 65, 40, 17], ⟨157, true, (160599/1000000)⟩⟩, ⟨.polynomial 37, [14, 60], ⟨124, true, (702667/1000000)⟩⟩, ⟨.polynomial 38, [15, 30], ⟨249, true, (177439/250000)⟩⟩, ⟨.polynomial 39, [16, 62], ⟨134, true, (702667/1000000)⟩⟩, ⟨.polynomial 40, [20, 63], ⟨135, true, (11514/15625)⟩⟩]
def state15 : List Endpoint := [⟨135, true, (11514/15625)⟩, ⟨134, true, (702667/1000000)⟩, ⟨249, true, (177439/250000)⟩, ⟨124, true, (702667/1000000)⟩, ⟨157, true, (160599/1000000)⟩, ⟨147, true, (146077/1000000)⟩, ⟨468, true, (62997/500000)⟩, ⟨236, true, (149549/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [10, 80, 76], ⟨24, true, (391953/1000000)⟩⟩, ⟨.polynomial 42, [36, 15, 6], ⟨14, true, (82899/200000)⟩⟩, ⟨.polynomial 55, [81, 16, 6], ⟨15, true, (380883/1000000)⟩⟩, ⟨.polynomial 44, [10, 78, 74], ⟨235, true, (335549/1000000)⟩⟩, ⟨.polynomial 45, [22, 10, 66], ⟨478, true, (321811/1000000)⟩⟩, ⟨.polynomial 4, [8, 79, 25, 46, 59], ⟨127, true, (57639/500000)⟩⟩, ⟨.polynomial 46, [89, 6, 32, 2, 65], ⟨123, true, (110031/500000)⟩⟩, ⟨.polynomial 47, [3, 34, 0, 78, 58], ⟨236, true, (15637/100000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (15637/100000)⟩, ⟨123, true, (110031/500000)⟩, ⟨127, true, (57639/500000)⟩, ⟨478, true, (321811/1000000)⟩, ⟨235, true, (335549/1000000)⟩, ⟨15, true, (380883/1000000)⟩, ⟨14, true, (82899/200000)⟩, ⟨24, true, (391953/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨236, true, (15637/100000)⟩, ⟨123, true, (110031/500000)⟩, ⟨127, true, (57639/500000)⟩, ⟨478, true, (321811/1000000)⟩, ⟨15, true, (380883/1000000)⟩, ⟨14, true, (82899/200000)⟩, ⟨24, true, (391953/1000000)⟩, ⟨135, true, (11514/15625)⟩, ⟨134, true, (702667/1000000)⟩, ⟨249, true, (177439/250000)⟩, ⟨124, true, (702667/1000000)⟩, ⟨36, true, (300511/1000000)⟩, ⟨579, true, (6219/40000)⟩, ⟨479, true, (50393/250000)⟩, ⟨457, true, (128481/1000000)⟩, ⟨17, true, (31821/250000)⟩, ⟨269, false, (610351/1000000)⟩, ⟨467, true, (102817/1000000)⟩, ⟨267, true, (149819/1000000)⟩, ⟨567, true, (68523/500000)⟩, ⟨156, true, (113923/500000)⟩, ⟨136, false, (549917/1000000)⟩, ⟨13, true, (370593/1000000)⟩, ⟨136, true, (173733/500000)⟩, ⟨56, true, (179713/1000000)⟩, ⟨146, true, (6507/40000)⟩, ⟨149, true, (49469/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨24, false, (2587949520921/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 16, 19, 20, 21, 22, 24, 26, 27, 29, 30, 33, 34, 35, 44, 45, 48, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 6, [49, 23, 8, 47, 27], ⟨346, true, (123517/1000000)⟩⟩, ⟨.polynomial 56, [7, 46, 6, 54, 32], ⟨45, true, (187169/1000000)⟩⟩, ⟨.polynomial 8, [60, 28, 56, 12, 36], ⟨129, true, (24751/250000)⟩⟩, ⟨.polynomial 11, [10, 43, 49, 23, 24], ⟨157, true, (163153/1000000)⟩⟩, ⟨.polynomial 13, [13, 45, 1, 46, 33], ⟨149, true, (6243/62500)⟩⟩, ⟨.polynomial 15, [28, 60, 45, 62, 51, 29, 38], ⟨367, true, (83563/500000)⟩⟩, ⟨.polynomial 48, [31, 56, 46, 15, 23, 3, 22], ⟨147, true, (149611/1000000)⟩⟩, ⟨.polynomial 49, [13, 30, 59, 29, 63, 8, 35], ⟨26, true, (218051/1000000)⟩⟩]
def state17 : List Endpoint := [⟨26, true, (218051/1000000)⟩, ⟨147, true, (149611/1000000)⟩, ⟨367, true, (83563/500000)⟩, ⟨149, true, (6243/62500)⟩, ⟨157, true, (163153/1000000)⟩, ⟨129, true, (24751/250000)⟩, ⟨45, true, (187169/1000000)⟩, ⟨346, true, (123517/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 50, [6, 31, 52, 30, 64, 15, 36], ⟨56, true, (47927/250000)⟩⟩, ⟨.polynomial 51, [7, 55, 23, 31, 64, 17, 36], ⟨47, true, (148739/1000000)⟩⟩, ⟨.polynomial 57, [1, 56, 29, 32, 65, 33, 37], ⟨67, true, (115153/1000000)⟩⟩, ⟨.polynomial 58, [18, 67, 15, 10, 33, 55, 46], ⟨146, true, (10699/62500)⟩⟩, ⟨.polynomial 19, [18, 8, 22, 67, 70, 26, 46], ⟨257, true, (187579/1000000)⟩⟩, ⟨.polynomial 22, [8, 31, 10, 30, 22, 53, 44], ⟨679, true, (20799/200000)⟩⟩, ⟨.polynomial 53, [20, 53, 19, 64, 72, 27, 45], ⟨79, true, (21391/200000)⟩⟩, ⟨.polynomial 24, [7, 71, 67], ⟨24, true, (404051/1000000)⟩⟩]
def state18 : List Endpoint := [⟨24, true, (404051/1000000)⟩, ⟨79, true, (21391/200000)⟩, ⟨679, true, (20799/200000)⟩, ⟨257, true, (187579/1000000)⟩, ⟨146, true, (10699/62500)⟩, ⟨67, true, (115153/1000000)⟩, ⟨47, true, (148739/1000000)⟩, ⟨56, true, (47927/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 26, [6, 1, 29], ⟨49, true, (228633/500000)⟩⟩, ⟨.polynomial 27, [72, 32, 13], ⟨15, true, (383437/1000000)⟩⟩, ⟨.polynomial 54, [73, 3, 30], ⟨59, true, (35543/100000)⟩⟩, ⟨.polynomial 59, [34, 8, 59], ⟨16, true, (335437/1000000)⟩⟩, ⟨.polynomial 28, [20, 71, 67], ⟨235, true, (34237/100000)⟩⟩, ⟨.polynomial 60, [52, 73, 9], ⟨126, false, (612311/1000000)⟩⟩, ⟨.polynomial 29, [9, 72, 34], ⟨259, true, (218027/500000)⟩⟩, ⟨.polynomial 30, [25, 41, 63], ⟨126, true, (358097/1000000)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (358097/1000000)⟩, ⟨259, true, (218027/500000)⟩, ⟨126, false, (612311/1000000)⟩, ⟨235, true, (34237/100000)⟩, ⟨16, true, (335437/1000000)⟩, ⟨59, true, (35543/100000)⟩, ⟨15, true, (383437/1000000)⟩, ⟨49, true, (228633/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 61, [51, 70, 20], ⟨357, false, (310171/500000)⟩⟩, ⟨.polynomial 32, [72, 19, 44], ⟨357, true, (99293/250000)⟩⟩, ⟨.polynomial 33, [72, 20, 66], ⟨136, true, (176563/500000)⟩⟩, ⟨.polynomial 36, [9], ⟨13, true, (383437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [65, 80, 84, 20, 0, 29, 56], ⟨136, false, (544381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [66, 81, 85, 21, 12, 38], ⟨469, true, (6579/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [67, 82, 86, 22, 11, 7, 72], ⟨569, true, (89167/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [67, 30, 87, 42, 13, 38, 76], ⟨156, true, (232117/1000000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (232117/1000000)⟩, ⟨569, true, (89167/500000)⟩, ⟨469, true, (6579/40000)⟩, ⟨136, false, (544381/1000000)⟩, ⟨13, true, (383437/1000000)⟩, ⟨136, true, (176563/500000)⟩, ⟨357, true, (99293/250000)⟩, ⟨357, false, (310171/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [68, 31, 88, 43, 87, 6, 46], ⟨567, true, (35113/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [66, 29, 48, 88, 17, 86, 43], ⟨247, true, (92403/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [67, 30, 49, 89, 26, 85, 10], ⟨267, true, (40317/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [68, 31, 50, 90, 91, 79, 23], ⟨467, true, (104017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [67, 24, 12, 88, 66, 33], ⟨269, false, (300903/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [67, 50, 87, 3, 47, 34], ⟨127, true, (23261/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [68, 51, 88, 4, 68], ⟨479, false, (413883/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [17, 79, 4, 1, 92, 84, 83], ⟨457, true, (32321/250000)⟩⟩]
def state21 : List Endpoint := [⟨457, true, (32321/250000)⟩, ⟨479, false, (413883/1000000)⟩, ⟨127, true, (23261/200000)⟩, ⟨269, false, (300903/500000)⟩, ⟨467, true, (104017/1000000)⟩, ⟨267, true, (40317/250000)⟩, ⟨247, true, (92403/250000)⟩, ⟨567, true, (35113/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨457, true, (32321/250000)⟩, ⟨479, false, (413883/1000000)⟩, ⟨127, true, (23261/200000)⟩, ⟨269, false, (300903/500000)⟩, ⟨467, true, (104017/1000000)⟩, ⟨267, true, (40317/250000)⟩, ⟨247, true, (92403/250000)⟩, ⟨567, true, (35113/250000)⟩, ⟨156, true, (232117/1000000)⟩, ⟨569, true, (89167/500000)⟩, ⟨469, true, (6579/40000)⟩, ⟨136, false, (544381/1000000)⟩, ⟨13, true, (383437/1000000)⟩, ⟨136, true, (176563/500000)⟩, ⟨357, false, (310171/500000)⟩, ⟨259, true, (218027/500000)⟩, ⟨126, false, (612311/1000000)⟩, ⟨235, true, (34237/100000)⟩, ⟨16, true, (335437/1000000)⟩, ⟨24, true, (404051/1000000)⟩, ⟨679, true, (20799/200000)⟩, ⟨146, true, (10699/62500)⟩, ⟨47, true, (148739/1000000)⟩, ⟨56, true, (47927/250000)⟩, ⟨147, true, (149611/1000000)⟩, ⟨367, true, (83563/500000)⟩, ⟨149, true, (6243/62500)⟩, ⟨346, true, (123517/1000000)⟩, ⟨123, true, (110031/500000)⟩, ⟨478, true, (321811/1000000)⟩, ⟨135, true, (11514/15625)⟩, ⟨249, true, (177439/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨24, false, (2587949520921/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 24, 26, 28, 30, 31, 33, 34, 35, 39, 41, 43, 47, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [16, 45, 5, 2, 31, 26, 10], ⟨479, true, (12799/62500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [17, 46, 6, 3, 16, 47, 10], ⟨579, true, (5041/31250)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 22, 57, 7, 65, 20, 61], ⟨17, true, (4077/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [36, 24, 16, 30, 67, 22, 66], ⟨26, true, (218317/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [36, 12, 17, 56, 66, 16], ⟨36, true, (306129/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [37, 13, 18, 57, 22, 33], ⟨236, true, (32257/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [20, 13, 31, 58, 59, 54, 35], ⟨468, true, (63651/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 52, 32, 58, 37, 15], ⟨157, true, (82771/500000)⟩⟩]
def state22 : List Endpoint := [⟨157, true, (82771/500000)⟩, ⟨468, true, (63651/500000)⟩, ⟨236, true, (32257/200000)⟩, ⟨36, true, (306129/1000000)⟩, ⟨26, true, (218317/1000000)⟩, ⟨17, true, (4077/31250)⟩, ⟨579, true, (5041/31250)⟩, ⟨479, true, (12799/62500)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 37, [12, 53], ⟨124, true, (703867/1000000)⟩⟩, ⟨.polynomial 38, [13, 29], ⟨249, true, (357431/500000)⟩⟩, ⟨.polynomial 39, [14, 55], ⟨134, true, (703867/1000000)⟩⟩, ⟨.polynomial 40, [18, 56], ⟨135, true, (370151/500000)⟩⟩, ⟨.polynomial 41, [8, 73, 69], ⟨24, true, (404317/1000000)⟩⟩, ⟨.polynomial 42, [35, 10, 37], ⟨14, true, (214407/500000)⟩⟩, ⟨.polynomial 55, [74, 11, 6], ⟨15, true, (194503/500000)⟩⟩, ⟨.polynomial 44, [9, 71, 67], ⟨235, true, (69457/200000)⟩⟩]
def state23 : List Endpoint := [⟨235, true, (69457/200000)⟩, ⟨15, true, (194503/500000)⟩, ⟨14, true, (214407/500000)⟩, ⟨24, true, (404317/1000000)⟩, ⟨135, true, (370151/500000)⟩, ⟨134, true, (703867/1000000)⟩, ⟨249, true, (357431/500000)⟩, ⟨124, true, (703867/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 45, [20, 9, 59], ⟨478, true, (324319/1000000)⟩⟩, ⟨.polynomial 46, [81, 5, 29, 1, 57], ⟨123, true, (9219/40000)⟩⟩, ⟨.polynomial 47, [2, 31, 0, 70, 50], ⟨236, true, (16437/100000)⟩⟩, ⟨.polynomial 6, [73, 32, 8, 71, 51], ⟨346, true, (62221/500000)⟩⟩, ⟨.polynomial 56, [7, 70, 6, 78, 56], ⟨45, true, (193469/1000000)⟩⟩, ⟨.polynomial 8, [84, 47, 80, 12, 60], ⟨129, true, (9927/100000)⟩⟩, ⟨.polynomial 11, [10, 67, 73, 30, 33], ⟨157, true, (41531/250000)⟩⟩, ⟨.polynomial 62, [29, 67, 78, 47, 24], ⟨127, true, (11667/100000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (11667/100000)⟩, ⟨157, true, (41531/250000)⟩, ⟨129, true, (9927/100000)⟩, ⟨45, true, (193469/1000000)⟩, ⟨346, true, (62221/500000)⟩, ⟨236, true, (16437/100000)⟩, ⟨123, true, (9219/40000)⟩, ⟨478, true, (324319/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 13, [14, 70, 2, 71, 58], ⟨149, true, (100551/1000000)⟩⟩, ⟨.polynomial 15, [38, 85, 70, 87, 76, 48, 63], ⟨367, true, (84807/500000)⟩⟩, ⟨.polynomial 48, [47, 81, 71, 16, 30, 4, 29], ⟨147, true, (77041/500000)⟩⟩, ⟨.polynomial 49, [14, 40, 84, 39, 88, 9, 60], ⟨26, true, (228031/1000000)⟩⟩, ⟨.polynomial 50, [7, 41, 77, 40, 89, 16, 61], ⟨56, true, (197179/1000000)⟩⟩, ⟨.polynomial 51, [8, 80, 29, 41, 89, 18, 61], ⟨47, true, (18971/125000)⟩⟩, ⟨.polynomial 57, [1, 81, 37, 42, 90, 43, 62], ⟨67, true, (14979/125000)⟩⟩, ⟨.polynomial 58, [19, 92, 16, 11, 43, 80, 71], ⟨146, true, (174463/1000000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (174463/1000000)⟩, ⟨67, true, (14979/125000)⟩, ⟨47, true, (18971/125000)⟩, ⟨56, true, (197179/1000000)⟩, ⟨26, true, (228031/1000000)⟩, ⟨147, true, (77041/500000)⟩, ⟨367, true, (84807/500000)⟩, ⟨149, true, (100551/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨146, true, (174463/1000000)⟩, ⟨67, true, (14979/125000)⟩, ⟨47, true, (18971/125000)⟩, ⟨56, true, (197179/1000000)⟩, ⟨26, true, (228031/1000000)⟩, ⟨147, true, (77041/500000)⟩, ⟨367, true, (84807/500000)⟩, ⟨149, true, (100551/1000000)⟩, ⟨127, true, (11667/100000)⟩, ⟨157, true, (41531/250000)⟩, ⟨129, true, (9927/100000)⟩, ⟨346, true, (62221/500000)⟩, ⟨236, true, (16437/100000)⟩, ⟨123, true, (9219/40000)⟩, ⟨478, true, (324319/1000000)⟩, ⟨14, true, (214407/500000)⟩, ⟨24, true, (404317/1000000)⟩, ⟨135, true, (370151/500000)⟩, ⟨249, true, (357431/500000)⟩, ⟨124, true, (703867/1000000)⟩, ⟨36, true, (306129/1000000)⟩, ⟨17, true, (4077/31250)⟩, ⟨579, true, (5041/31250)⟩, ⟨479, true, (12799/62500)⟩, ⟨457, true, (32321/250000)⟩, ⟨467, true, (104017/1000000)⟩, ⟨267, true, (40317/250000)⟩, ⟨567, true, (35113/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨24, false, (2587949520921/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 20, 22, 23, 27, 29, 30, 31, 32, 36, 37, 39, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 19, [16, 9, 19, 56, 59, 24, 35], ⟨257, true, (192101/1000000)⟩⟩, ⟨.polynomial 22, [8, 27, 11, 26, 19, 42, 33], ⟨679, true, (106131/1000000)⟩⟩, ⟨.polynomial 53, [18, 42, 17, 53, 61, 25, 34], ⟨79, true, (110127/1000000)⟩⟩, ⟨.polynomial 24, [7, 60, 56], ⟨24, true, (414031/1000000)⟩⟩, ⟨.polynomial 26, [6, 1, 27], ⟨49, true, (466679/1000000)⟩⟩, ⟨.polynomial 27, [61, 26, 14], ⟨15, true, (97397/250000)⟩⟩, ⟨.polynomial 54, [62, 3, 28], ⟨59, true, (364439/1000000)⟩⟩, ⟨.polynomial 59, [28, 8, 48], ⟨16, true, (5364/15625)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (5364/15625)⟩, ⟨59, true, (364439/1000000)⟩, ⟨15, true, (97397/250000)⟩, ⟨49, true, (466679/1000000)⟩, ⟨24, true, (414031/1000000)⟩, ⟨79, true, (110127/1000000)⟩, ⟨679, true, (106131/1000000)⟩, ⟨257, true, (192101/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 28, [20, 60, 56], ⟨235, true, (35037/100000)⟩⟩, ⟨.polynomial 60, [41, 62, 9], ⟨126, false, (76129/125000)⟩⟩, ⟨.polynomial 29, [9, 61, 32], ⟨259, true, (446413/1000000)⟩⟩, ⟨.polynomial 30, [19, 37, 52], ⟨126, true, (185469/500000)⟩⟩, ⟨.polynomial 63, [41, 59, 17], ⟨347, false, (629413/1000000)⟩⟩, ⟨.polynomial 31, [24, 19, 38], ⟨347, true, (398073/1000000)⟩⟩, ⟨.polynomial 32, [62, 20, 41], ⟨357, true, (201533/500000)⟩⟩, ⟨.polynomial 33, [62, 21, 56], ⟨136, true, (177807/500000)⟩⟩]
def state27 : List Endpoint := [⟨136, true, (177807/500000)⟩, ⟨357, true, (201533/500000)⟩, ⟨347, true, (398073/1000000)⟩, ⟨347, false, (629413/1000000)⟩, ⟨126, true, (185469/500000)⟩, ⟨259, true, (446413/1000000)⟩, ⟨126, false, (76129/125000)⟩, ⟨235, true, (35037/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 36, [10], ⟨13, true, (97397/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [55, 70, 74, 21, 0, 30, 46], ⟨136, false, (542047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [56, 71, 75, 22, 13, 36], ⟨469, true, (166521/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [57, 72, 76, 23, 12, 8, 62], ⟨569, true, (181063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 31, 77, 40, 76, 5, 44], ⟨567, true, (70831/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [55, 30, 42, 77, 25, 73, 9], ⟨267, true, (20769/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 31, 43, 78, 79, 67, 22], ⟨467, true, (104479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [56, 45, 20, 79, 19, 77, 41], ⟨247, true, (373421/1000000)⟩⟩]
def state28 : List Endpoint := [⟨247, true, (373421/1000000)⟩, ⟨467, true, (104479/1000000)⟩, ⟨267, true, (20769/125000)⟩, ⟨567, true, (70831/500000)⟩, ⟨569, true, (181063/1000000)⟩, ⟨469, true, (166521/1000000)⟩, ⟨136, false, (542047/1000000)⟩, ⟨13, true, (97397/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [56, 24, 12, 77, 55, 34], ⟨269, false, (598499/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [56, 48, 76, 1, 44, 35], ⟨127, true, (7311/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [57, 49, 77, 2, 57], ⟨479, false, (205037/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [17, 68, 5, 1, 81, 73, 72], ⟨457, true, (32431/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [18, 69, 6, 2, 46, 35, 9], ⟨479, true, (207027/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [19, 70, 7, 3, 18, 71, 9], ⟨579, true, (4097/25000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 28, 81, 8, 89, 22, 85], ⟨17, true, (131893/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [60, 36, 78, 17, 81, 59], ⟨357, false, (154077/250000)⟩⟩]
def state29 : List Endpoint := [⟨357, false, (154077/250000)⟩, ⟨17, true, (131893/1000000)⟩, ⟨579, true, (4097/25000)⟩, ⟨479, true, (207027/1000000)⟩, ⟨457, true, (32431/250000)⟩, ⟨479, false, (205037/500000)⟩, ⟨127, true, (7311/62500)⟩, ⟨269, false, (598499/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [19, 9, 38, 43, 49, 78, 41], ⟨156, true, (58579/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [61, 0, 17, 81, 91, 16], ⟨36, true, (77163/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [62, 1, 18, 82, 25, 47], ⟨236, true, (166607/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 14, 41, 83, 84, 79, 49], ⟨468, true, (25581/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 77, 42, 83, 53, 3], ⟨157, true, (167217/1000000)⟩⟩, ⟨.polynomial 37, [14, 78], ⟨124, true, (704329/1000000)⟩⟩, ⟨.polynomial 38, [15, 36], ⟨249, true, (35873/50000)⟩⟩, ⟨.polynomial 39, [16, 80], ⟨134, true, (704329/1000000)⟩⟩]
def state30 : List Endpoint := [⟨134, true, (704329/1000000)⟩, ⟨249, true, (35873/50000)⟩, ⟨124, true, (704329/1000000)⟩, ⟨157, true, (167217/1000000)⟩, ⟨468, true, (25581/200000)⟩, ⟨236, true, (166607/1000000)⟩, ⟨36, true, (77163/250000)⟩, ⟨156, true, (58579/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨134, true, (704329/1000000)⟩, ⟨249, true, (35873/50000)⟩, ⟨124, true, (704329/1000000)⟩, ⟨157, true, (167217/1000000)⟩, ⟨468, true, (25581/200000)⟩, ⟨236, true, (166607/1000000)⟩, ⟨36, true, (77163/250000)⟩, ⟨156, true, (58579/250000)⟩, ⟨17, true, (131893/1000000)⟩, ⟨579, true, (4097/25000)⟩, ⟨479, true, (207027/1000000)⟩, ⟨457, true, (32431/250000)⟩, ⟨479, false, (205037/500000)⟩, ⟨269, false, (598499/1000000)⟩, ⟨247, true, (373421/1000000)⟩, ⟨467, true, (104479/1000000)⟩, ⟨267, true, (20769/125000)⟩, ⟨567, true, (70831/500000)⟩, ⟨136, false, (542047/1000000)⟩, ⟨13, true, (97397/250000)⟩, ⟨136, true, (177807/500000)⟩, ⟨24, true, (414031/1000000)⟩, ⟨146, true, (174463/1000000)⟩, ⟨47, true, (18971/125000)⟩, ⟨56, true, (197179/1000000)⟩, ⟨147, true, (77041/500000)⟩, ⟨149, true, (100551/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨24, false, (2587949520921/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 24, 36, 40, 42, 43, 45, 47, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 40, [17, 40], ⟨135, true, (92689/125000)⟩⟩, ⟨.polynomial 42, [24, 9, 26], ⟨14, true, (437743/1000000)⟩⟩, ⟨.polynomial 55, [57, 10, 5], ⟨15, true, (39211/100000)⟩⟩, ⟨.polynomial 44, [8, 54, 50], ⟨235, true, (352607/1000000)⟩⟩, ⟨.polynomial 45, [19, 8, 42], ⟨478, true, (40673/125000)⟩⟩, ⟨.polynomial 46, [64, 4, 24, 1, 40], ⟨123, true, (117703/500000)⟩⟩, ⟨.polynomial 47, [2, 26, 0, 53, 33], ⟨236, true, (84019/500000)⟩⟩, ⟨.polynomial 6, [56, 27, 7, 54, 34], ⟨346, true, (124841/1000000)⟩⟩]
def state31 : List Endpoint := [⟨346, true, (124841/1000000)⟩, ⟨236, true, (84019/500000)⟩, ⟨123, true, (117703/500000)⟩, ⟨478, true, (40673/125000)⟩, ⟨235, true, (352607/1000000)⟩, ⟨15, true, (39211/100000)⟩, ⟨14, true, (437743/1000000)⟩, ⟨135, true, (92689/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 56, [29, 53, 6, 61, 39], ⟨45, true, (2471/12500)⟩⟩, ⟨.polynomial 8, [67, 35, 63, 11, 43], ⟨129, true, (99409/1000000)⟩⟩, ⟨.polynomial 11, [9, 50, 56, 17, 28], ⟨157, true, (2616/15625)⟩⟩, ⟨.polynomial 62, [25, 50, 61, 36, 23], ⟨127, true, (119631/1000000)⟩⟩, ⟨.polynomial 13, [13, 53, 2, 54, 41], ⟨149, true, (100889/1000000)⟩⟩, ⟨.polynomial 15, [33, 68, 53, 70, 59, 37, 46], ⟨367, true, (34147/200000)⟩⟩, ⟨.polynomial 48, [36, 64, 54, 15, 29, 4, 27], ⟨147, true, (38987/250000)⟩⟩, ⟨.polynomial 49, [36, 35, 67, 34, 71, 9, 43], ⟨26, true, (29287/125000)⟩⟩]
def state32 : List Endpoint := [⟨26, true, (29287/125000)⟩, ⟨147, true, (38987/250000)⟩, ⟨367, true, (34147/200000)⟩, ⟨149, true, (100889/1000000)⟩, ⟨127, true, (119631/1000000)⟩, ⟨157, true, (2616/15625)⟩, ⟨129, true, (99409/1000000)⟩, ⟨45, true, (2471/12500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 50, [7, 36, 60, 35, 72, 15, 44], ⟨56, true, (100109/500000)⟩⟩, ⟨.polynomial 51, [8, 63, 28, 36, 72, 17, 44], ⟨47, true, (153367/1000000)⟩⟩, ⟨.polynomial 57, [1, 64, 35, 37, 73, 38, 45], ⟨67, true, (60971/500000)⟩⟩, ⟨.polynomial 58, [18, 75, 16, 11, 38, 63, 54], ⟨146, true, (175863/1000000)⟩⟩, ⟨.polynomial 19, [41, 9, 22, 75, 78, 31, 54], ⟨257, true, (19507/100000)⟩⟩, ⟨.polynomial 22, [8, 37, 11, 36, 22, 61, 52], ⟨679, true, (1071/10000)⟩⟩, ⟨.polynomial 53, [43, 61, 20, 72, 80, 32, 53], ⟨79, true, (112343/1000000)⟩⟩, ⟨.polynomial 24, [7, 79, 75], ⟨24, true, (52537/125000)⟩⟩]
def state33 : List Endpoint := [⟨24, true, (52537/125000)⟩, ⟨79, true, (112343/1000000)⟩, ⟨679, true, (1071/10000)⟩, ⟨257, true, (19507/100000)⟩, ⟨146, true, (175863/1000000)⟩, ⟨67, true, (60971/500000)⟩, ⟨47, true, (153367/1000000)⟩, ⟨56, true, (100109/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 26, [6, 1, 34], ⟨49, true, (472737/1000000)⟩⟩, ⟨.polynomial 27, [80, 33, 14], ⟨15, true, (392317/1000000)⟩⟩, ⟨.polynomial 54, [81, 3, 35], ⟨59, true, (369223/1000000)⟩⟩, ⟨.polynomial 59, [35, 8, 67], ⟨16, true, (69367/200000)⟩⟩, ⟨.polynomial 28, [21, 79, 75], ⟨235, true, (177019/500000)⟩⟩, ⟨.polynomial 60, [60, 81, 9], ⟨126, false, (37977/62500)⟩⟩, ⟨.polynomial 29, [9, 80, 39], ⟨259, true, (9039/20000)⟩⟩, ⟨.polynomial 30, [19, 47, 71], ⟨126, true, (378783/1000000)⟩⟩]
def state34 : List Endpoint := [⟨126, true, (378783/1000000)⟩, ⟨259, true, (9039/20000)⟩, ⟨126, false, (37977/62500)⟩, ⟨235, true, (177019/500000)⟩, ⟨16, true, (69367/200000)⟩, ⟨59, true, (369223/1000000)⟩, ⟨15, true, (392317/1000000)⟩, ⟨49, true, (472737/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 63, [60, 78, 17], ⟨347, false, (627547/1000000)⟩⟩, ⟨.polynomial 31, [25, 19, 48], ⟨347, true, (80011/200000)⟩⟩, ⟨.polynomial 32, [81, 20, 51], ⟨357, true, (405397/1000000)⟩⟩, ⟨.polynomial 33, [81, 21, 75], ⟨136, true, (71347/200000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (392317/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 89, 93, 21, 0, 31, 65], ⟨136, false, (540967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [75, 90, 94, 22, 13, 39], ⟨469, true, (167741/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [76, 91, 95, 23, 12, 8, 81], ⟨569, true, (91259/500000)⟩⟩]
def state35 : List Endpoint := [⟨569, true, (91259/500000)⟩, ⟨469, true, (167741/1000000)⟩, ⟨136, false, (540967/1000000)⟩, ⟨13, true, (392317/1000000)⟩, ⟨136, true, (71347/200000)⟩, ⟨357, true, (405397/1000000)⟩, ⟨347, true, (80011/200000)⟩, ⟨347, false, (627547/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [76, 32, 96, 46, 95, 5, 51], ⟨567, true, (142203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 30, 49, 96, 25, 92, 9], ⟨267, true, (169113/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [75, 31, 50, 97, 98, 86, 22], ⟨467, true, (26169/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [75, 52, 20, 98, 19, 96, 44], ⟨247, true, (93967/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [75, 24, 12, 96, 74, 34], ⟨269, false, (149271/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [75, 55, 95, 1, 75], ⟨479, false, (407627/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 86, 4, 34, 99, 91, 90], ⟨457, true, (64979/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 87, 5, 35, 48, 34, 8], ⟨479, true, (208419/1000000)⟩⟩]
def state36 : List Endpoint := [⟨479, true, (208419/1000000)⟩, ⟨457, true, (64979/500000)⟩, ⟨479, false, (407627/1000000)⟩, ⟨269, false, (149271/250000)⟩, ⟨247, true, (93967/250000)⟩, ⟨467, true, (26169/250000)⟩, ⟨267, true, (169113/1000000)⟩, ⟨567, true, (142203/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨479, true, (208419/1000000)⟩, ⟨457, true, (64979/500000)⟩, ⟨479, false, (407627/1000000)⟩, ⟨269, false, (149271/250000)⟩, ⟨247, true, (93967/250000)⟩, ⟨467, true, (26169/250000)⟩, ⟨267, true, (169113/1000000)⟩, ⟨567, true, (142203/1000000)⟩, ⟨569, true, (91259/500000)⟩, ⟨136, false, (540967/1000000)⟩, ⟨13, true, (392317/1000000)⟩, ⟨136, true, (71347/200000)⟩, ⟨347, true, (80011/200000)⟩, ⟨347, false, (627547/1000000)⟩, ⟨259, true, (9039/20000)⟩, ⟨126, false, (37977/62500)⟩, ⟨235, true, (177019/500000)⟩, ⟨16, true, (69367/200000)⟩, ⟨24, true, (52537/125000)⟩, ⟨679, true, (1071/10000)⟩, ⟨146, true, (175863/1000000)⟩, ⟨47, true, (153367/1000000)⟩, ⟨56, true, (100109/500000)⟩, ⟨147, true, (38987/250000)⟩, ⟨367, true, (34147/200000)⟩, ⟨149, true, (100889/1000000)⟩, ⟨127, true, (119631/1000000)⟩, ⟨157, true, (2616/15625)⟩, ⟨346, true, (124841/1000000)⟩, ⟨123, true, (117703/500000)⟩, ⟨478, true, (40673/125000)⟩, ⟨135, true, (92689/125000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨24, false, (2587949520921/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 18, 19, 20, 24, 26, 28, 30, 31, 33, 34, 35, 36, 37, 40, 42, 43, 47, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [15, 45, 6, 26, 14, 46, 8], ⟨579, true, (82781/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 20, 56, 7, 64, 18, 60], ⟨17, true, (16567/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [35, 25, 53, 14, 56, 34], ⟨357, false, (307221/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [16, 8, 27, 31, 34, 53, 30], ⟨156, true, (235327/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [36, 0, 15, 56, 66, 14], ⟨36, true, (38723/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [37, 1, 16, 57, 21, 34], ⟨236, true, (169071/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 13, 30, 58, 59, 54, 36], ⟨468, true, (32043/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 52, 31, 58, 38, 3], ⟨157, true, (41983/250000)⟩⟩]
def state37 : List Endpoint := [⟨157, true, (41983/250000)⟩, ⟨468, true, (32043/250000)⟩, ⟨236, true, (169071/1000000)⟩, ⟨36, true, (38723/125000)⟩, ⟨156, true, (235327/1000000)⟩, ⟨357, false, (307221/500000)⟩, ⟨17, true, (16567/125000)⟩, ⟨579, true, (82781/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [13, 53], ⟨124, true, (352263/500000)⟩⟩, ⟨.polynomial 38, [14, 28], ⟨249, true, (359313/500000)⟩⟩, ⟨.polynomial 39, [15, 55], ⟨134, true, (352263/500000)⟩⟩, ⟨.polynomial 40, [18, 56], ⟨135, true, (742053/1000000)⟩⟩, ⟨.polynomial 42, [33, 10, 35], ⟨14, true, (441851/1000000)⟩⟩, ⟨.polynomial 55, [73, 11, 5], ⟨15, true, (98367/250000)⟩⟩, ⟨.polynomial 44, [8, 70, 66], ⟨235, true, (355071/1000000)⟩⟩, ⟨.polynomial 45, [20, 8, 58], ⟨478, true, (40731/125000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (40731/125000)⟩, ⟨235, true, (355071/1000000)⟩, ⟨15, true, (98367/250000)⟩, ⟨14, true, (441851/1000000)⟩, ⟨135, true, (742053/1000000)⟩, ⟨134, true, (352263/500000)⟩, ⟨249, true, (359313/500000)⟩, ⟨124, true, (352263/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 46, [80, 4, 26, 1, 56], ⟨123, true, (7427/31250)⟩⟩, ⟨.polynomial 47, [2, 28, 0, 69, 49], ⟨236, true, (169731/1000000)⟩⟩, ⟨.polynomial 6, [72, 29, 7, 70, 50], ⟨346, true, (6251/50000)⟩⟩, ⟨.polynomial 56, [37, 69, 6, 77, 55], ⟨45, true, (19987/100000)⟩⟩, ⟨.polynomial 8, [83, 45, 79, 11, 59], ⟨129, true, (3979/40000)⟩⟩, ⟨.polynomial 11, [9, 66, 72, 17, 30], ⟨157, true, (6721/40000)⟩⟩, ⟨.polynomial 62, [26, 66, 77, 45, 24], ⟨127, true, (121333/1000000)⟩⟩, ⟨.polynomial 13, [13, 69, 2, 70, 57], ⟨149, true, (101041/1000000)⟩⟩]
def state39 : List Endpoint := [⟨149, true, (101041/1000000)⟩, ⟨127, true, (121333/1000000)⟩, ⟨157, true, (6721/40000)⟩, ⟨129, true, (3979/40000)⟩, ⟨45, true, (19987/100000)⟩, ⟨346, true, (6251/50000)⟩, ⟨236, true, (169731/1000000)⟩, ⟨123, true, (7427/31250)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 15, [35, 84, 69, 86, 75, 46, 62], ⟨367, true, (171321/1000000)⟩⟩, ⟨.polynomial 48, [45, 80, 70, 15, 30, 4, 28], ⟨147, true, (78381/500000)⟩⟩, ⟨.polynomial 49, [44, 37, 83, 36, 87, 9, 59], ⟨26, true, (47581/200000)⟩⟩, ⟨.polynomial 50, [7, 38, 76, 37, 88, 15, 60], ⟨56, true, (201709/1000000)⟩⟩, ⟨.polynomial 51, [8, 79, 29, 38, 88, 17, 60], ⟨47, true, (154129/1000000)⟩⟩, ⟨.polynomial 57, [1, 80, 36, 39, 89, 40, 61], ⟨67, true, (122903/1000000)⟩⟩, ⟨.polynomial 58, [18, 91, 16, 11, 40, 79, 70], ⟨146, true, (44121/250000)⟩⟩, ⟨.polynomial 19, [49, 9, 22, 91, 94, 32, 70], ⟨257, true, (49213/250000)⟩⟩]
def state40 : List Endpoint := [⟨257, true, (49213/250000)⟩, ⟨146, true, (44121/250000)⟩, ⟨67, true, (122903/1000000)⟩, ⟨47, true, (154129/1000000)⟩, ⟨56, true, (201709/1000000)⟩, ⟨26, true, (47581/200000)⟩, ⟨147, true, (78381/500000)⟩, ⟨367, true, (171321/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨257, true, (49213/250000)⟩, ⟨146, true, (44121/250000)⟩, ⟨67, true, (122903/1000000)⟩, ⟨47, true, (154129/1000000)⟩, ⟨56, true, (201709/1000000)⟩, ⟨26, true, (47581/200000)⟩, ⟨147, true, (78381/500000)⟩, ⟨367, true, (171321/1000000)⟩, ⟨149, true, (101041/1000000)⟩, ⟨127, true, (121333/1000000)⟩, ⟨157, true, (6721/40000)⟩, ⟨129, true, (3979/40000)⟩, ⟨346, true, (6251/50000)⟩, ⟨236, true, (169731/1000000)⟩, ⟨123, true, (7427/31250)⟩, ⟨478, true, (40731/125000)⟩, ⟨14, true, (441851/1000000)⟩, ⟨135, true, (742053/1000000)⟩, ⟨249, true, (359313/500000)⟩, ⟨36, true, (38723/125000)⟩, ⟨17, true, (16567/125000)⟩, ⟨579, true, (82781/500000)⟩, ⟨479, true, (208419/1000000)⟩, ⟨457, true, (64979/500000)⟩, ⟨467, true, (26169/250000)⟩, ⟨267, true, (169113/1000000)⟩, ⟨567, true, (142203/1000000)⟩, ⟨24, true, (52537/125000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨24, false, (2587949520921/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 22, 27, 30, 31, 32, 33, 37, 38, 39, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 22, [8, 25, 11, 24, 18, 41, 32], ⟨679, true, (13453/125000)⟩⟩, ⟨.polynomial 53, [28, 41, 17, 52, 60, 23, 33], ⟨79, true, (113591/1000000)⟩⟩, ⟨.polynomial 24, [7, 59, 55], ⟨24, true, (84781/200000)⟩⟩, ⟨.polynomial 26, [6, 1, 25], ⟨49, true, (476139/1000000)⟩⟩, ⟨.polynomial 27, [60, 24, 14], ⟨15, true, (393561/1000000)⟩⟩, ⟨.polynomial 54, [61, 3, 26], ⟨59, true, (372153/1000000)⟩⟩, ⟨.polynomial 59, [26, 8, 47], ⟨16, true, (348439/1000000)⟩⟩, ⟨.polynomial 28, [20, 59, 55], ⟨235, true, (355731/1000000)⟩⟩]
def state41 : List Endpoint := [⟨235, true, (355731/1000000)⟩, ⟨16, true, (348439/1000000)⟩, ⟨59, true, (372153/1000000)⟩, ⟨15, true, (393561/1000000)⟩, ⟨49, true, (476139/1000000)⟩, ⟨24, true, (84781/200000)⟩, ⟨79, true, (113591/1000000)⟩, ⟨679, true, (13453/125000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 60, [40, 61, 9], ⟨126, false, (607011/1000000)⟩⟩, ⟨.polynomial 29, [9, 60, 30], ⟨259, true, (227707/500000)⟩⟩, ⟨.polynomial 30, [19, 35, 51], ⟨126, true, (191723/500000)⟩⟩, ⟨.polynomial 63, [40, 58, 17], ⟨347, false, (626733/1000000)⟩⟩, ⟨.polynomial 31, [24, 19, 36], ⟨347, true, (401017/1000000)⟩⟩, ⟨.polynomial 32, [61, 20, 39], ⟨357, true, (101631/250000)⟩⟩, ⟨.polynomial 33, [61, 21, 55], ⟨136, true, (357321/1000000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (393561/1000000)⟩⟩]
def state42 : List Endpoint := [⟨13, true, (393561/1000000)⟩, ⟨136, true, (357321/1000000)⟩, ⟨357, true, (101631/250000)⟩, ⟨347, true, (401017/1000000)⟩, ⟨347, false, (626733/1000000)⟩, ⟨126, true, (191723/500000)⟩, ⟨259, true, (227707/500000)⟩, ⟨126, false, (607011/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [54, 69, 73, 21, 12, 34], ⟨469, true, (2631/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [55, 70, 74, 22, 11, 7, 60], ⟨569, true, (183419/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [55, 30, 75, 37, 74, 4, 41], ⟨567, true, (14247/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [55, 67, 23, 38, 3, 47], ⟨136, false, (540027/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [54, 30, 40, 76, 25, 72, 9], ⟨267, true, (85409/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [55, 31, 41, 77, 78, 66, 22], ⟨467, true, (104763/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [55, 43, 20, 78, 19, 76, 40], ⟨247, true, (188649/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [55, 24, 12, 76, 54, 34], ⟨269, false, (74557/125000)⟩⟩]
def state43 : List Endpoint := [⟨269, false, (74557/125000)⟩, ⟨247, true, (188649/500000)⟩, ⟨467, true, (104763/1000000)⟩, ⟨267, true, (85409/500000)⟩, ⟨136, false, (540027/1000000)⟩, ⟨567, true, (14247/100000)⟩, ⟨569, true, (183419/1000000)⟩, ⟨469, true, (2631/15625)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [55, 46, 75, 1, 55], ⟨479, false, (406197/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 66, 4, 34, 79, 71, 70], ⟨457, true, (130081/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 67, 5, 35, 44, 34, 9], ⟨479, true, (209121/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 68, 6, 36, 17, 69, 9], ⟨579, true, (83299/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 27, 79, 7, 87, 21, 83], ⟨17, true, (33207/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [58, 35, 76, 16, 79, 57], ⟨357, false, (153407/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [18, 8, 37, 42, 47, 76, 40], ⟨156, true, (235781/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [59, 0, 16, 79, 89, 15], ⟨36, true, (77589/250000)⟩⟩]
def state44 : List Endpoint := [⟨36, true, (77589/250000)⟩, ⟨156, true, (235781/1000000)⟩, ⟨357, false, (153407/250000)⟩, ⟨17, true, (33207/250000)⟩, ⟨579, true, (83299/500000)⟩, ⟨479, true, (209121/1000000)⟩, ⟨457, true, (130081/1000000)⟩, ⟨479, false, (406197/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨36, true, (77589/250000)⟩, ⟨156, true, (235781/1000000)⟩, ⟨357, false, (153407/250000)⟩, ⟨17, true, (33207/250000)⟩, ⟨579, true, (83299/500000)⟩, ⟨479, true, (209121/1000000)⟩, ⟨457, true, (130081/1000000)⟩, ⟨479, false, (406197/1000000)⟩, ⟨269, false, (74557/125000)⟩, ⟨247, true, (188649/500000)⟩, ⟨467, true, (104763/1000000)⟩, ⟨267, true, (85409/500000)⟩, ⟨136, false, (540027/1000000)⟩, ⟨567, true, (14247/100000)⟩, ⟨13, true, (393561/1000000)⟩, ⟨136, true, (357321/1000000)⟩, ⟨235, true, (355731/1000000)⟩, ⟨24, true, (84781/200000)⟩, ⟨679, true, (13453/125000)⟩, ⟨146, true, (44121/250000)⟩, ⟨47, true, (154129/1000000)⟩, ⟨56, true, (201709/1000000)⟩, ⟨147, true, (78381/500000)⟩, ⟨367, true, (171321/1000000)⟩, ⟨149, true, (101041/1000000)⟩, ⟨123, true, (7427/31250)⟩, ⟨478, true, (40731/125000)⟩, ⟨135, true, (742053/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨24, false, (2587949520921/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 24, 29, 31, 33, 35, 36, 38, 39, 40, 46, 47, 49, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [28, 1, 15, 48, 16, 25], ⟨236, true, (85119/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 14, 24, 49, 50, 45, 27], ⟨468, true, (128289/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 43, 25, 49, 29, 3], ⟨157, true, (42099/250000)⟩⟩, ⟨.polynomial 37, [13, 44], ⟨124, true, (704613/1000000)⟩⟩, ⟨.polynomial 38, [14, 22], ⟨249, true, (719237/1000000)⟩⟩, ⟨.polynomial 39, [15, 46], ⟨134, true, (704613/1000000)⟩⟩, ⟨.polynomial 40, [19, 47], ⟨135, true, (9279/12500)⟩⟩, ⟨.polynomial 42, [27, 10, 29], ⟨14, true, (443719/1000000)⟩⟩]
def state45 : List Endpoint := [⟨14, true, (443719/1000000)⟩, ⟨135, true, (9279/12500)⟩, ⟨134, true, (704613/1000000)⟩, ⟨249, true, (719237/1000000)⟩, ⟨124, true, (704613/1000000)⟩, ⟨157, true, (42099/250000)⟩, ⟨468, true, (128289/1000000)⟩, ⟨236, true, (85119/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 55, [64, 11, 5], ⟨15, true, (24639/62500)⟩⟩, ⟨.polynomial 44, [8, 61, 57], ⟨235, true, (178119/500000)⟩⟩, ⟨.polynomial 45, [20, 8, 49], ⟨478, true, (81513/250000)⟩⟩, ⟨.polynomial 46, [71, 4, 25, 1, 47], ⟨123, true, (746/3125)⟩⟩, ⟨.polynomial 47, [2, 27, 0, 60, 40], ⟨236, true, (170557/1000000)⟩⟩, ⟨.polynomial 6, [63, 28, 7, 61, 41], ⟨346, true, (15639/125000)⟩⟩, ⟨.polynomial 56, [31, 60, 6, 68, 46], ⟨45, true, (200973/1000000)⟩⟩, ⟨.polynomial 8, [74, 39, 70, 11, 50], ⟨129, true, (6219/62500)⟩⟩]
def state46 : List Endpoint := [⟨129, true, (6219/62500)⟩, ⟨45, true, (200973/1000000)⟩, ⟨346, true, (15639/125000)⟩, ⟨236, true, (170557/1000000)⟩, ⟨123, true, (746/3125)⟩, ⟨478, true, (81513/250000)⟩, ⟨235, true, (178119/500000)⟩, ⟨15, true, (24639/62500)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 11, [9, 57, 63, 17, 28], ⟨157, true, (84221/500000)⟩⟩, ⟨.polynomial 62, [26, 57, 68, 39, 24], ⟨127, true, (61137/500000)⟩⟩, ⟨.polynomial 13, [13, 60, 2, 61, 48], ⟨149, true, (101121/1000000)⟩⟩, ⟨.polynomial 15, [34, 75, 60, 77, 66, 40, 53], ⟨367, true, (85807/500000)⟩⟩, ⟨.polynomial 48, [39, 71, 61, 15, 30, 4, 28], ⟨147, true, (78569/500000)⟩⟩, ⟨.polynomial 49, [38, 36, 74, 35, 78, 9, 50], ⟨26, true, (239901/1000000)⟩⟩, ⟨.polynomial 50, [7, 37, 67, 36, 79, 15, 51], ⟨56, true, (50613/250000)⟩⟩, ⟨.polynomial 51, [8, 70, 29, 37, 79, 17, 51], ⟨47, true, (30899/200000)⟩⟩]
def state47 : List Endpoint := [⟨47, true, (30899/200000)⟩, ⟨56, true, (50613/250000)⟩, ⟨26, true, (239901/1000000)⟩, ⟨147, true, (78569/500000)⟩, ⟨367, true, (85807/500000)⟩, ⟨149, true, (101121/1000000)⟩, ⟨127, true, (61137/500000)⟩, ⟨157, true, (84221/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 57, [1, 71, 37, 38, 80, 39, 52], ⟨67, true, (24673/200000)⟩⟩, ⟨.polynomial 58, [18, 82, 16, 11, 39, 70, 61], ⟨146, true, (88397/500000)⟩⟩, ⟨.polynomial 19, [43, 9, 22, 82, 85, 32, 61], ⟨257, true, (98959/500000)⟩⟩, ⟨.polynomial 22, [8, 38, 11, 37, 22, 68, 59], ⟨679, true, (53957/500000)⟩⟩, ⟨.polynomial 53, [45, 68, 20, 79, 87, 33, 60], ⟨79, true, (114247/1000000)⟩⟩, ⟨.polynomial 24, [7, 86, 82], ⟨24, true, (425901/1000000)⟩⟩, ⟨.polynomial 26, [6, 1, 35], ⟨49, true, (477863/1000000)⟩⟩, ⟨.polynomial 27, [87, 34, 14], ⟨15, true, (39427/100000)⟩⟩]
def state48 : List Endpoint := [⟨15, true, (39427/100000)⟩, ⟨49, true, (477863/1000000)⟩, ⟨24, true, (425901/1000000)⟩, ⟨79, true, (114247/1000000)⟩, ⟨679, true, (53957/500000)⟩, ⟨257, true, (98959/500000)⟩, ⟨146, true, (88397/500000)⟩, ⟨67, true, (24673/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 54, [88, 3, 36], ⟨59, true, (74769/200000)⟩⟩, ⟨.polynomial 59, [36, 8, 74], ⟨16, true, (349193/1000000)⟩⟩, ⟨.polynomial 28, [21, 86, 82], ⟨235, true, (356557/1000000)⟩⟩, ⟨.polynomial 60, [67, 88, 9], ⟨126, false, (606701/1000000)⟩⟩, ⟨.polynomial 29, [9, 87, 40], ⟨259, true, (114379/250000)⟩⟩, ⟨.polynomial 30, [19, 48, 78], ⟨126, true, (96523/250000)⟩⟩, ⟨.polynomial 63, [67, 85, 17], ⟨347, false, (626357/1000000)⟩⟩, ⟨.polynomial 31, [25, 19, 49], ⟨347, true, (401489/1000000)⟩⟩]
def state49 : List Endpoint := [⟨347, true, (401489/1000000)⟩, ⟨347, false, (626357/1000000)⟩, ⟨126, true, (96523/250000)⟩, ⟨259, true, (114379/250000)⟩, ⟨126, false, (606701/1000000)⟩, ⟨235, true, (356557/1000000)⟩, ⟨16, true, (349193/1000000)⟩, ⟨59, true, (74769/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨347, true, (401489/1000000)⟩, ⟨347, false, (626357/1000000)⟩, ⟨126, true, (96523/250000)⟩, ⟨259, true, (114379/250000)⟩, ⟨126, false, (606701/1000000)⟩, ⟨235, true, (356557/1000000)⟩, ⟨16, true, (349193/1000000)⟩, ⟨59, true, (74769/200000)⟩, ⟨15, true, (39427/100000)⟩, ⟨49, true, (477863/1000000)⟩, ⟨24, true, (425901/1000000)⟩, ⟨79, true, (114247/1000000)⟩, ⟨679, true, (53957/500000)⟩, ⟨146, true, (88397/500000)⟩, ⟨47, true, (30899/200000)⟩, ⟨56, true, (50613/250000)⟩, ⟨26, true, (239901/1000000)⟩, ⟨147, true, (78569/500000)⟩, ⟨367, true, (85807/500000)⟩, ⟨149, true, (101121/1000000)⟩, ⟨127, true, (61137/500000)⟩, ⟨157, true, (84221/500000)⟩, ⟨129, true, (6219/62500)⟩, ⟨346, true, (15639/125000)⟩, ⟨123, true, (746/3125)⟩, ⟨478, true, (81513/250000)⟩, ⟨135, true, (9279/12500)⟩, ⟨249, true, (719237/1000000)⟩, ⟨36, true, (77589/250000)⟩, ⟨17, true, (33207/250000)⟩, ⟨579, true, (83299/500000)⟩, ⟨479, true, (209121/1000000)⟩, ⟨457, true, (130081/1000000)⟩, ⟨567, true, (14247/100000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨24, false, (2587949520921/3921875000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 33, 35, 40, 43, 44, 45, 46, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 32, [54, 18, 33], ⟨357, true, (101771/250000)⟩⟩, ⟨.polynomial 33, [54, 19, 48], ⟨136, true, (178807/500000)⟩⟩, ⟨.polynomial 36, [10], ⟨13, true, (39427/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [47, 62, 66, 19, 12, 30], ⟨469, true, (84357/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [48, 63, 67, 20, 11, 7, 53], ⟨569, true, (91977/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [48, 28, 68, 33, 67, 4, 37], ⟨567, true, (71303/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [48, 60, 21, 34, 3, 40], ⟨136, false, (539209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [47, 28, 36, 69, 23, 65, 9], ⟨267, true, (171791/1000000)⟩⟩]
def state50 : List Endpoint := [⟨267, true, (171791/1000000)⟩, ⟨136, false, (539209/1000000)⟩, ⟨567, true, (71303/500000)⟩, ⟨569, true, (91977/500000)⟩, ⟨469, true, (84357/500000)⟩, ⟨13, true, (39427/100000)⟩, ⟨136, true, (178807/500000)⟩, ⟨357, true, (101771/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 29, 37, 70, 71, 59, 21], ⟨467, true, (104807/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [48, 39, 20, 71, 19, 69, 36], ⟨247, true, (75623/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [48, 23, 12, 69, 47, 32], ⟨269, false, (596143/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [48, 42, 68, 1, 48], ⟨479, false, (20269/50000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [16, 59, 4, 32, 72, 64, 63], ⟨457, true, (130149/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 60, 5, 33, 40, 32, 9], ⟨479, true, (209493/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [18, 61, 6, 34, 17, 62, 9], ⟨579, true, (83603/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [4, 27, 72, 7, 80, 21, 76], ⟨17, true, (66483/500000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (66483/500000)⟩, ⟨579, true, (83603/500000)⟩, ⟨479, true, (209493/1000000)⟩, ⟨457, true, (130149/1000000)⟩, ⟨479, false, (20269/50000)⟩, ⟨269, false, (596143/1000000)⟩, ⟨247, true, (75623/200000)⟩, ⟨467, true, (104807/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [51, 33, 69, 16, 72, 50], ⟨357, false, (153313/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [18, 8, 35, 40, 43, 69, 38], ⟨156, true, (118013/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [52, 0, 16, 72, 82, 15], ⟨36, true, (77663/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [53, 1, 17, 73, 24, 43], ⟨236, true, (85403/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 14, 38, 74, 75, 70, 45], ⟨468, true, (64171/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 68, 39, 74, 47, 3], ⟨157, true, (8437/50000)⟩⟩, ⟨.polynomial 37, [13, 69], ⟨124, true, (704657/1000000)⟩⟩, ⟨.polynomial 38, [14, 35], ⟨249, true, (719571/1000000)⟩⟩]
def state52 : List Endpoint := [⟨249, true, (719571/1000000)⟩, ⟨124, true, (704657/1000000)⟩, ⟨157, true, (8437/50000)⟩, ⟨468, true, (64171/500000)⟩, ⟨236, true, (85403/500000)⟩, ⟨36, true, (77663/250000)⟩, ⟨156, true, (118013/500000)⟩, ⟨357, false, (153313/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨249, true, (719571/1000000)⟩, ⟨124, true, (704657/1000000)⟩, ⟨157, true, (8437/50000)⟩, ⟨468, true, (64171/500000)⟩, ⟨236, true, (85403/500000)⟩, ⟨36, true, (77663/250000)⟩, ⟨156, true, (118013/500000)⟩, ⟨17, true, (66483/500000)⟩, ⟨579, true, (83603/500000)⟩, ⟨479, true, (209493/1000000)⟩, ⟨457, true, (130149/1000000)⟩, ⟨479, false, (20269/50000)⟩, ⟨269, false, (596143/1000000)⟩, ⟨247, true, (75623/200000)⟩, ⟨467, true, (104807/1000000)⟩, ⟨267, true, (171791/1000000)⟩, ⟨136, false, (539209/1000000)⟩, ⟨567, true, (71303/500000)⟩, ⟨13, true, (39427/100000)⟩, ⟨136, true, (178807/500000)⟩, ⟨24, true, (425901/1000000)⟩, ⟨146, true, (88397/500000)⟩, ⟨47, true, (30899/200000)⟩, ⟨56, true, (50613/250000)⟩, ⟨147, true, (78569/500000)⟩, ⟨149, true, (101121/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 34, 37, 38, 39, 41, 43, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 39, [14, 38], ⟨134, true, (704657/1000000)⟩⟩, ⟨.polynomial 40, [18, 39], ⟨135, true, (92807/125000)⟩⟩, ⟨.polynomial 42, [24, 9, 26], ⟨14, true, (444599/1000000)⟩⟩, ⟨.polynomial 55, [56, 10, 5], ⟨15, true, (197353/500000)⟩⟩, ⟨.polynomial 44, [8, 53, 49], ⟨235, true, (178403/500000)⟩⟩, ⟨.polynomial 45, [19, 8, 41], ⟨478, true, (326149/1000000)⟩⟩, ⟨.polynomial 46, [63, 4, 24, 1, 40], ⟨123, true, (119639/500000)⟩⟩, ⟨.polynomial 47, [2, 26, 0, 52, 33], ⟨236, true, (170967/1000000)⟩⟩]
def state53 : List Endpoint := [⟨236, true, (170967/1000000)⟩, ⟨123, true, (119639/500000)⟩, ⟨478, true, (326149/1000000)⟩, ⟨235, true, (178403/500000)⟩, ⟨15, true, (197353/500000)⟩, ⟨14, true, (444599/1000000)⟩, ⟨135, true, (92807/125000)⟩, ⟨134, true, (704657/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 6, [55, 27, 7, 53, 34], ⟨346, true, (62579/500000)⟩⟩, ⟨.polynomial 56, [29, 52, 6, 60, 39], ⟨45, true, (40307/200000)⟩⟩, ⟨.polynomial 8, [66, 35, 62, 11, 43], ⟨129, true, (99519/1000000)⟩⟩, ⟨.polynomial 11, [9, 49, 55, 17, 27], ⟨157, true, (168763/1000000)⟩⟩, ⟨.polynomial 62, [25, 49, 60, 36, 23], ⟨127, true, (61397/500000)⟩⟩, ⟨.polynomial 13, [13, 52, 2, 53, 41], ⟨149, true, (25291/250000)⟩⟩, ⟨.polynomial 15, [33, 67, 52, 69, 58, 37, 46], ⟨367, true, (2147/12500)⟩⟩, ⟨.polynomial 48, [36, 63, 53, 15, 29, 4, 27], ⟨147, true, (157331/1000000)⟩⟩]
def state54 : List Endpoint := [⟨147, true, (157331/1000000)⟩, ⟨367, true, (2147/12500)⟩, ⟨149, true, (25291/250000)⟩, ⟨127, true, (61397/500000)⟩, ⟨157, true, (168763/1000000)⟩, ⟨129, true, (99519/1000000)⟩, ⟨45, true, (40307/200000)⟩, ⟨346, true, (62579/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 49, [36, 35, 66, 34, 70, 9, 43], ⟨26, true, (7531/31250)⟩⟩, ⟨.polynomial 50, [7, 36, 59, 35, 71, 15, 44], ⟨56, true, (202839/1000000)⟩⟩, ⟨.polynomial 51, [8, 62, 28, 36, 71, 17, 44], ⟨47, true, (30939/200000)⟩⟩, ⟨.polynomial 57, [1, 63, 36, 37, 72, 38, 45], ⟨67, true, (61807/500000)⟩⟩, ⟨.polynomial 58, [18, 74, 16, 11, 38, 62, 54], ⟨146, true, (176973/1000000)⟩⟩, ⟨.polynomial 22, [7, 36, 10, 35, 21, 59, 51], ⟨679, true, (108077/1000000)⟩⟩, ⟨.polynomial 53, [42, 59, 19, 70, 78, 31, 52], ⟨79, true, (3581/31250)⟩⟩, ⟨.polynomial 24, [6, 77, 73], ⟨24, true, (26687/62500)⟩⟩]
def state55 : List Endpoint := [⟨24, true, (26687/62500)⟩, ⟨79, true, (3581/31250)⟩, ⟨679, true, (108077/1000000)⟩, ⟨146, true, (176973/1000000)⟩, ⟨67, true, (61807/500000)⟩, ⟨47, true, (30939/200000)⟩, ⟨56, true, (202839/1000000)⟩, ⟨26, true, (7531/31250)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 27, [77, 31, 12], ⟨15, true, (394729/1000000)⟩⟩, ⟨.polynomial 59, [32, 5, 63], ⟨16, true, (17479/50000)⟩⟩, ⟨.polynomial 28, [18, 75, 71], ⟨235, true, (356967/1000000)⟩⟩, ⟨.polynomial 60, [57, 77, 6], ⟨126, false, (303261/500000)⟩⟩, ⟨.polynomial 30, [15, 43, 66], ⟨126, true, (77517/200000)⟩⟩, ⟨.polynomial 63, [56, 73, 13], ⟨347, false, (156541/250000)⟩⟩, ⟨.polynomial 31, [21, 15, 44], ⟨347, true, (16069/40000)⟩⟩, ⟨.polynomial 32, [76, 16, 48], ⟨357, true, (203683/500000)⟩⟩]
def state56 : List Endpoint := [⟨357, true, (203683/500000)⟩, ⟨347, true, (16069/40000)⟩, ⟨347, false, (156541/250000)⟩, ⟨126, true, (77517/200000)⟩, ⟨126, false, (303261/500000)⟩, ⟨235, true, (356967/1000000)⟩, ⟨16, true, (17479/50000)⟩, ⟨15, true, (394729/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 33, [76, 17, 70], ⟨136, true, (1118/3125)⟩⟩, ⟨.polynomial 36, [8], ⟨13, true, (394729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [69, 25, 88, 39, 87, 2, 44], ⟨567, true, (142677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [69, 80, 17, 40, 1, 61], ⟨136, false, (538773/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 24, 43, 89, 19, 85, 7], ⟨267, true, (2693/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 25, 44, 90, 91, 79, 16], ⟨467, true, (1638/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 46, 15, 91, 14, 89, 38], ⟨247, true, (189287/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [69, 18, 10, 89, 68, 28], ⟨269, false, (297981/500000)⟩⟩]
def state57 : List Endpoint := [⟨269, false, (297981/500000)⟩, ⟨247, true, (189287/500000)⟩, ⟨467, true, (1638/15625)⟩, ⟨267, true, (2693/15625)⟩, ⟨136, false, (538773/1000000)⟩, ⟨567, true, (142677/1000000)⟩, ⟨13, true, (394729/1000000)⟩, ⟨136, true, (1118/3125)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨269, false, (297981/500000)⟩, ⟨247, true, (189287/500000)⟩, ⟨467, true, (1638/15625)⟩, ⟨267, true, (2693/15625)⟩, ⟨136, false, (538773/1000000)⟩, ⟨567, true, (142677/1000000)⟩, ⟨13, true, (394729/1000000)⟩, ⟨136, true, (1118/3125)⟩, ⟨347, true, (16069/40000)⟩, ⟨347, false, (156541/250000)⟩, ⟨126, false, (303261/500000)⟩, ⟨235, true, (356967/1000000)⟩, ⟨16, true, (17479/50000)⟩, ⟨24, true, (26687/62500)⟩, ⟨679, true, (108077/1000000)⟩, ⟨146, true, (176973/1000000)⟩, ⟨47, true, (30939/200000)⟩, ⟨56, true, (202839/1000000)⟩, ⟨147, true, (157331/1000000)⟩, ⟨367, true, (2147/12500)⟩, ⟨149, true, (25291/250000)⟩, ⟨127, true, (61397/500000)⟩, ⟨157, true, (168763/1000000)⟩, ⟨346, true, (62579/500000)⟩, ⟨123, true, (119639/500000)⟩, ⟨478, true, (326149/1000000)⟩, ⟨135, true, (92807/125000)⟩, ⟨479, true, (209493/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 16, 18, 19, 21, 22, 24, 25, 26, 27, 28, 31, 33, 34, 38, 49, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [31, 27, 49, 1, 31], ⟨479, false, (404921/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [11, 40, 4, 22, 53, 45, 44], ⟨457, true, (32547/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [2, 16, 51, 5, 59, 14, 55], ⟨17, true, (133039/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [32, 21, 48, 11, 51, 31], ⟨357, false, (613059/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [13, 6, 23, 27, 30, 48, 26], ⟨156, true, (14761/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [33, 0, 12, 51, 61, 11], ⟨36, true, (31081/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [34, 1, 13, 52, 17, 30], ⟨236, true, (42773/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 12, 26, 53, 54, 49, 32], ⟨468, true, (8023/62500)⟩⟩]
def state58 : List Endpoint := [⟨468, true, (8023/62500)⟩, ⟨236, true, (42773/250000)⟩, ⟨36, true, (31081/100000)⟩, ⟨156, true, (14761/62500)⟩, ⟨357, false, (613059/1000000)⟩, ⟨17, true, (133039/1000000)⟩, ⟨457, true, (32547/250000)⟩, ⟨479, false, (404921/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 47, 27, 53, 34, 3], ⟨157, true, (84463/500000)⟩⟩, ⟨.polynomial 37, [11, 48], ⟨124, true, (352341/500000)⟩⟩, ⟨.polynomial 38, [12, 24], ⟨249, true, (719759/1000000)⟩⟩, ⟨.polynomial 39, [13, 50], ⟨134, true, (352341/500000)⟩⟩, ⟨.polynomial 40, [17, 51], ⟨135, true, (742527/1000000)⟩⟩, ⟨.polynomial 42, [29, 10, 31], ⟨14, true, (89013/200000)⟩⟩, ⟨.polynomial 55, [68, 11, 5], ⟨15, true, (78993/200000)⟩⟩, ⟨.polynomial 44, [8, 65, 61], ⟨235, true, (89273/250000)⟩⟩]
def state59 : List Endpoint := [⟨235, true, (89273/250000)⟩, ⟨15, true, (78993/200000)⟩, ⟨14, true, (89013/200000)⟩, ⟨135, true, (742527/1000000)⟩, ⟨134, true, (352341/500000)⟩, ⟨249, true, (719759/1000000)⟩, ⟨124, true, (352341/500000)⟩, ⟨157, true, (84463/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 45, [18, 8, 53], ⟨478, true, (1631/5000)⟩⟩, ⟨.polynomial 46, [75, 4, 23, 1, 52], ⟨123, true, (239601/1000000)⟩⟩, ⟨.polynomial 47, [2, 25, 0, 64, 46], ⟨236, true, (171177/1000000)⟩⟩, ⟨.polynomial 6, [67, 26, 7, 65, 47], ⟨346, true, (125181/1000000)⟩⟩, ⟨.polynomial 56, [33, 64, 6, 72, 52], ⟨45, true, (201837/1000000)⟩⟩, ⟨.polynomial 8, [78, 41, 74, 11, 55], ⟨129, true, (12441/125000)⟩⟩, ⟨.polynomial 11, [9, 61, 67, 17, 26], ⟨157, true, (84469/500000)⟩⟩, ⟨.polynomial 62, [24, 61, 72, 41, 22], ⟨127, true, (123083/1000000)⟩⟩]
def state60 : List Endpoint := [⟨127, true, (123083/1000000)⟩, ⟨157, true, (84469/500000)⟩, ⟨129, true, (12441/125000)⟩, ⟨45, true, (201837/1000000)⟩, ⟨346, true, (125181/1000000)⟩, ⟨236, true, (171177/1000000)⟩, ⟨123, true, (239601/1000000)⟩, ⟨478, true, (1631/5000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 13, [13, 64, 2, 65, 54], ⟨149, true, (25297/250000)⟩⟩, ⟨.polynomial 15, [32, 79, 64, 81, 70, 42, 58], ⟨367, true, (34367/200000)⟩⟩, ⟨.polynomial 48, [41, 75, 65, 15, 28, 4, 26], ⟨147, true, (78721/500000)⟩⟩, ⟨.polynomial 49, [40, 34, 78, 33, 82, 9, 56], ⟨26, true, (241591/1000000)⟩⟩, ⟨.polynomial 50, [7, 35, 71, 34, 83, 15, 57], ⟨56, true, (50763/250000)⟩⟩, ⟨.polynomial 57, [0, 74, 34, 35, 83, 36, 57], ⟨67, true, (123759/1000000)⟩⟩, ⟨.polynomial 58, [17, 85, 15, 10, 36, 73, 65], ⟨146, true, (44269/250000)⟩⟩, ⟨.polynomial 22, [6, 34, 9, 33, 20, 70, 63], ⟨679, true, (108171/1000000)⟩⟩]
def state61 : List Endpoint := [⟨679, true, (108171/1000000)⟩, ⟨146, true, (44269/250000)⟩, ⟨67, true, (123759/1000000)⟩, ⟨56, true, (50763/250000)⟩, ⟨26, true, (241591/1000000)⟩, ⟨147, true, (78721/500000)⟩, ⟨367, true, (34367/200000)⟩, ⟨149, true, (25297/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨679, true, (108171/1000000)⟩, ⟨146, true, (44269/250000)⟩, ⟨67, true, (123759/1000000)⟩, ⟨56, true, (50763/250000)⟩, ⟨26, true, (241591/1000000)⟩, ⟨147, true, (78721/500000)⟩, ⟨367, true, (34367/200000)⟩, ⟨149, true, (25297/250000)⟩, ⟨127, true, (123083/1000000)⟩, ⟨157, true, (84469/500000)⟩, ⟨129, true, (12441/125000)⟩, ⟨346, true, (125181/1000000)⟩, ⟨236, true, (171177/1000000)⟩, ⟨123, true, (239601/1000000)⟩, ⟨478, true, (1631/5000)⟩, ⟨135, true, (742527/1000000)⟩, ⟨36, true, (31081/100000)⟩, ⟨17, true, (133039/1000000)⟩, ⟨457, true, (32547/250000)⟩, ⟨467, true, (1638/15625)⟩, ⟨267, true, (2693/15625)⟩, ⟨567, true, (142677/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6464128163/7875125000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 19, 26, 29, 30, 34, 35, 37, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 27, [46, 17, 9], ⟨15, true, (394977/1000000)⟩⟩, ⟨.polynomial 59, [18, 3, 33], ⟨16, true, (174899/500000)⟩⟩, ⟨.polynomial 28, [14, 45, 41], ⟨235, true, (357177/1000000)⟩⟩, ⟨.polynomial 30, [11, 23, 35], ⟨126, true, (77687/200000)⟩⟩, ⟨.polynomial 63, [27, 42, 9], ⟨347, false, (626053/1000000)⟩⟩, ⟨.polynomial 31, [16, 11, 24], ⟨347, true, (50231/125000)⟩⟩, ⟨.polynomial 32, [45, 12, 27], ⟨357, true, (50939/125000)⟩⟩, ⟨.polynomial 33, [45, 13, 39], ⟨136, true, (71567/200000)⟩⟩]
def state62 : List Endpoint := [⟨136, true, (71567/200000)⟩, ⟨357, true, (50939/125000)⟩, ⟨347, true, (50231/125000)⟩, ⟨347, false, (626053/1000000)⟩, ⟨126, true, (77687/200000)⟩, ⟨235, true, (357177/1000000)⟩, ⟨16, true, (174899/500000)⟩, ⟨15, true, (394977/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 36, [7], ⟨13, true, (394977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [39, 20, 56, 25, 55, 2, 27], ⟨567, true, (28543/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [39, 49, 13, 26, 1, 32], ⟨136, false, (269267/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [38, 20, 28, 57, 15, 54, 7], ⟨267, true, (34533/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 21, 29, 58, 59, 48, 13], ⟨467, true, (104847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [39, 14, 9, 57, 38, 23], ⟨269, false, (297929/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [0, 14, 56, 2, 63, 12, 59], ⟨17, true, (3327/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [38, 20, 53, 9, 56, 37], ⟨357, false, (153237/250000)⟩⟩]
def state63 : List Endpoint := [⟨357, false, (153237/250000)⟩, ⟨17, true, (3327/25000)⟩, ⟨269, false, (297929/500000)⟩, ⟨467, true, (104847/1000000)⟩, ⟨267, true, (34533/200000)⟩, ⟨136, false, (269267/500000)⟩, ⟨567, true, (28543/200000)⟩, ⟨13, true, (394977/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [11, 3, 22, 27, 31, 53, 25], ⟨156, true, (236259/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [39, 0, 9, 56, 14, 30], ⟨236, true, (85621/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [2, 8, 24, 57, 58, 53, 32], ⟨468, true, (64191/500000)⟩⟩, ⟨.polynomial 37, [6, 51], ⟨124, true, (704697/1000000)⟩⟩, ⟨.polynomial 38, [7, 20], ⟨249, true, (179967/250000)⟩⟩, ⟨.polynomial 39, [8, 53], ⟨134, true, (704697/1000000)⟩⟩, ⟨.polynomial 40, [12, 54], ⟨135, true, (148513/200000)⟩⟩, ⟨.polynomial 44, [5, 66, 62], ⟨235, true, (178621/500000)⟩⟩]
def state64 : List Endpoint := [⟨235, true, (178621/500000)⟩, ⟨135, true, (148513/200000)⟩, ⟨134, true, (704697/1000000)⟩, ⟨249, true, (179967/250000)⟩, ⟨124, true, (704697/1000000)⟩, ⟨468, true, (64191/500000)⟩, ⟨236, true, (85621/500000)⟩, ⟨156, true, (236259/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨235, true, (178621/500000)⟩, ⟨135, true, (148513/200000)⟩, ⟨134, true, (704697/1000000)⟩, ⟨249, true, (179967/250000)⟩, ⟨124, true, (704697/1000000)⟩, ⟨468, true, (64191/500000)⟩, ⟨156, true, (236259/1000000)⟩, ⟨17, true, (3327/25000)⟩, ⟨467, true, (104847/1000000)⟩, ⟨267, true, (34533/200000)⟩, ⟨136, false, (269267/500000)⟩, ⟨567, true, (28543/200000)⟩, ⟨13, true, (394977/1000000)⟩, ⟨136, true, (71567/200000)⟩, ⟨56, true, (50763/250000)⟩, ⟨149, true, (25297/250000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (658861/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 15, 16, 27, 31, 46, 48, 50, 51, 52, 53, 55, 56, 57, 58, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 45, [8, 5, 22], ⟨478, true, (326229/1000000)⟩⟩, ⟨.polynomial 46, [37, 2, 13, 1, 22], ⟨123, true, (119887/500000)⟩⟩, ⟨.polynomial 47, [2, 15, 0, 29, 18], ⟨236, true, (171287/1000000)⟩⟩, ⟨.polynomial 8, [38, 18, 34, 7, 23], ⟨129, true, (99533/1000000)⟩⟩, ⟨.polynomial 11, [5, 27, 30, 10, 14], ⟨157, true, (84517/500000)⟩⟩, ⟨.polynomial 13, [8, 29, 1, 30, 22], ⟨149, true, (50601/500000)⟩⟩, ⟨.polynomial 15, [19, 38, 29, 40, 32, 20, 25], ⟨367, true, (42969/250000)⟩⟩, ⟨.polynomial 22, [1, 16, 3, 15, 10, 30, 25], ⟨679, true, (108223/1000000)⟩⟩]
def state65 : List Endpoint := [⟨679, true, (108223/1000000)⟩, ⟨367, true, (42969/250000)⟩, ⟨149, true, (50601/500000)⟩, ⟨157, true, (84517/500000)⟩, ⟨129, true, (99533/1000000)⟩, ⟨236, true, (171287/1000000)⟩, ⟨123, true, (119887/500000)⟩, ⟨478, true, (326229/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 27, [40, 15, 3], ⟨15, true, (197557/500000)⟩⟩, ⟨.polynomial 28, [6, 39, 36], ⟨235, true, (357287/1000000)⟩⟩, ⟨.polynomial 64, [19, 39, 2], ⟨269, true, (5842/15625)⟩⟩, ⟨.polynomial 32, [38, 4, 22], ⟨357, true, (407591/1000000)⟩⟩, ⟨.polynomial 33, [38, 5, 35], ⟨136, true, (89469/250000)⟩⟩, ⟨.polynomial 36, [4], ⟨13, true, (197557/500000)⟩⟩, ⟨.polynomial 65, [16], ⟨145, false, (295303/1000000)⟩⟩, ⟨.polynomial 66, [16], ⟨345, false, (51487/200000)⟩⟩]
def state66 : List Endpoint := [⟨345, false, (51487/200000)⟩, ⟨145, false, (295303/1000000)⟩, ⟨13, true, (197557/500000)⟩, ⟨136, true, (89469/250000)⟩, ⟨357, true, (407591/1000000)⟩, ⟨269, true, (5842/15625)⟩, ⟨235, true, (357287/1000000)⟩, ⟨15, true, (197557/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-197557/500000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-357287/1000000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-179967/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [((-148513/200000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor5 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-704697/1000000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-89469/250000),[])]
def factor7 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-326229/1000000),[])]
def factor8 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-5842/15625),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-407591/1000000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (197557/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((197557/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (357287/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((357287/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (179967/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((179967/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (51487/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((51487/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (295303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((295303/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (89469/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((89469/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (326229/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((326229/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (5842/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((5842/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (407591/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((407591/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(85141/200000)), ((31/251),(64901/125000)), ((659003/1000000),(220/251)), ((615793/1000000),(220/251)), ((659003/1000000),(220/251)), ((615793/1000000),(220/251)), ((497393/1000000),(156699/200000)), ((188739/500000),(85737/125000)), ((43301/200000),(58613/125000)), ((89223/200000),(176283/250000)), ((813157/1000000),1), ((31/251),(230059/500000)), ((31/251),(75571/200000)), ((155207/200000),1)]

def box0 : Box := [((31/251),(85141/200000)), ((31/251),(64901/125000)), ((658861/1000000),(220/251)), ((615793/1000000),(220/251)), ((658983/1000000),(220/251)), ((76967/125000),(220/251)), ((62161/125000),(156699/200000)), ((377371/1000000),(342957/500000)), ((43301/200000),(1173/2500)), ((89223/200000),(176283/250000)), ((162607/200000),1), ((31/251),(230059/500000)), ((31/251),(377879/1000000)), ((387989/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(85141/200000)⟩, ⟨1,1,false,(64901/125000)⟩, ⟨2,12,false,(377879/1000000)⟩, ⟨3,10,true,(162607/200000)⟩, ⟨4,4,true,(658983/1000000)⟩, ⟨5,3,true,(615793/1000000)⟩, ⟨6,7,true,(377371/1000000)⟩, ⟨7,11,false,(230059/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(85141/200000)), ((31/251),(64901/125000)), ((658983/1000000),(220/251)), ((615793/1000000),(220/251)), ((659003/1000000),(220/251)), ((615793/1000000),(220/251)), ((497393/1000000),(156699/200000)), ((377371/1000000),(85737/125000)), ((43301/200000),(58613/125000)), ((89223/200000),(176283/250000)), ((813139/1000000),1), ((31/251),(230059/500000)), ((31/251),(75571/200000)), ((387989/500000),1)]
def cutGroup1 : List Cut := [⟨8,7,false,(85737/125000)⟩, ⟨9,6,true,(497393/1000000)⟩, ⟨10,8,false,(58613/125000)⟩, ⟨11,5,true,(615793/1000000)⟩, ⟨12,2,true,(658983/1000000)⟩, ⟨2,12,false,(75571/200000)⟩, ⟨3,10,true,(813139/1000000)⟩, ⟨4,4,true,(659003/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨13,13,true,(155207/200000)⟩, ⟨6,7,true,(377463/1000000)⟩, ⟨12,2,true,(659003/1000000)⟩, ⟨3,10,true,(813157/1000000)⟩, ⟨6,7,true,(188739/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  exact coordinate_bounds p hbox hs hstate66


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpmppmpp.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmppmppp
