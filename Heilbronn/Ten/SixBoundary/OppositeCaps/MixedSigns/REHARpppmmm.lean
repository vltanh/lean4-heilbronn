module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpppmm

/-! The scalar contradiction of the HA/RE route Rpppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpppmmm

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,9) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-22982037861/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((-2410833901077/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-3696074787/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-432378089/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-1220352117797/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2864134503/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-6682912186849/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-253232177/3906250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-171381/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-78236778421/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-6472194985937/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-108293474649/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((691157141259/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((509404399657/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-84637623848059/984390625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,7,8) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨689, false, (8059314007203/15687500000000)⟩, ⟨159, false, (6898311/50200000)⟩, ⟨469, false, (14228267733/31500500000)⟩, ⟨149, false, (179693474893/550000000000)⟩, ⟨345, false, (91723/250000)⟩, ⟨129, false, (91723/250000)⟩, ⟨128, false, (10529366179/12600200000)⟩, ⟨125, false, (12813696663/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (4496952039939/7843750000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (17335647/62750000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨46, false, (3061308552469/6902500000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2367502622239/3451250000000)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (9963998719/12600200000)⟩, ⟨29, false, (91723/250000)⟩, ⟨12, false, (17335647/62750000)⟩, ⟨24, false, (5485827007973/12550000000000)⟩, ⟨23, false, (6898311/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (158277/250000)⟩, ⟨349, true, (1151100767761/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (2126385401911/6902500000000)⟩, ⟨289, true, (50316307979/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (6682912186849/31375000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (3771140210437/15687500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (6778357642027/12550000000000)⟩, ⟨249, true, (37564038687/62500000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (3993606047/31250000000)⟩, ⟨234, true, (776785011/6875000000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (5022357591/10000000000)⟩, ⟨16, true, (4963682667/50000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (10050747777/25000000000)⟩, ⟨49, true, (347/500)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨14, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (22982037861/125000000000)⟩, ⟨36, true, (108455412811/500000000000)⟩, ⟨35, true, (158277/250000)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (2451821/25100000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (8059314007203/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((8059314007203/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (6898311/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((6898311/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (14228267733/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((14228267733/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (179693474893/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((179693474893/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (91723/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((91723/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (91723/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((91723/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (10529366179/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((10529366179/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (12813696663/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((12813696663/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (4496952039939/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((4496952039939/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (2278548587239/3451250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((2278548587239/3451250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (17335647/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((17335647/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,6) true (3061308552469/6902500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 4 6 true
              [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((3061308552469/6902500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (2367502622239/3451250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((2367502622239/3451250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (12813696663/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((12813696663/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (9963998719/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((9963998719/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (91723/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((91723/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (17335647/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((17335647/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (5485827007973/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((5485827007973/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (6898311/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((6898311/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (158277/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-158277/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (1151100767761/3451250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-1151100767761/3451250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (2126385401911/6902500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-2126385401911/6902500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (50316307979/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-50316307979/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (6682912186849/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-6682912186849/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,9) true (3771140210437/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 9 false
              [(-1,[4, 13]), (1,[1, 13]), (1,[12]), (-1,[1])] ((-3771140210437/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (6778357642027/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-6778357642027/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (37564038687/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-37564038687/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (3993606047/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-3993606047/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (776785011/6875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-776785011/6875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,8) false (5022357591/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 1 8 true
              [(-1,[5, 10]), (1,[0, 10])] ((-5022357591/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (4963682667/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-4963682667/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (10050747777/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-10050747777/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (22982037861/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-22982037861/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (108455412811/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-108455412811/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (158277/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-158277/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (1083747377761/3451250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-1083747377761/3451250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,8) true (2451821/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-2451821/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,7,9⟩
def clause : Clause := [[(-1,[23, 79]), (1,[27, 39]), (-1,[29, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,1,6,8⟩
def clause : Clause := [[(1,[14, 68]), (-1,[46, 18]), (-1,[48, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [[(-1,[14, 69]), (-1,[46, 19]), (1,[49, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,4,1,8,9⟩
def clause : Clause := [[(1,[14, 89]), (-1,[48, 19]), (-1,[49, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [[(-1,[125, 269]), (1,[256, 129]), (-1,[259, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [[(-1,[34, 467]), (1,[46, 347]), (-1,[47, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [[(1,[26, 169]), (-1,[16, 269]), (-1,[69, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,2,4,6⟩
def clause : Clause := [[(1,[29, 469]), (-1,[49, 269]), (-1,[69, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,2,6,8⟩
def clause : Clause := [[(1,[29, 689]), (-1,[69, 289]), (-1,[89, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 4 6 7
def clause : Clause := [[(-1,[46, 257]), (-1,[467, 25]), (1,[67, 245]), (-1,[47, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 4 1 9
def clause : Clause := [[(-1,[14, 269]), (1,[149, 26]), (1,[19, 246]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 2 6 9
def clause : Clause := [[(1,[26, 149]), (-1,[269, 14]), (-1,[69, 124]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 7 0 2 6 9
def clause : Clause := [[(1,[26, 479]), (-1,[269, 47]), (-1,[69, 247]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (-1,[257, 49]), (1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 1 0 2 6 9
def clause : Clause := [[(1,[26, 159]), (-1,[269, 15]), (-1,[69, 125]), (1,[29, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [[(1,[14, 679]), (-1,[149, 67]), (-1,[19, 467]), (-1,[49, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,3,9)
def clause : Clause := [[(1,[23]), (1,[39]), (-1,[29]), (-1,[239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (4,8,2,0,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [[(1,[46]), (-1,[47]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨0,2,4,7,9⟩
def clause : Clause := [[(-1,[24, 79]), (1,[27, 49]), (-1,[29, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [[(-1,[126, 279]), (-1,[127, 269]), (1,[129, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(-1,[24, 146]), (1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,0,2,6,8⟩
def clause : Clause := [[(-1,[24, 468]), (-1,[46, 248]), (1,[48, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,0,1,6,7⟩
def clause : Clause := [[(-1,[14, 467]), (1,[46, 147]), (-1,[47, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,0,6,7,8⟩
def clause : Clause := [[(1,[46, 478]), (-1,[47, 468]), (-1,[48, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(1,[12, 149]), (-1,[14, 129]), (1,[19, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,0,3,6,8⟩
def clause : Clause := [[(1,[13, 168]), (-1,[16, 138]), (-1,[18, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(-1,[46, 167]), (-1,[16, 467]), (1,[67, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(-1,[46, 169]), (1,[16, 469]), (-1,[69, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(-1,[27, 579]), (1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,0,4,5,6⟩
def clause : Clause := [[(-1,[47, 567]), (-1,[57, 467]), (1,[67, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,0,4,6,9⟩
def clause : Clause := [[(-1,[47, 679]), (1,[67, 479]), (-1,[79, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 5 3 6 7 8
def clause : Clause := [[(1,[367, 58]), (-1,[678, 35]), (-1,[378, 56]), (-1,[368, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 9 4 1 6 7
def clause : Clause := [[(1,[146, 79]), (-1,[167, 49]), (-1,[467, 19]), (-1,[147, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 8 0 4 1 6
def clause : Clause := [[(1,[14, 268]), (-1,[146, 28]), (-1,[16, 248]), (-1,[46, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 5 0 2 6 9
def clause : Clause := [[(-1,[26, 459]), (-1,[269, 45]), (-1,[69, 245]), (1,[29, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 7 0 3 6 9
def clause : Clause := [[(1,[36, 479]), (-1,[369, 47]), (-1,[69, 347]), (-1,[39, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(-1,[24]), (-1,[46]), (1,[26]), (1,[246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(1,[246]), (-1,[269]), (-1,[249]), (1,[469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨0,3,4,6,9⟩
def clause : Clause := [[(-1,[34, 69]), (1,[36, 49]), (-1,[39, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,0,2,3,9⟩
def clause : Clause := [[(1,[26, 369]), (-1,[36, 269]), (-1,[69, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [[(-1,[26, 167]), (1,[16, 267]), (-1,[67, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,0,3,4,9⟩
def clause : Clause := [[(1,[36, 469]), (-1,[46, 369]), (-1,[69, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (-1,[67, 168]), (1,[68, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [[(-1,[47, 167]), (-1,[17, 467]), (1,[67, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 4 7 0 2 3 6
def clause : Clause := [[(-1,[23, 467]), (-1,[236, 47]), (1,[36, 247]), (-1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 1 7 0 2 4 6
def clause : Clause := [[(-1,[24, 167]), (1,[246, 17]), (-1,[46, 127]), (-1,[26, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 6 7 0 2 4 8
def clause : Clause := [[(-1,[24, 678]), (-1,[248, 67]), (1,[48, 267]), (-1,[28, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 6 7 0 3 1 8
def clause : Clause := [[(-1,[13, 678]), (-1,[138, 67]), (1,[18, 367]), (-1,[38, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [[(-1,[23, 689]), (-1,[238, 69]), (-1,[38, 269]), (1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨0,2,4,6,9⟩
def clause : Clause := [[(-1,[24, 69]), (1,[26, 49]), (-1,[29, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨2,0,3,6,8⟩
def clause : Clause := [[(-1,[23, 268]), (-1,[26, 238]), (1,[28, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨3,2,4,6,8⟩
def clause : Clause := [[(1,[234, 368]), (-1,[236, 348]), (-1,[238, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨6,0,2,3,4⟩
def clause : Clause := [[(-1,[26, 346]), (1,[36, 246]), (-1,[46, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [[(-1,[26, 146]), (-1,[46, 126]), (1,[16, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(1,[26, 679]), (-1,[67, 269]), (-1,[69, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(1,[36, 146]), (-1,[46, 136]), (-1,[16, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [[(-1,[36, 468]), (-1,[46, 368]), (1,[68, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [[(1,[36, 167]), (-1,[16, 367]), (-1,[67, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,0,3,1,8⟩
def clause : Clause := [[(1,[36, 168]), (-1,[16, 368]), (-1,[68, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (-1,[67, 368]), (1,[68, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,0,1,7,9⟩
def clause : Clause := [[(1,[16, 679]), (-1,[67, 169]), (-1,[69, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨6,0,7,8,9⟩
def clause : Clause := [[(-1,[67, 689]), (1,[68, 679]), (-1,[69, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(1,[236, 167]), (-1,[126, 367]), (-1,[267, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨6,2,3,7,8⟩
def clause : Clause := [[(-1,[236, 678]), (-1,[267, 368]), (1,[268, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (1,[267, 468]), (-1,[268, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(1,[246, 689]), (-1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(-1,[126, 689]), (1,[268, 169]), (-1,[269, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(1,[346, 168]), (-1,[136, 468]), (-1,[368, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (-1,[136, 469]), (1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨6,3,4,7,9⟩
def clause : Clause := [[(1,[346, 679]), (-1,[367, 469]), (-1,[369, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨6,3,1,7,8⟩
def clause : Clause := [[(-1,[136, 678]), (1,[367, 168]), (-1,[368, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨6,3,1,7,9⟩
def clause : Clause := [[(-1,[136, 679]), (-1,[367, 169]), (1,[369, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨6,4,1,7,8⟩
def clause : Clause := [[(-1,[146, 678]), (-1,[467, 168]), (1,[468, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨6,4,1,7,9⟩
def clause : Clause := [[(1,[146, 679]), (-1,[467, 169]), (-1,[469, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(1,[146, 689]), (-1,[468, 169]), (-1,[469, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨6,4,7,8,9⟩
def clause : Clause := [[(-1,[467, 689]), (1,[468, 679]), (-1,[469, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨6,1,7,8,9⟩
def clause : Clause := [[(1,[167, 689]), (-1,[168, 679]), (-1,[169, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨7,0,1,6,9⟩
def clause : Clause := [[(1,[17, 679]), (-1,[67, 179]), (-1,[79, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨8,0,2,3,6⟩
def clause : Clause := [[(-1,[28, 368]), (1,[38, 268]), (-1,[68, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨8,0,3,4,6⟩
def clause : Clause := [[(-1,[38, 468]), (1,[48, 368]), (-1,[68, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨8,2,3,4,6⟩
def clause : Clause := [[(-1,[238, 468]), (1,[248, 368]), (-1,[268, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨9,0,3,4,6⟩
def clause : Clause := [[(1,[39, 469]), (-1,[49, 369]), (-1,[69, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (-1,[69, 479]), (1,[79, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨9,4,1,6,7⟩
def clause : Clause := [[(-1,[149, 679]), (1,[469, 179]), (-1,[479, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [[(-1,[246, 38]), (-1,[468, 23]), (1,[268, 34]), (-1,[248, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [[(-1,[248, 39]), (-1,[489, 23]), (1,[289, 34]), (-1,[249, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 0 3 4 1 6 8
def clause : Clause := [[(-1,[146, 38]), (1,[168, 34]), (-1,[468, 13]), (1,[148, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 0 3 4 6 8 9
def clause : Clause := [[(-1,[468, 39]), (1,[689, 34]), (1,[489, 36]), (-1,[469, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 0 4 1 6 8 9
def clause : Clause := [[(-1,[168, 49]), (1,[689, 14]), (-1,[189, 46]), (-1,[169, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 0 6 2 3 1 8
def clause : Clause := [[(-1,[123, 68]), (-1,[138, 26]), (1,[128, 36]), (-1,[238, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(1,[124, 68]), (-1,[148, 26]), (-1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (-1,[289, 46]), (1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 0 6 2 1 8 9
def clause : Clause := [[(-1,[128, 69]), (1,[189, 26]), (1,[289, 16]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 0 6 4 1 8 9
def clause : Clause := [[(-1,[148, 69]), (-1,[189, 46]), (1,[489, 16]), (1,[149, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 0 7 2 4 1 6
def clause : Clause := [[(-1,[124, 67]), (-1,[146, 27]), (-1,[126, 47]), (1,[246, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 0 7 2 4 1 9
def clause : Clause := [[(-1,[124, 79]), (1,[149, 27]), (-1,[129, 47]), (1,[249, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 0 7 2 4 8 9
def clause : Clause := [[(-1,[248, 79]), (-1,[489, 27]), (-1,[289, 47]), (1,[249, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 0 7 2 1 8 9
def clause : Clause := [[(-1,[128, 79]), (1,[189, 27]), (1,[289, 17]), (-1,[129, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 0 7 4 1 6 9
def clause : Clause := [[(-1,[146, 79]), (-1,[169, 47]), (1,[469, 17]), (-1,[149, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 0 7 4 6 8 9
def clause : Clause := [[(-1,[468, 79]), (-1,[689, 47]), (1,[489, 67]), (1,[469, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.six 0 7 1 6 8 9
def clause : Clause := [[(-1,[168, 79]), (1,[689, 17]), (-1,[189, 67]), (-1,[169, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C177

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,2,0,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 0) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [25, 62, 49], ⟨26, false, (45223/250000)⟩⟩, ⟨.polynomial 1, [21, 73, 66], ⟨146, false, (74943/200000)⟩⟩, ⟨.polynomial 2, [61, 54, 44], ⟨123, true, (62759/200000)⟩⟩, ⟨.polynomial 3, [55, 53, 33], ⟨128, true, (399001/1000000)⟩⟩, ⟨.polynomial 4, [85, 73, 83, 82, 26], ⟨24, true, (187021/1000000)⟩⟩, ⟨.polynomial 5, [86, 71, 84, 82, 27], ⟨25, true, (24901/100000)⟩⟩, ⟨.polynomial 6, [87, 67, 85, 81, 28], ⟨27, true, (2967/31250)⟩⟩, ⟨.polynomial 7, [79, 71, 77, 72, 27], ⟨68, true, (198351/1000000)⟩⟩]
def state0 : List Endpoint := [⟨68, true, (198351/1000000)⟩, ⟨27, true, (2967/31250)⟩, ⟨25, true, (24901/100000)⟩, ⟨24, true, (187021/1000000)⟩, ⟨128, true, (399001/1000000)⟩, ⟨123, true, (62759/200000)⟩, ⟨146, false, (74943/200000)⟩, ⟨26, false, (45223/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 70, 80, 71, 26], ⟨16, true, (107811/1000000)⟩⟩, ⟨.polynomial 9, [79, 72, 78, 73, 29], ⟨89, true, (474377/1000000)⟩⟩, ⟨.polynomial 10, [67, 59, 66, 62, 15], ⟨246, true, (328263/1000000)⟩⟩, ⟨.polynomial 11, [66, 60, 64, 63, 16], ⟨256, true, (197841/1000000)⟩⟩, ⟨.polynomial 12, [9, 55, 70, 56, 24], ⟨138, true, (2339/20000)⟩⟩, ⟨.polynomial 13, [8, 48, 84, 70, 33], ⟨247, true, (108813/1000000)⟩⟩, ⟨.polynomial 14, [92, 48, 85, 61, 33], ⟨347, true, (32611/250000)⟩⟩, ⟨.polynomial 15, [12, 47, 66, 59, 22], ⟨139, true, (63247/250000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (63247/250000)⟩, ⟨347, true, (32611/250000)⟩, ⟨247, true, (108813/1000000)⟩, ⟨138, true, (2339/20000)⟩, ⟨256, true, (197841/1000000)⟩, ⟨246, true, (328263/1000000)⟩, ⟨89, true, (474377/1000000)⟩, ⟨16, true, (107811/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [73, 48, 67, 55, 23], ⟨149, true, (15211/125000)⟩⟩, ⟨.polynomial 17, [89, 66, 79, 6, 19], ⟨26, true, (125033/1000000)⟩⟩, ⟨.polynomial 18, [9, 67, 80, 70, 17], ⟨169, true, (2581/25000)⟩⟩, ⟨.polynomial 19, [8, 50, 71, 53, 17], ⟨267, true, (13069/125000)⟩⟩, ⟨.polynomial 20, [89, 69, 82, 76, 45], ⟨469, true, (328263/1000000)⟩⟩, ⟨.polynomial 21, [83, 69, 11, 70, 46], ⟨689, true, (222279/1000000)⟩⟩, ⟨.polynomial 22, [19, 94, 64, 17, 74, 100, 42], ⟨236, true, (3563/20000)⟩⟩, ⟨.polynomial 23, [65, 92, 4, 101, 7, 95, 43], ⟨369, true, (111253/500000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (111253/500000)⟩, ⟨236, true, (3563/20000)⟩, ⟨689, true, (222279/1000000)⟩, ⟨469, true, (328263/1000000)⟩, ⟨267, true, (13069/125000)⟩, ⟨169, true, (2581/25000)⟩, ⟨26, true, (125033/1000000)⟩, ⟨149, true, (15211/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [96, 78, 58, 18, 95, 12, 35], ⟨67, true, (51123/500000)⟩⟩, ⟨.polynomial 25, [98, 74, 94, 77, 28, 24, 34], ⟨19, true, (30517/250000)⟩⟩, ⟨.polynomial 26, [93, 10, 88, 70, 92, 68, 49], ⟨569, true, (6567/40000)⟩⟩, ⟨.polynomial 27, [76, 100, 89, 84, 26, 30, 52], ⟨146, true, (190747/1000000)⟩⟩, ⟨.polynomial 28, [77, 99, 90, 14, 107, 62, 27], ⟨479, true, (49439/200000)⟩⟩, ⟨.polynomial 29, [23, 0, 83, 98, 22, 65, 37], ⟨57, true, (76969/500000)⟩⟩, ⟨.polynomial 30, [79, 98, 92, 85, 29, 31, 55], ⟨156, true, (85531/500000)⟩⟩, ⟨.polynomial 31, [14, 6, 5, 65, 100, 62, 51], ⟨679, true, (58657/500000)⟩⟩]
def state3 : List Endpoint := [⟨679, true, (58657/500000)⟩, ⟨156, true, (85531/500000)⟩, ⟨57, true, (76969/500000)⟩, ⟨479, true, (49439/200000)⟩, ⟨146, true, (190747/1000000)⟩, ⟨569, true, (6567/40000)⟩, ⟨19, true, (30517/250000)⟩, ⟨67, true, (51123/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [60, 111, 54], ⟨239, false, (167993/250000)⟩⟩, ⟨.polynomial 33, [15, 58, 82], ⟨69, false, (148859/1000000)⟩⟩, ⟨.polynomial 33, [16, 96, 83], ⟨29, true, (311033/1000000)⟩⟩, ⟨.polynomial 34, [111, 97, 11], ⟨39, true, (8319/15625)⟩⟩, ⟨.polynomial 35, [107, 6, 74], ⟨45, true, (169969/500000)⟩⟩, ⟨.polynomial 36, [108, 12, 71], ⟨46, true, (144123/500000)⟩⟩, ⟨.polynomial 37, [56, 100, 17], ⟨46, false, (418067/1000000)⟩⟩, ⟨.polynomial 37, [1, 101, 18], ⟨49, true, (709509/1000000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (709509/1000000)⟩, ⟨46, false, (418067/1000000)⟩, ⟨46, true, (144123/500000)⟩, ⟨45, true, (169969/500000)⟩, ⟨39, true, (8319/15625)⟩, ⟨29, true, (311033/1000000)⟩, ⟨69, false, (148859/1000000)⟩, ⟨239, false, (167993/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [107, 102, 13], ⟨59, true, (14007/40000)⟩⟩, ⟨.polynomial 39, [16, 103, 9], ⟨79, true, (3907/12500)⟩⟩, ⟨.polynomial 40, [34, 104, 20], ⟨89, true, (51363/100000)⟩⟩, ⟨.polynomial 41, [20, 95, 85], ⟨123, true, (7283/20000)⟩⟩, ⟨.polynomial 42, [30, 98, 82], ⟨245, true, (294813/1000000)⟩⟩, ⟨.polynomial 43, [97, 25, 76], ⟨127, true, (36319/125000)⟩⟩, ⟨.polynomial 44, [98, 95, 27], ⟨129, true, (7231/25000)⟩⟩, ⟨.polynomial 45, [32, 87, 81], ⟨346, true, (79111/250000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (79111/250000)⟩, ⟨129, true, (7231/25000)⟩, ⟨127, true, (36319/125000)⟩, ⟨245, true, (294813/1000000)⟩, ⟨123, true, (7283/20000)⟩, ⟨89, true, (51363/100000)⟩, ⟨79, true, (3907/12500)⟩, ⟨59, true, (14007/40000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨346, true, (79111/250000)⟩, ⟨129, true, (7231/25000)⟩, ⟨127, true, (36319/125000)⟩, ⟨245, true, (294813/1000000)⟩, ⟨123, true, (7283/20000)⟩, ⟨89, true, (51363/100000)⟩, ⟨79, true, (3907/12500)⟩, ⟨59, true, (14007/40000)⟩, ⟨49, true, (709509/1000000)⟩, ⟨46, false, (418067/1000000)⟩, ⟨46, true, (144123/500000)⟩, ⟨45, true, (169969/500000)⟩, ⟨39, true, (8319/15625)⟩, ⟨29, true, (311033/1000000)⟩, ⟨69, false, (148859/1000000)⟩, ⟨239, false, (167993/250000)⟩, ⟨156, true, (85531/500000)⟩, ⟨146, true, (190747/1000000)⟩, ⟨569, true, (6567/40000)⟩, ⟨19, true, (30517/250000)⟩, ⟨67, true, (51123/500000)⟩, ⟨369, true, (111253/500000)⟩, ⟨26, true, (125033/1000000)⟩, ⟨138, true, (2339/20000)⟩, ⟨246, true, (328263/1000000)⟩, ⟨16, true, (107811/1000000)⟩, ⟨24, true, (187021/1000000)⟩, ⟨128, true, (399001/1000000)⟩, ⟨26, false, (45223/250000)⟩, ⟨689, false, (8059314007203/15687500000000)⟩, ⟨149, false, (179693474893/550000000000)⟩, ⟨345, false, (91723/250000)⟩, ⟨129, false, (91723/250000)⟩, ⟨128, false, (10529366179/12600200000)⟩, ⟨125, false, (12813696663/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (4496952039939/7843750000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (17335647/62750000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2367502622239/3451250000000)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (9963998719/12600200000)⟩, ⟨29, false, (91723/250000)⟩, ⟨12, false, (17335647/62750000)⟩, ⟨24, false, (5485827007973/12550000000000)⟩, ⟨23, false, (6898311/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (158277/250000)⟩, ⟨349, true, (1151100767761/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (50316307979/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (6778357642027/12550000000000)⟩, ⟨249, true, (37564038687/62500000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (776785011/6875000000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (5022357591/10000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (10050747777/25000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (158277/250000)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨28, true, (2451821/25100000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 23, 24, 30, 35, 37, 39, 43, 44, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 100, 102, 103, 104, 105, 106, 108, 110, 112, 115, 116, 119, 121, 122, 125, 126, 128, 129] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [59, 9], ⟨48, true, (164981/1000000)⟩⟩, ⟨.polynomial 47, [60, 37], ⟨248, true, (1533/12500)⟩⟩, ⟨.polynomial 48, [4, 34], ⟨279, true, (186347/1000000)⟩⟩, ⟨.polynomial 49, [62, 32], ⟨489, true, (17361/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,3, true⟩, [55, 76, 84, 26, 94, 52], ⟨36, false, (377541/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,4, true⟩, [56, 77, 85, 27, 31, 50], ⟨46, false, (22901/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,1, false⟩, [57, 78, 86, 28, 58, 47], ⟨16, false, (103119/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,4, true⟩, [58, 79, 87, 29, 60, 42], ⟨246, false, (542947/1000000)⟩⟩]
def state6 : List Endpoint := [⟨246, false, (542947/1000000)⟩, ⟨16, false, (103119/500000)⟩, ⟨46, false, (22901/62500)⟩, ⟨36, false, (377541/1000000)⟩, ⟨489, true, (17361/125000)⟩, ⟨279, true, (186347/1000000)⟩, ⟨248, true, (1533/12500)⟩, ⟨48, true, (164981/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [59, 80, 88, 30, 19, 11, 69], ⟨456, true, (206749/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,9, false⟩, [60, 81, 89, 31, 17, 85], ⟨469, true, (166097/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 1,9, true⟩, [61, 82, 90, 32, 29, 11], ⟨169, true, (52129/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 8,9, false⟩, [62, 83, 91, 33, 16, 82], ⟨689, true, (58057/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,8, false⟩, [58, 29, 37, 22, 11, 93], ⟨68, true, (107939/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [59, 30, 38, 23, 103, 92, 17], ⟨236, true, (99829/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [60, 31, 39, 24, 103, 12, 41], ⟨268, true, (216601/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,8, false⟩, [61, 32, 40, 25, 101, 85, 38], ⟨368, true, (12771/125000)⟩⟩]
def state7 : List Endpoint := [⟨368, true, (12771/125000)⟩, ⟨268, true, (216601/1000000)⟩, ⟨236, true, (99829/500000)⟩, ⟨68, true, (107939/500000)⟩, ⟨689, true, (58057/250000)⟩, ⟨169, true, (52129/500000)⟩, ⟨469, true, (166097/500000)⟩, ⟨456, true, (206749/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 0,1, false⟩, [10, 76, 36, 100, 62, 9], ⟨17, false, (211551/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 0,6, false⟩, [11, 77, 37, 101, 11], ⟨67, false, (2819/15625)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 0,9, false⟩, [12, 78, 38, 102, 63, 32], ⟨79, false, (112763/250000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 2,4, false⟩, [13, 79, 39, 103, 45, 43], ⟨247, true, (4087/31250)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 2,9, false⟩, [14, 80, 40, 104, 33, 55, 92], ⟨279, false, (329021/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 3,4, false⟩, [15, 81, 41, 105, 109, 21], ⟨347, true, (10001/62500)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,5, false⟩, [16, 82, 42, 106, 33, 13], ⟨457, true, (69377/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [17, 83, 43, 107, 108, 40], ⟨147, true, (224557/1000000)⟩⟩]
def state8 : List Endpoint := [⟨147, true, (224557/1000000)⟩, ⟨457, true, (69377/500000)⟩, ⟨347, true, (10001/62500)⟩, ⟨279, false, (329021/1000000)⟩, ⟨247, true, (4087/31250)⟩, ⟨79, false, (112763/250000)⟩, ⟨67, false, (2819/15625)⟩, ⟨17, false, (211551/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 4,8, true⟩, [18, 84, 44, 108, 23, 83], ⟨478, true, (56343/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [19, 85, 45, 109, 33, 15], ⟨479, true, (132197/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [20, 86, 46, 110, 33, 87, 44], ⟨579, true, (88169/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,2, false⟩, [72, 17, 107, 37, 53, 40], ⟨26, true, (63769/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [73, 18, 108, 38, 116, 40], ⟨36, true, (108819/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [74, 19, 109, 39, 114, 48], ⟨16, true, (59409/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 8,9, true⟩, [75, 20, 110, 40, 70, 26], ⟨689, false, (231489/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [76, 5, 37, 115, 57, 44], ⟨27, true, (26027/250000)⟩⟩]
def state9 : List Endpoint := [⟨27, true, (26027/250000)⟩, ⟨689, false, (231489/500000)⟩, ⟨16, true, (59409/500000)⟩, ⟨36, true, (108819/500000)⟩, ⟨26, true, (63769/500000)⟩, ⟨579, true, (88169/500000)⟩, ⟨479, true, (132197/500000)⟩, ⟨478, true, (56343/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [76, 48, 2, 114, 0, 106, 34], ⟨267, true, (30929/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [16, 90, 53, 3, 118, 9], ⟨146, true, (107803/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [17, 91, 54, 4, 41, 92, 7], ⟨569, true, (172931/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [73, 12, 109, 15, 7, 45, 117], ⟨67, true, (127761/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [74, 13, 110, 16, 49, 44, 43], ⟨79, true, (374917/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [75, 14, 111, 17, 109, 27, 2], ⟨679, true, (142527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [75, 14, 40, 18, 116, 108, 61], ⟨378, true, (96573/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [31, 99, 6, 19, 114, 102, 55], ⟨157, true, (206319/1000000)⟩⟩]
def state10 : List Endpoint := [⟨157, true, (206319/1000000)⟩, ⟨378, true, (96573/1000000)⟩, ⟨679, true, (142527/1000000)⟩, ⟨79, true, (374917/1000000)⟩, ⟨67, true, (127761/1000000)⟩, ⟨569, true, (172931/1000000)⟩, ⟨146, true, (107803/500000)⟩, ⟨267, true, (30929/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨157, true, (206319/1000000)⟩, ⟨378, true, (96573/1000000)⟩, ⟨679, true, (142527/1000000)⟩, ⟨79, true, (374917/1000000)⟩, ⟨67, true, (127761/1000000)⟩, ⟨569, true, (172931/1000000)⟩, ⟨146, true, (107803/500000)⟩, ⟨267, true, (30929/250000)⟩, ⟨689, false, (231489/500000)⟩, ⟨16, true, (59409/500000)⟩, ⟨36, true, (108819/500000)⟩, ⟨26, true, (63769/500000)⟩, ⟨579, true, (88169/500000)⟩, ⟨478, true, (56343/500000)⟩, ⟨147, true, (224557/1000000)⟩, ⟨457, true, (69377/500000)⟩, ⟨347, true, (10001/62500)⟩, ⟨279, false, (329021/1000000)⟩, ⟨247, true, (4087/31250)⟩, ⟨79, false, (112763/250000)⟩, ⟨67, false, (2819/15625)⟩, ⟨17, false, (211551/500000)⟩, ⟨368, true, (12771/125000)⟩, ⟨268, true, (216601/1000000)⟩, ⟨236, true, (99829/500000)⟩, ⟨68, true, (107939/500000)⟩, ⟨689, true, (58057/250000)⟩, ⟨169, true, (52129/500000)⟩, ⟨246, false, (542947/1000000)⟩, ⟨46, false, (22901/62500)⟩, ⟨36, false, (377541/1000000)⟩, ⟨279, true, (186347/1000000)⟩, ⟨248, true, (1533/12500)⟩, ⟨48, true, (164981/1000000)⟩, ⟨239, false, (167993/250000)⟩, ⟨19, true, (30517/250000)⟩, ⟨369, true, (111253/500000)⟩, ⟨26, false, (45223/250000)⟩, ⟨149, false, (179693474893/550000000000)⟩, ⟨345, false, (91723/250000)⟩, ⟨129, false, (91723/250000)⟩, ⟨128, false, (10529366179/12600200000)⟩, ⟨125, false, (12813696663/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2367502622239/3451250000000)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (9963998719/12600200000)⟩, ⟨29, false, (91723/250000)⟩, ⟨12, false, (17335647/62750000)⟩, ⟨23, false, (6898311/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (158277/250000)⟩, ⟨349, true, (1151100767761/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (50316307979/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (6778357642027/12550000000000)⟩, ⟨249, true, (37564038687/62500000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (5022357591/10000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (10050747777/25000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (158277/250000)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 34, 35, 37, 38, 39, 55, 59, 61, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [40, 27, 75, 76, 77, 0, 12], ⟨567, true, (2232/15625)⟩⟩, ⟨.polynomial 50, [65, 3], ⟨49, true, (742377/1000000)⟩⟩, ⟨.polynomial 0, [13, 84, 77], ⟨29, true, (156769/500000)⟩⟩, ⟨.polynomial 51, [13, 85, 39], ⟨39, true, (66643/125000)⟩⟩, ⟨.polynomial 52, [90, 8, 68], ⟨46, true, (313761/1000000)⟩⟩, ⟨.polynomial 53, [56, 0, 87], ⟨469, false, (432569/1000000)⟩⟩, ⟨.polynomial 54, [57, 92, 9], ⟨479, false, (371413/1000000)⟩⟩, ⟨.polynomial 55, [91, 89, 12], ⟨59, true, (358931/1000000)⟩⟩]
def state11 : List Endpoint := [⟨59, true, (358931/1000000)⟩, ⟨479, false, (371413/1000000)⟩, ⟨469, false, (432569/1000000)⟩, ⟨46, true, (313761/1000000)⟩, ⟨39, true, (66643/125000)⟩, ⟨29, true, (156769/500000)⟩, ⟨49, true, (742377/1000000)⟩, ⟨567, true, (2232/15625)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 56, [33, 90, 34], ⟨89, true, (270553/500000)⟩⟩, ⟨.polynomial 2, [33, 85, 78], ⟨123, true, (192829/500000)⟩⟩, ⟨.polynomial 57, [28, 87, 25], ⟨245, true, (181269/500000)⟩⟩, ⟨.polynomial 58, [87, 18, 73], ⟨127, true, (77429/250000)⟩⟩, ⟨.polynomial 3, [88, 35, 73], ⟨128, true, (402601/1000000)⟩⟩, ⟨.polynomial 59, [89, 88, 40], ⟨129, true, (145129/500000)⟩⟩, ⟨.polynomial 60, [30, 81, 78], ⟨346, true, (10813/31250)⟩⟩, ⟨.polynomial 61, [79, 28, 75], ⟨468, true, (149343/500000)⟩⟩]
def state12 : List Endpoint := [⟨468, true, (149343/500000)⟩, ⟨346, true, (10813/31250)⟩, ⟨129, true, (145129/500000)⟩, ⟨128, true, (402601/1000000)⟩, ⟨127, true, (77429/250000)⟩, ⟨245, true, (181269/500000)⟩, ⟨123, true, (192829/500000)⟩, ⟨89, true, (270553/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 4, [107, 14, 13, 106, 70], ⟨24, true, (102941/500000)⟩⟩, ⟨.polynomial 5, [108, 9, 14, 106, 71], ⟨25, true, (11401/40000)⟩⟩, ⟨.polynomial 62, [1, 21, 15, 104, 69], ⟨27, true, (25341/200000)⟩⟩, ⟨.polynomial 7, [14, 102, 52, 28, 71], ⟨68, true, (58827/250000)⟩⟩, ⟨.polynomial 8, [107, 102, 15, 55, 71], ⟨16, true, (3829/31250)⟩⟩, ⟨.polynomial 63, [112, 95, 18, 102, 55], ⟨28, true, (49551/500000)⟩⟩, ⟨.polynomial 64, [12, 54, 103, 102, 63], ⟨234, true, (66917/500000)⟩⟩, ⟨.polynomial 65, [99, 54, 11, 98, 63], ⟨267, true, (62871/500000)⟩⟩]
def state13 : List Endpoint := [⟨267, true, (62871/500000)⟩, ⟨234, true, (66917/500000)⟩, ⟨28, true, (49551/500000)⟩, ⟨16, true, (3829/31250)⟩, ⟨68, true, (58827/250000)⟩, ⟨27, true, (25341/200000)⟩, ⟨25, true, (11401/40000)⟩, ⟨24, true, (102941/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 66, [112, 96, 20, 97, 80], ⟨389, true, (4077/40000)⟩⟩, ⟨.polynomial 12, [15, 95, 106, 96, 71], ⟨138, true, (5033/40000)⟩⟩, ⟨.polynomial 67, [9, 32, 21, 106, 78], ⟨246, true, (87033/250000)⟩⟩, ⟨.polynomial 13, [10, 41, 113, 107, 79], ⟨247, true, (18389/125000)⟩⟩, ⟨.polynomial 68, [11, 12, 23, 60, 56], ⟨48, true, (184131/1000000)⟩⟩, ⟨.polynomial 14, [119, 93, 115, 14, 58], ⟨347, true, (83761/500000)⟩⟩, ⟨.polynomial 69, [117, 94, 116, 36, 59], ⟨147, true, (115433/500000)⟩⟩, ⟨.polynomial 70, [117, 15, 2, 95, 60], ⟨478, true, (122543/1000000)⟩⟩]
def state14 : List Endpoint := [⟨478, true, (122543/1000000)⟩, ⟨147, true, (115433/500000)⟩, ⟨347, true, (83761/500000)⟩, ⟨48, true, (184131/1000000)⟩, ⟨247, true, (18389/125000)⟩, ⟨246, true, (87033/250000)⟩, ⟨138, true, (5033/40000)⟩, ⟨389, true, (4077/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨478, true, (122543/1000000)⟩, ⟨147, true, (115433/500000)⟩, ⟨347, true, (83761/500000)⟩, ⟨247, true, (18389/125000)⟩, ⟨246, true, (87033/250000)⟩, ⟨138, true, (5033/40000)⟩, ⟨389, true, (4077/40000)⟩, ⟨267, true, (62871/500000)⟩, ⟨234, true, (66917/500000)⟩, ⟨28, true, (49551/500000)⟩, ⟨16, true, (3829/31250)⟩, ⟨68, true, (58827/250000)⟩, ⟨27, true, (25341/200000)⟩, ⟨25, true, (11401/40000)⟩, ⟨24, true, (102941/500000)⟩, ⟨129, true, (145129/500000)⟩, ⟨128, true, (402601/1000000)⟩, ⟨245, true, (181269/500000)⟩, ⟨123, true, (192829/500000)⟩, ⟨89, true, (270553/500000)⟩, ⟨59, true, (358931/1000000)⟩, ⟨479, false, (371413/1000000)⟩, ⟨469, false, (432569/1000000)⟩, ⟨46, true, (313761/1000000)⟩, ⟨39, true, (66643/125000)⟩, ⟨29, true, (156769/500000)⟩, ⟨49, true, (742377/1000000)⟩, ⟨567, true, (2232/15625)⟩, ⟨378, true, (96573/1000000)⟩, ⟨679, true, (142527/1000000)⟩, ⟨79, true, (374917/1000000)⟩, ⟨689, false, (231489/500000)⟩, ⟨579, true, (88169/500000)⟩, ⟨279, false, (329021/1000000)⟩, ⟨79, false, (112763/250000)⟩, ⟨67, false, (2819/15625)⟩, ⟨17, false, (211551/500000)⟩, ⟨368, true, (12771/125000)⟩, ⟨46, false, (22901/62500)⟩, ⟨36, false, (377541/1000000)⟩, ⟨26, false, (45223/250000)⟩, ⟨149, false, (179693474893/550000000000)⟩, ⟨345, false, (91723/250000)⟩, ⟨129, false, (91723/250000)⟩, ⟨125, false, (12813696663/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2367502622239/3451250000000)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (91723/250000)⟩, ⟨12, false, (17335647/62750000)⟩, ⟨23, false, (6898311/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (158277/250000)⟩, ⟨349, true, (1151100767761/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (50316307979/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (6778357642027/12550000000000)⟩, ⟨249, true, (37564038687/62500000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (5022357591/10000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (10050747777/25000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (158277/250000)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 40, 44, 49, 51, 52, 53, 54, 61, 62, 69, 70, 71, 72, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 71, [8, 65, 17, 70, 42], ⟨248, true, (6291/50000)⟩⟩, ⟨.polynomial 72, [85, 16, 59, 42, 47], ⟨19, true, (25369/200000)⟩⟩, ⟨.polynomial 73, [12, 7, 82, 69, 58], ⟨168, true, (9413/100000)⟩⟩, ⟨.polynomial 15, [21, 65, 18, 71, 47], ⟨139, true, (67491/250000)⟩⟩, ⟨.polynomial 17, [27, 76, 83, 8, 26], ⟨26, true, (142303/1000000)⟩⟩, ⟨.polynomial 17, [45, 27, 28, 77, 84], ⟨246, false, (527619/1000000)⟩⟩, ⟨.polynomial 18, [16, 78, 85, 79, 46], ⟨169, true, (110807/1000000)⟩⟩, ⟨.polynomial 74, [30, 68, 17, 70, 42], ⟨146, true, (3514/15625)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (3514/15625)⟩, ⟨169, true, (110807/1000000)⟩, ⟨246, false, (527619/1000000)⟩, ⟨26, true, (142303/1000000)⟩, ⟨139, true, (67491/250000)⟩, ⟨168, true, (9413/100000)⟩, ⟨19, true, (25369/200000)⟩, ⟨248, true, (6291/50000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 75, [31, 1, 87, 0, 30], ⟨16, true, (32181/250000)⟩⟩, ⟨.polynomial 76, [21, 41, 39, 83, 42], ⟨57, true, (4347/25000)⟩⟩, ⟨.polynomial 77, [93, 37, 0, 73, 45], ⟨457, true, (32653/200000)⟩⟩, ⟨.polynomial 78, [94, 40, 41, 74, 32], ⟨67, true, (25913/200000)⟩⟩, ⟨.polynomial 20, [38, 84, 91, 88, 69], ⟨469, true, (170263/500000)⟩⟩, ⟨.polynomial 21, [92, 84, 32, 85, 70], ⟨689, true, (239193/1000000)⟩⟩, ⟨.polynomial 22, [32, 37, 81, 28, 87, 101, 67], ⟨236, true, (22491/100000)⟩⟩, ⟨.polynomial 23, [82, 41, 8, 102, 11, 38, 68], ⟨369, true, (250389/1000000)⟩⟩]
def state16 : List Endpoint := [⟨369, true, (250389/1000000)⟩, ⟨236, true, (22491/100000)⟩, ⟨689, true, (239193/1000000)⟩, ⟨469, true, (170263/500000)⟩, ⟨67, true, (25913/200000)⟩, ⟨457, true, (32653/200000)⟩, ⟨57, true, (4347/25000)⟩, ⟨16, true, (32181/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 79, [76, 102, 44, 97, 53, 6, 66], ⟨367, true, (9769/100000)⟩⟩, ⟨.polynomial 80, [78, 43, 80, 15, 18, 96, 51], ⟨146, true, (226821/1000000)⟩⟩, ⟨.polynomial 81, [102, 92, 19, 31, 101, 93, 54], ⟨245, true, (426787/1000000)⟩⟩, ⟨.polynomial 25, [103, 91, 45, 92, 60, 59, 13], ⟨19, true, (141167/1000000)⟩⟩, ⟨.polynomial 82, [84, 32, 40, 23, 46, 94, 53], ⟨45, true, (406137/1000000)⟩⟩, ⟨.polynomial 82, [85, 33, 41, 24, 47, 95, 75], ⟨279, true, (194797/1000000)⟩⟩, ⟨.polynomial 83, [4, 31, 13, 21, 45, 38, 75], ⟨268, true, (2739/12500)⟩⟩, ⟨.polynomial 84, [36, 90, 104, 41, 18, 91, 79], ⟨256, true, (231013/1000000)⟩⟩]
def state17 : List Endpoint := [⟨256, true, (231013/1000000)⟩, ⟨268, true, (2739/12500)⟩, ⟨279, true, (194797/1000000)⟩, ⟨45, true, (406137/1000000)⟩, ⟨19, true, (141167/1000000)⟩, ⟨245, true, (426787/1000000)⟩, ⟨146, true, (226821/1000000)⟩, ⟨367, true, (9769/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 26, [105, 20, 103, 92, 44, 91, 80], ⟨569, true, (17783/100000)⟩⟩, ⟨.polynomial 85, [20, 89, 97, 4, 104, 6, 82], ⟨456, true, (247201/1000000)⟩⟩, ⟨.polynomial 28, [98, 109, 105, 29, 51, 89, 66], ⟨479, true, (284641/1000000)⟩⟩, ⟨.polynomial 86, [11, 110, 106, 29, 51, 90, 48], ⟨36, true, (238139/1000000)⟩⟩, ⟨.polynomial 29, [41, 1, 102, 54, 40, 92, 73], ⟨57, true, (7391/40000)⟩⟩, ⟨.polynomial 32, [88, 54, 84], ⟨239, false, (318717/500000)⟩⟩, ⟨.polynomial 87, [70, 53, 24], ⟨24, false, (1579/4000)⟩⟩, ⟨.polynomial 33, [26, 88, 103], ⟨69, false, (131589/1000000)⟩⟩]
def state18 : List Endpoint := [⟨69, false, (131589/1000000)⟩, ⟨24, false, (1579/4000)⟩, ⟨239, false, (318717/500000)⟩, ⟨57, true, (7391/40000)⟩, ⟨36, true, (238139/1000000)⟩, ⟨479, true, (284641/1000000)⟩, ⟨456, true, (247201/1000000)⟩, ⟨569, true, (17783/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨69, false, (131589/1000000)⟩, ⟨24, false, (1579/4000)⟩, ⟨239, false, (318717/500000)⟩, ⟨57, true, (7391/40000)⟩, ⟨36, true, (238139/1000000)⟩, ⟨479, true, (284641/1000000)⟩, ⟨456, true, (247201/1000000)⟩, ⟨569, true, (17783/100000)⟩, ⟨256, true, (231013/1000000)⟩, ⟨268, true, (2739/12500)⟩, ⟨279, true, (194797/1000000)⟩, ⟨19, true, (141167/1000000)⟩, ⟨245, true, (426787/1000000)⟩, ⟨146, true, (226821/1000000)⟩, ⟨367, true, (9769/100000)⟩, ⟨369, true, (250389/1000000)⟩, ⟨236, true, (22491/100000)⟩, ⟨689, true, (239193/1000000)⟩, ⟨469, true, (170263/500000)⟩, ⟨67, true, (25913/200000)⟩, ⟨457, true, (32653/200000)⟩, ⟨16, true, (32181/250000)⟩, ⟨169, true, (110807/1000000)⟩, ⟨246, false, (527619/1000000)⟩, ⟨26, true, (142303/1000000)⟩, ⟨168, true, (9413/100000)⟩, ⟨478, true, (122543/1000000)⟩, ⟨147, true, (115433/500000)⟩, ⟨347, true, (83761/500000)⟩, ⟨247, true, (18389/125000)⟩, ⟨138, true, (5033/40000)⟩, ⟨389, true, (4077/40000)⟩, ⟨267, true, (62871/500000)⟩, ⟨234, true, (66917/500000)⟩, ⟨28, true, (49551/500000)⟩, ⟨68, true, (58827/250000)⟩, ⟨24, true, (102941/500000)⟩, ⟨46, true, (313761/1000000)⟩, ⟨79, true, (374917/1000000)⟩, ⟨689, false, (231489/500000)⟩, ⟨17, false, (211551/500000)⟩, ⟨46, false, (22901/62500)⟩, ⟨36, false, (377541/1000000)⟩, ⟨26, false, (45223/250000)⟩, ⟨149, false, (179693474893/550000000000)⟩, ⟨129, false, (91723/250000)⟩, ⟨125, false, (12813696663/15750250000)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2367502622239/3451250000000)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨29, false, (91723/250000)⟩, ⟨23, false, (6898311/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (158277/250000)⟩, ⟨349, true, (1151100767761/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (50316307979/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (6778357642027/12550000000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (5022357591/10000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (10050747777/25000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (158277/250000)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 29, 32, 33, 34, 35, 37, 38, 39, 40, 41, 43, 46, 55, 62, 63, 68, 70, 71, 72, 73, 75, 76, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 33, [24, 75, 69], ⟨29, true, (328303/1000000)⟩⟩, ⟨.polynomial 34, [5, 76, 16], ⟨39, true, (72691/125000)⟩⟩, ⟨.polynomial 35, [81, 5, 22], ⟨45, true, (5513/12500)⟩⟩, ⟨.polynomial 88, [55, 40, 24], ⟨146, false, (38813/125000)⟩⟩, ⟨.polynomial 36, [83, 23, 65], ⟨46, true, (63113/200000)⟩⟩, ⟨.polynomial 37, [0, 56, 80], ⟨469, false, (86153/200000)⟩⟩, ⟨.polynomial 89, [85, 44, 11], ⟨49, true, (376279/500000)⟩⟩, ⟨.polynomial 38, [84, 82, 14], ⟨59, true, (36383/100000)⟩⟩]
def state19 : List Endpoint := [⟨59, true, (36383/100000)⟩, ⟨49, true, (376279/500000)⟩, ⟨469, false, (86153/200000)⟩, ⟨46, true, (63113/200000)⟩, ⟨146, false, (38813/125000)⟩, ⟨45, true, (5513/12500)⟩, ⟨39, true, (72691/125000)⟩, ⟨29, true, (328303/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 90, [48, 27, 67], ⟨16, false, (200537/1000000)⟩⟩, ⟨.polynomial 90, [30, 28, 68], ⟨17, true, (351289/1000000)⟩⟩, ⟨.polynomial 40, [45, 85, 27], ⟨89, true, (567501/1000000)⟩⟩, ⟨.polynomial 41, [27, 81, 75], ⟨123, true, (41091/100000)⟩⟩, ⟨.polynomial 91, [35, 81, 6], ⟨249, false, (108173/125000)⟩⟩, ⟨.polynomial 92, [42, 23, 18], ⟨249, true, (12531/20000)⟩⟩, ⟨.polynomial 43, [84, 46, 73], ⟨127, true, (155871/500000)⟩⟩, ⟨.polynomial 93, [85, 24, 40], ⟨128, true, (13/32)⟩⟩]
def state20 : List Endpoint := [⟨128, true, (13/32)⟩, ⟨127, true, (155871/500000)⟩, ⟨249, true, (12531/20000)⟩, ⟨249, false, (108173/125000)⟩, ⟨123, true, (41091/100000)⟩, ⟨89, true, (567501/1000000)⟩, ⟨17, true, (351289/1000000)⟩, ⟨16, false, (200537/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [86, 85, 38], ⟨129, true, (296807/1000000)⟩⟩, ⟨.polynomial 45, [45, 31, 78], ⟨346, true, (89553/250000)⟩⟩, ⟨.polynomial 94, [79, 44, 76], ⟨468, true, (308543/1000000)⟩⟩, ⟨.polynomial 95, [0, 37, 58], ⟨489, true, (186091/1000000)⟩⟩, ⟨.polynomial 46, [1, 61], ⟨48, true, (198029/1000000)⟩⟩, ⟨.polynomial 47, [2, 44], ⟨248, true, (149409/1000000)⟩⟩, ⟨.polynomial 48, [7, 67], ⟨279, true, (199937/1000000)⟩⟩, ⟨.polynomial 96, [29, 19], ⟨145, true, (172169/1000000)⟩⟩]
def state21 : List Endpoint := [⟨145, true, (172169/1000000)⟩, ⟨279, true, (199937/1000000)⟩, ⟨248, true, (149409/1000000)⟩, ⟨48, true, (198029/1000000)⟩, ⟨489, true, (186091/1000000)⟩, ⟨468, true, (308543/1000000)⟩, ⟨346, true, (89553/250000)⟩, ⟨129, true, (296807/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 0,4, true⟩, [80, 93, 99, 48, 60, 75], ⟨46, false, (72327/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,8, true⟩, [81, 94, 100, 49, 59, 73], ⟨68, false, (203513/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,4, true⟩, [82, 95, 101, 50, 27, 13], ⟨246, false, (52673/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [83, 96, 102, 51, 24, 39, 89], ⟨456, true, (265829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,9, false⟩, [84, 97, 103, 52, 21, 14], ⟨469, true, (349577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 1,9, true⟩, [85, 98, 104, 53, 40, 12], ⟨169, true, (111017/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 8,9, false⟩, [86, 99, 105, 54, 19, 98], ⟨689, true, (61471/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [86, 95, 52, 35, 109, 96], ⟨156, true, (180131/1000000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (180131/1000000)⟩, ⟨689, true, (61471/250000)⟩, ⟨169, true, (111017/1000000)⟩, ⟨469, true, (349577/1000000)⟩, ⟨456, true, (265829/1000000)⟩, ⟨246, false, (52673/100000)⟩, ⟨68, false, (203513/500000)⟩, ⟨46, false, (72327/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 1,8, true⟩, [87, 96, 53, 36, 108, 62], ⟨168, true, (95311/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,8, false⟩, [85, 46, 54, 28, 12, 109], ⟨68, true, (61083/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [86, 47, 55, 29, 118, 67, 22], ⟨236, true, (233211/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [87, 48, 56, 30, 69, 13, 19], ⟨268, true, (118211/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,8, false⟩, [88, 49, 57, 31, 117, 103, 66], ⟨368, true, (26689/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,1, true⟩, [89, 50, 58, 32, 89], ⟨146, false, (3087/10000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [90, 65, 28, 117, 74, 111], ⟨247, true, (148837/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 0,1, false⟩, [14, 100, 58, 118, 91, 30], ⟨17, false, (16691/40000)⟩⟩]
def state23 : List Endpoint := [⟨17, false, (16691/40000)⟩, ⟨247, true, (148837/1000000)⟩, ⟨146, false, (3087/10000)⟩, ⟨368, true, (26689/250000)⟩, ⟨268, true, (118211/500000)⟩, ⟨236, true, (233211/1000000)⟩, ⟨68, true, (61083/250000)⟩, ⟨168, true, (95311/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨17, false, (16691/40000)⟩, ⟨247, true, (148837/1000000)⟩, ⟨146, false, (3087/10000)⟩, ⟨368, true, (26689/250000)⟩, ⟨268, true, (118211/500000)⟩, ⟨236, true, (233211/1000000)⟩, ⟨68, true, (61083/250000)⟩, ⟨168, true, (95311/1000000)⟩, ⟨156, true, (180131/1000000)⟩, ⟨689, true, (61471/250000)⟩, ⟨169, true, (111017/1000000)⟩, ⟨469, true, (349577/1000000)⟩, ⟨456, true, (265829/1000000)⟩, ⟨246, false, (52673/100000)⟩, ⟨68, false, (203513/500000)⟩, ⟨46, false, (72327/200000)⟩, ⟨145, true, (172169/1000000)⟩, ⟨279, true, (199937/1000000)⟩, ⟨248, true, (149409/1000000)⟩, ⟨48, true, (198029/1000000)⟩, ⟨489, true, (186091/1000000)⟩, ⟨468, true, (308543/1000000)⟩, ⟨346, true, (89553/250000)⟩, ⟨127, true, (155871/500000)⟩, ⟨249, false, (108173/125000)⟩, ⟨59, true, (36383/100000)⟩, ⟨49, true, (376279/500000)⟩, ⟨46, true, (63113/200000)⟩, ⟨45, true, (5513/12500)⟩, ⟨39, true, (72691/125000)⟩, ⟨29, true, (328303/1000000)⟩, ⟨69, false, (131589/1000000)⟩, ⟨24, false, (1579/4000)⟩, ⟨239, false, (318717/500000)⟩, ⟨479, true, (284641/1000000)⟩, ⟨569, true, (17783/100000)⟩, ⟨256, true, (231013/1000000)⟩, ⟨19, true, (141167/1000000)⟩, ⟨146, true, (226821/1000000)⟩, ⟨367, true, (9769/100000)⟩, ⟨369, true, (250389/1000000)⟩, ⟨67, true, (25913/200000)⟩, ⟨16, true, (32181/250000)⟩, ⟨26, true, (142303/1000000)⟩, ⟨389, true, (4077/40000)⟩, ⟨24, true, (102941/500000)⟩, ⟨79, true, (374917/1000000)⟩, ⟨36, false, (377541/1000000)⟩, ⟨26, false, (45223/250000)⟩, ⟨149, false, (179693474893/550000000000)⟩, ⟨129, false, (91723/250000)⟩, ⟨125, false, (12813696663/15750250000)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2367502622239/3451250000000)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨29, false, (91723/250000)⟩, ⟨23, false, (6898311/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (158277/250000)⟩, ⟨349, true, (1151100767761/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (50316307979/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (6778357642027/12550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (5022357591/10000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (158277/250000)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 32, 33, 35, 37, 38, 39, 40, 41, 42, 45, 47, 48, 51, 53, 54, 55, 59, 61, 64, 71, 76, 78, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 119, 120, 122, 123, 124] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 0,6, false⟩, [15, 65, 41, 81, 15], ⟨67, false, (35127/200000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 0,9, false⟩, [16, 66, 42, 82, 57, 32], ⟨79, false, (441477/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 2,6, false⟩, [17, 67, 43, 83, 45, 15], ⟨267, false, (109611/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 2,9, false⟩, [18, 68, 44, 84, 33, 27, 76], ⟨279, false, (155973/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 3,4, false⟩, [19, 69, 45, 85, 88, 26], ⟨347, true, (172873/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,5, false⟩, [20, 70, 46, 86, 33, 17], ⟨457, true, (90891/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [21, 71, 47, 87, 88, 44], ⟨147, true, (236803/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,8, true⟩, [22, 72, 48, 88, 26, 28], ⟨478, true, (4071/31250)⟩⟩]
def state24 : List Endpoint := [⟨478, true, (4071/31250)⟩, ⟨147, true, (236803/1000000)⟩, ⟨457, true, (90891/500000)⟩, ⟨347, true, (172873/1000000)⟩, ⟨279, false, (155973/500000)⟩, ⟨267, false, (109611/500000)⟩, ⟨79, false, (441477/1000000)⟩, ⟨67, false, (35127/200000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 5,9, false⟩, [23, 73, 49, 89, 33, 74, 43], ⟨579, true, (184463/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 1,6, true⟩, [24, 74, 50, 90, 51, 11], ⟨167, false, (116823/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,2, false⟩, [66, 21, 88, 37, 55, 40], ⟨26, true, (29249/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [67, 22, 89, 38, 95, 40], ⟨36, true, (31679/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [68, 23, 90, 39, 94, 49], ⟨16, true, (32493/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,9, true⟩, [69, 24, 91, 40, 72, 83], ⟨369, false, (380581/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 8,9, true⟩, [70, 25, 92, 41, 67, 34], ⟨689, false, (429219/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [71, 49, 61, 96, 60, 45], ⟨27, true, (128341/1000000)⟩⟩]
def state25 : List Endpoint := [⟨27, true, (128341/1000000)⟩, ⟨689, false, (429219/1000000)⟩, ⟨369, false, (380581/1000000)⟩, ⟨16, true, (32493/250000)⟩, ⟨36, true, (31679/125000)⟩, ⟨26, true, (29249/200000)⟩, ⟨167, false, (116823/1000000)⟩, ⟨579, true, (184463/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [71, 24, 3, 96, 0, 91, 39], ⟨267, true, (33367/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [17, 80, 58, 4, 42, 81, 8], ⟨569, true, (181849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [70, 12, 93, 19, 7, 45, 98], ⟨67, true, (139011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [71, 13, 94, 20, 49, 45, 44], ⟨79, true, (198037/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [72, 14, 95, 21, 93, 31, 2], ⟨679, true, (37293/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,1, false⟩, [34, 86, 4, 22, 97, 37, 29], ⟨157, true, (119691/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [72, 32, 95, 96, 97, 0, 13], ⟨567, true, (153289/1000000)⟩⟩, ⟨.polynomial 0, [12, 101, 96], ⟨29, true, (66449/200000)⟩⟩]
def state26 : List Endpoint := [⟨29, true, (66449/200000)⟩, ⟨567, true, (153289/1000000)⟩, ⟨157, true, (119691/500000)⟩, ⟨679, true, (37293/250000)⟩, ⟨79, true, (198037/500000)⟩, ⟨67, true, (139011/1000000)⟩, ⟨569, true, (181849/1000000)⟩, ⟨267, true, (33367/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 51, [12, 102, 64], ⟨39, true, (596821/1000000)⟩⟩, ⟨.polynomial 52, [106, 6, 90], ⟨46, true, (325011/1000000)⟩⟩, ⟨.polynomial 53, [82, 0, 104], ⟨469, false, (421319/1000000)⟩⟩, ⟨.polynomial 54, [108, 7, 61], ⟨49, true, (154743/200000)⟩⟩, ⟨.polynomial 54, [84, 109, 8], ⟨479, false, (21891/62500)⟩⟩, ⟨.polynomial 55, [109, 107, 11], ⟨59, true, (367849/1000000)⟩⟩, ⟨.polynomial 97, [17, 11, 93], ⟨17, true, (361983/1000000)⟩⟩, ⟨.polynomial 97, [31, 12, 94], ⟨16, false, (11579/62500)⟩⟩]
def state27 : List Endpoint := [⟨16, false, (11579/62500)⟩, ⟨17, true, (361983/1000000)⟩, ⟨59, true, (367849/1000000)⟩, ⟨479, false, (21891/62500)⟩, ⟨49, true, (154743/200000)⟩, ⟨469, false, (421319/1000000)⟩, ⟨46, true, (325011/1000000)⟩, ⟨39, true, (596821/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨16, false, (11579/62500)⟩, ⟨17, true, (361983/1000000)⟩, ⟨59, true, (367849/1000000)⟩, ⟨479, false, (21891/62500)⟩, ⟨49, true, (154743/200000)⟩, ⟨469, false, (421319/1000000)⟩, ⟨46, true, (325011/1000000)⟩, ⟨39, true, (596821/1000000)⟩, ⟨29, true, (66449/200000)⟩, ⟨567, true, (153289/1000000)⟩, ⟨679, true, (37293/250000)⟩, ⟨79, true, (198037/500000)⟩, ⟨67, true, (139011/1000000)⟩, ⟨267, true, (33367/250000)⟩, ⟨689, false, (429219/1000000)⟩, ⟨369, false, (380581/1000000)⟩, ⟨16, true, (32493/250000)⟩, ⟨167, false, (116823/1000000)⟩, ⟨579, true, (184463/1000000)⟩, ⟨478, true, (4071/31250)⟩, ⟨147, true, (236803/1000000)⟩, ⟨347, true, (172873/1000000)⟩, ⟨279, false, (155973/500000)⟩, ⟨267, false, (109611/500000)⟩, ⟨79, false, (441477/1000000)⟩, ⟨67, false, (35127/200000)⟩, ⟨17, false, (16691/40000)⟩, ⟨247, true, (148837/1000000)⟩, ⟨368, true, (26689/250000)⟩, ⟨268, true, (118211/500000)⟩, ⟨236, true, (233211/1000000)⟩, ⟨68, true, (61083/250000)⟩, ⟨168, true, (95311/1000000)⟩, ⟨689, true, (61471/250000)⟩, ⟨169, true, (111017/1000000)⟩, ⟨246, false, (52673/100000)⟩, ⟨68, false, (203513/500000)⟩, ⟨46, false, (72327/200000)⟩, ⟨279, true, (199937/1000000)⟩, ⟨248, true, (149409/1000000)⟩, ⟨48, true, (198029/1000000)⟩, ⟨127, true, (155871/500000)⟩, ⟨249, false, (108173/125000)⟩, ⟨24, false, (1579/4000)⟩, ⟨239, false, (318717/500000)⟩, ⟨479, true, (284641/1000000)⟩, ⟨256, true, (231013/1000000)⟩, ⟨19, true, (141167/1000000)⟩, ⟨367, true, (9769/100000)⟩, ⟨389, true, (4077/40000)⟩, ⟨36, false, (377541/1000000)⟩, ⟨26, false, (45223/250000)⟩, ⟨149, false, (179693474893/550000000000)⟩, ⟨129, false, (91723/250000)⟩, ⟨125, false, (12813696663/15750250000)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2367502622239/3451250000000)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨29, false, (91723/250000)⟩, ⟨23, false, (6898311/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (158277/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (50316307979/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (5022357591/10000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨35, true, (158277/250000)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 41, 42, 45, 46, 47, 49, 50, 51, 55, 56, 64, 65, 66, 68, 69, 71, 76, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 56, [31, 78, 33], ⟨89, true, (36451/62500)⟩⟩, ⟨.polynomial 2, [31, 76, 71], ⟨123, true, (419211/1000000)⟩⟩, ⟨.polynomial 98, [29, 43, 22], ⟨124, true, (348691/500000)⟩⟩, ⟨.polynomial 99, [30, 16, 70], ⟨246, true, (75061/200000)⟩⟩, ⟨.polynomial 100, [31, 42, 49], ⟨249, true, (126683/200000)⟩⟩, ⟨.polynomial 58, [80, 18, 70], ⟨127, true, (79867/250000)⟩⟩, ⟨.polynomial 3, [81, 35, 38], ⟨128, true, (424733/1000000)⟩⟩, ⟨.polynomial 59, [82, 81, 41], ⟨129, true, (297017/1000000)⟩⟩]
def state28 : List Endpoint := [⟨129, true, (297017/1000000)⟩, ⟨128, true, (424733/1000000)⟩, ⟨127, true, (79867/250000)⟩, ⟨249, true, (126683/200000)⟩, ⟨246, true, (75061/200000)⟩, ⟨124, true, (348691/500000)⟩, ⟨123, true, (419211/1000000)⟩, ⟨89, true, (36451/62500)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 101, [29, 77, 28], ⟨134, true, (125669/250000)⟩⟩, ⟨.polynomial 60, [30, 57, 76], ⟨346, true, (363563/1000000)⟩⟩, ⟨.polynomial 61, [77, 29, 74], ⟨468, true, (19767/62500)⟩⟩, ⟨.polynomial 4, [96, 15, 19, 95, 72], ⟨24, true, (43337/200000)⟩⟩, ⟨.polynomial 5, [97, 14, 20, 95, 73], ⟨25, true, (150301/500000)⟩⟩, ⟨.polynomial 62, [1, 24, 21, 94, 71], ⟨27, true, (27813/200000)⟩⟩, ⟨.polynomial 102, [98, 92, 21, 20, 72], ⟨36, true, (132949/500000)⟩⟩, ⟨.polynomial 7, [21, 94, 55, 31, 74], ⟨68, true, (3137/12500)⟩⟩]
def state29 : List Endpoint := [⟨68, true, (3137/12500)⟩, ⟨36, true, (132949/500000)⟩, ⟨27, true, (27813/200000)⟩, ⟨25, true, (150301/500000)⟩, ⟨24, true, (43337/200000)⟩, ⟨468, true, (19767/62500)⟩, ⟨346, true, (363563/1000000)⟩, ⟨134, true, (125669/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 8, [98, 94, 22, 63, 74], ⟨16, true, (3289/25000)⟩⟩, ⟨.polynomial 103, [60, 61, 102, 12, 25], ⟨234, false, (580053/1000000)⟩⟩, ⟨.polynomial 63, [103, 91, 26, 95, 62], ⟨28, true, (107201/1000000)⟩⟩, ⟨.polynomial 104, [104, 68, 26, 96, 63], ⟨38, true, (20389/200000)⟩⟩, ⟨.polynomial 105, [18, 92, 97, 11, 2], ⟨138, true, (73903/500000)⟩⟩, ⟨.polynomial 13, [9, 41, 102, 18, 80], ⟨247, true, (38569/250000)⟩⟩, ⟨.polynomial 68, [10, 11, 28, 61, 57], ⟨48, true, (222297/1000000)⟩⟩, ⟨.polynomial 14, [107, 90, 104, 13, 60], ⟨347, true, (174249/1000000)⟩⟩]
def state30 : List Endpoint := [⟨347, true, (174249/1000000)⟩, ⟨48, true, (222297/1000000)⟩, ⟨247, true, (38569/250000)⟩, ⟨138, true, (73903/500000)⟩, ⟨38, true, (20389/200000)⟩, ⟨28, true, (107201/1000000)⟩, ⟨234, false, (580053/1000000)⟩, ⟨16, true, (3289/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 70, [105, 13, 1, 91, 61], ⟨478, true, (138501/1000000)⟩⟩, ⟨.polynomial 15, [23, 91, 17, 96, 79], ⟨139, true, (279059/1000000)⟩⟩, ⟨.polynomial 106, [11, 100, 104, 56, 77], ⟨369, true, (256601/1000000)⟩⟩, ⟨.polynomial 17, [33, 101, 105, 23, 32], ⟨26, true, (19323/125000)⟩⟩, ⟨.polynomial 17, [34, 102, 106, 24, 79], ⟨469, true, (72009/200000)⟩⟩, ⟨.polynomial 17, [80, 34, 35, 103, 107], ⟨246, false, (494487/1000000)⟩⟩, ⟨.polynomial 107, [2, 95, 42, 105, 30], ⟨267, true, (7369/50000)⟩⟩, ⟨.polynomial 18, [14, 105, 109, 106, 82], ⟨169, true, (2309/20000)⟩⟩]
def state31 : List Endpoint := [⟨169, true, (2309/20000)⟩, ⟨267, true, (7369/50000)⟩, ⟨246, false, (494487/1000000)⟩, ⟨469, true, (72009/200000)⟩, ⟨26, true, (19323/125000)⟩, ⟨369, true, (256601/1000000)⟩, ⟨139, true, (279059/1000000)⟩, ⟨478, true, (138501/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨169, true, (2309/20000)⟩, ⟨267, true, (7369/50000)⟩, ⟨246, false, (494487/1000000)⟩, ⟨469, true, (72009/200000)⟩, ⟨26, true, (19323/125000)⟩, ⟨369, true, (256601/1000000)⟩, ⟨139, true, (279059/1000000)⟩, ⟨478, true, (138501/1000000)⟩, ⟨347, true, (174249/1000000)⟩, ⟨247, true, (38569/250000)⟩, ⟨138, true, (73903/500000)⟩, ⟨38, true, (20389/200000)⟩, ⟨28, true, (107201/1000000)⟩, ⟨16, true, (3289/25000)⟩, ⟨68, true, (3137/12500)⟩, ⟨27, true, (27813/200000)⟩, ⟨25, true, (150301/500000)⟩, ⟨24, true, (43337/200000)⟩, ⟨346, true, (363563/1000000)⟩, ⟨134, true, (125669/250000)⟩, ⟨128, true, (424733/1000000)⟩, ⟨127, true, (79867/250000)⟩, ⟨123, true, (419211/1000000)⟩, ⟨89, true, (36451/62500)⟩, ⟨17, true, (361983/1000000)⟩, ⟨59, true, (367849/1000000)⟩, ⟨479, false, (21891/62500)⟩, ⟨49, true, (154743/200000)⟩, ⟨469, false, (421319/1000000)⟩, ⟨46, true, (325011/1000000)⟩, ⟨29, true, (66449/200000)⟩, ⟨567, true, (153289/1000000)⟩, ⟨679, true, (37293/250000)⟩, ⟨79, true, (198037/500000)⟩, ⟨67, true, (139011/1000000)⟩, ⟨689, false, (429219/1000000)⟩, ⟨369, false, (380581/1000000)⟩, ⟨167, false, (116823/1000000)⟩, ⟨579, true, (184463/1000000)⟩, ⟨279, false, (155973/500000)⟩, ⟨267, false, (109611/500000)⟩, ⟨79, false, (441477/1000000)⟩, ⟨67, false, (35127/200000)⟩, ⟨17, false, (16691/40000)⟩, ⟨368, true, (26689/250000)⟩, ⟨268, true, (118211/500000)⟩, ⟨68, false, (203513/500000)⟩, ⟨248, true, (149409/1000000)⟩, ⟨249, false, (108173/125000)⟩, ⟨256, true, (231013/1000000)⟩, ⟨19, true, (141167/1000000)⟩, ⟨36, false, (377541/1000000)⟩, ⟨26, false, (45223/250000)⟩, ⟨149, false, (179693474893/550000000000)⟩, ⟨129, false, (91723/250000)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (2367502622239/3451250000000)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨29, false, (91723/250000)⟩, ⟨23, false, (6898311/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 23, 25, 26, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 46, 47, 49, 50, 54, 55, 56, 57, 58, 60, 61, 68, 71, 74, 78, 79, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 104, 106, 107, 108, 109, 110, 112, 113, 114, 116, 117] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 108, [14, 71, 75, 45, 52], ⟨689, true, (62643/250000)⟩⟩, ⟨.polynomial 109, [30, 6, 76, 19, 29], ⟨36, true, (69549/250000)⟩⟩, ⟨.polynomial 74, [31, 67, 15, 68, 44], ⟨146, true, (241757/1000000)⟩⟩, ⟨.polynomial 75, [32, 3, 78, 0, 31], ⟨16, true, (142423/1000000)⟩⟩, ⟨.polynomial 110, [50, 41, 0, 68, 38], ⟨168, false, (246777/1000000)⟩⟩, ⟨.polynomial 76, [20, 43, 38, 78, 44], ⟨57, true, (100157/500000)⟩⟩, ⟨.polynomial 77, [83, 37, 0, 72, 48], ⟨457, true, (37447/200000)⟩⟩, ⟨.polynomial 111, [84, 72, 31, 73, 49], ⟨147, true, (60229/250000)⟩⟩]
def state32 : List Endpoint := [⟨147, true, (60229/250000)⟩, ⟨457, true, (37447/200000)⟩, ⟨57, true, (100157/500000)⟩, ⟨168, false, (246777/1000000)⟩, ⟨16, true, (142423/1000000)⟩, ⟨146, true, (241757/1000000)⟩, ⟨36, true, (69549/250000)⟩, ⟨689, true, (62643/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 78, [85, 40, 41, 74, 34], ⟨67, true, (144773/1000000)⟩⟩, ⟨.polynomial 22, [31, 38, 78, 26, 81, 88, 68], ⟨236, true, (246489/1000000)⟩⟩, ⟨.polynomial 23, [79, 37, 10, 89, 16, 39, 69], ⟨369, true, (52831/200000)⟩⟩, ⟨.polynomial 112, [80, 34, 55, 61, 21, 86, 72], ⟨168, true, (102089/1000000)⟩⟩, ⟨.polynomial 80, [77, 39, 78, 62, 4, 87, 53], ⟨146, true, (60869/250000)⟩⟩, ⟨.polynomial 24, [42, 86, 79, 29, 90, 62, 55], ⟨245, true, (453589/1000000)⟩⟩, ⟨.polynomial 25, [92, 85, 41, 86, 67, 66, 16], ⟨19, true, (3913/25000)⟩⟩, ⟨.polynomial 82, [82, 30, 40, 24, 42, 88, 75], ⟨279, true, (8259/40000)⟩⟩]
def state33 : List Endpoint := [⟨279, true, (8259/40000)⟩, ⟨19, true, (3913/25000)⟩, ⟨245, true, (453589/1000000)⟩, ⟨146, true, (60869/250000)⟩, ⟨168, true, (102089/1000000)⟩, ⟨369, true, (52831/200000)⟩, ⟨236, true, (246489/1000000)⟩, ⟨67, true, (144773/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 83, [3, 28, 12, 63, 45, 36, 75], ⟨268, true, (246249/1000000)⟩⟩, ⟨.polynomial 113, [46, 23, 92, 36, 44, 86, 45], ⟨13, true, (248507/500000)⟩⟩, ⟨.polynomial 114, [98, 84, 8, 95, 22, 26, 69], ⟨247, true, (38743/250000)⟩⟩, ⟨.polynomial 28, [90, 96, 94, 0, 49, 85, 71], ⟨479, true, (2983/10000)⟩⟩, ⟨.polynomial 29, [36, 0, 93, 47, 35, 87, 68], ⟨57, true, (201711/1000000)⟩⟩, ⟨.polynomial 115, [91, 93, 68, 90, 95, 8, 16], ⟨234, true, (183109/1000000)⟩⟩, ⟨.polynomial 116, [39, 87, 51, 43, 26, 14, 65], ⟨246, true, (386373/1000000)⟩⟩, ⟨.polynomial 117, [40, 87, 70, 14, 35, 89, 63], ⟨48, true, (23607/100000)⟩⟩]
def state34 : List Endpoint := [⟨48, true, (23607/100000)⟩, ⟨246, true, (386373/1000000)⟩, ⟨234, true, (183109/1000000)⟩, ⟨57, true, (201711/1000000)⟩, ⟨479, true, (2983/10000)⟩, ⟨247, true, (38743/250000)⟩, ⟨13, true, (248507/500000)⟩, ⟨268, true, (246249/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨48, true, (23607/100000)⟩, ⟨246, true, (386373/1000000)⟩, ⟨234, true, (183109/1000000)⟩, ⟨57, true, (201711/1000000)⟩, ⟨479, true, (2983/10000)⟩, ⟨247, true, (38743/250000)⟩, ⟨13, true, (248507/500000)⟩, ⟨268, true, (246249/1000000)⟩, ⟨279, true, (8259/40000)⟩, ⟨19, true, (3913/25000)⟩, ⟨245, true, (453589/1000000)⟩, ⟨146, true, (60869/250000)⟩, ⟨168, true, (102089/1000000)⟩, ⟨369, true, (52831/200000)⟩, ⟨236, true, (246489/1000000)⟩, ⟨67, true, (144773/1000000)⟩, ⟨147, true, (60229/250000)⟩, ⟨457, true, (37447/200000)⟩, ⟨16, true, (142423/1000000)⟩, ⟨36, true, (69549/250000)⟩, ⟨689, true, (62643/250000)⟩, ⟨169, true, (2309/20000)⟩, ⟨267, true, (7369/50000)⟩, ⟨246, false, (494487/1000000)⟩, ⟨469, true, (72009/200000)⟩, ⟨26, true, (19323/125000)⟩, ⟨478, true, (138501/1000000)⟩, ⟨347, true, (174249/1000000)⟩, ⟨138, true, (73903/500000)⟩, ⟨38, true, (20389/200000)⟩, ⟨24, true, (43337/200000)⟩, ⟨59, true, (367849/1000000)⟩, ⟨46, true, (325011/1000000)⟩, ⟨29, true, (66449/200000)⟩, ⟨79, true, (198037/500000)⟩, ⟨689, false, (429219/1000000)⟩, ⟨369, false, (380581/1000000)⟩, ⟨36, false, (377541/1000000)⟩, ⟨26, false, (45223/250000)⟩, ⟨129, false, (91723/250000)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨29, false, (91723/250000)⟩, ⟨23, false, (6898311/50200000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 25, 26, 27, 28, 31, 32, 34, 35, 41, 49, 53, 54, 57, 59, 60, 75, 76, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 118, [6, 48, 28, 15, 29, 49, 42], ⟨367, true, (51197/500000)⟩⟩, ⟨.polynomial 119, [64, 21, 59, 60, 30, 56, 37], ⟨28, true, (108867/1000000)⟩⟩, ⟨.polynomial 32, [49, 35, 47], ⟨239, false, (618727/1000000)⟩⟩, ⟨.polynomial 87, [41, 35, 26], ⟨24, false, (10949/31250)⟩⟩, ⟨.polynomial 33, [29, 63, 59], ⟨29, true, (42573/125000)⟩⟩, ⟨.polynomial 34, [24, 64, 18], ⟨39, true, (635351/1000000)⟩⟩, ⟨.polynomial 35, [67, 9, 23], ⟨45, true, (240973/500000)⟩⟩, ⟨.polynomial 88, [39, 25, 18], ⟨14, true, (71091/100000)⟩⟩]
def state35 : List Endpoint := [⟨14, true, (71091/100000)⟩, ⟨45, true, (240973/500000)⟩, ⟨39, true, (635351/1000000)⟩, ⟨29, true, (42573/125000)⟩, ⟨24, false, (10949/31250)⟩, ⟨239, false, (618727/1000000)⟩, ⟨28, true, (108867/1000000)⟩, ⟨367, true, (51197/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 36, [69, 23, 58], ⟨46, true, (330773/1000000)⟩⟩, ⟨.polynomial 37, [0, 52, 68], ⟨469, false, (415557/1000000)⟩⟩, ⟨.polynomial 89, [71, 44, 14], ⟨49, true, (393687/500000)⟩⟩, ⟨.polynomial 90, [29, 26, 60], ⟨17, true, (95049/250000)⟩⟩, ⟨.polynomial 41, [26, 68, 65], ⟨123, true, (432489/1000000)⟩⟩, ⟨.polynomial 120, [14, 69, 24], ⟨124, true, (722849/1000000)⟩⟩, ⟨.polynomial 91, [37, 69, 4], ⟨249, false, (204261/250000)⟩⟩, ⟨.polynomial 92, [20, 23, 19], ⟨249, true, (659747/1000000)⟩⟩]
def state36 : List Endpoint := [⟨249, true, (659747/1000000)⟩, ⟨249, false, (204261/250000)⟩, ⟨124, true, (722849/1000000)⟩, ⟨123, true, (432489/1000000)⟩, ⟨17, true, (95049/250000)⟩, ⟨49, true, (393687/500000)⟩, ⟨469, false, (415557/1000000)⟩, ⟨46, true, (330773/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 43, [72, 38, 65], ⟨127, true, (16669/50000)⟩⟩, ⟨.polynomial 93, [73, 24, 29], ⟨128, true, (220669/500000)⟩⟩, ⟨.polynomial 44, [74, 73, 39], ⟨129, true, (6029/20000)⟩⟩, ⟨.polynomial 45, [46, 18, 69], ⟨346, true, (369643/1000000)⟩⟩, ⟨.polynomial 121, [0, 56, 44], ⟨349, true, (349107/1000000)⟩⟩, ⟨.polynomial 94, [71, 47, 69], ⟨468, true, (324501/1000000)⟩⟩, ⟨.polynomial 95, [0, 46, 57], ⟨489, true, (255327/1000000)⟩⟩, ⟨.polynomial 47, [1, 46], ⟨248, true, (167647/1000000)⟩⟩]
def state37 : List Endpoint := [⟨248, true, (167647/1000000)⟩, ⟨489, true, (255327/1000000)⟩, ⟨468, true, (324501/1000000)⟩, ⟨349, true, (349107/1000000)⟩, ⟨346, true, (369643/1000000)⟩, ⟨129, true, (6029/20000)⟩, ⟨128, true, (220669/500000)⟩, ⟨127, true, (16669/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 48, [7, 63], ⟨279, true, (42763/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,4, true⟩, [71, 80, 84, 50, 55, 68], ⟨46, false, (358897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,8, true⟩, [72, 81, 85, 51, 24, 67], ⟨68, false, (8091/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,3, true⟩, [73, 82, 86, 52, 74, 24], ⟨236, false, (339889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,4, true⟩, [74, 83, 87, 53, 24, 13], ⟨246, false, (245823/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [75, 84, 88, 54, 22, 39, 80], ⟨456, true, (17687/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,9, false⟩, [76, 85, 89, 55, 19, 14], ⟨469, true, (366817/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 1,9, true⟩, [77, 86, 90, 56, 40, 12], ⟨169, true, (58043/500000)⟩⟩]
def state38 : List Endpoint := [⟨169, true, (58043/500000)⟩, ⟨469, true, (366817/1000000)⟩, ⟨456, true, (17687/62500)⟩, ⟨246, false, (245823/500000)⟩, ⟨236, false, (339889/1000000)⟩, ⟨68, false, (8091/20000)⟩, ⟨46, false, (358897/1000000)⟩, ⟨279, true, (42763/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨169, true, (58043/500000)⟩, ⟨469, true, (366817/1000000)⟩, ⟨456, true, (17687/62500)⟩, ⟨246, false, (245823/500000)⟩, ⟨236, false, (339889/1000000)⟩, ⟨68, false, (8091/20000)⟩, ⟨46, false, (358897/1000000)⟩, ⟨279, true, (42763/200000)⟩, ⟨248, true, (167647/1000000)⟩, ⟨489, true, (255327/1000000)⟩, ⟨468, true, (324501/1000000)⟩, ⟨349, true, (349107/1000000)⟩, ⟨346, true, (369643/1000000)⟩, ⟨128, true, (220669/500000)⟩, ⟨124, true, (722849/1000000)⟩, ⟨123, true, (432489/1000000)⟩, ⟨17, true, (95049/250000)⟩, ⟨49, true, (393687/500000)⟩, ⟨469, false, (415557/1000000)⟩, ⟨46, true, (330773/1000000)⟩, ⟨14, true, (71091/100000)⟩, ⟨45, true, (240973/500000)⟩, ⟨39, true, (635351/1000000)⟩, ⟨29, true, (42573/125000)⟩, ⟨24, false, (10949/31250)⟩, ⟨239, false, (618727/1000000)⟩, ⟨28, true, (108867/1000000)⟩, ⟨367, true, (51197/500000)⟩, ⟨48, true, (23607/100000)⟩, ⟨234, true, (183109/1000000)⟩, ⟨146, true, (60869/250000)⟩, ⟨67, true, (144773/1000000)⟩, ⟨147, true, (60229/250000)⟩, ⟨16, true, (142423/1000000)⟩, ⟨26, true, (19323/125000)⟩, ⟨24, true, (43337/200000)⟩, ⟨59, true, (367849/1000000)⟩, ⟨36, false, (377541/1000000)⟩, ⟨26, false, (45223/250000)⟩, ⟨245, false, (2278548587239/3451250000000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨29, false, (91723/250000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 43, 47, 48, 50, 57, 62, 63, 69, 70, 72, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [41, 30, 33, 19, 41], ⟨16, false, (8937/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [42, 31, 34, 20, 59, 30, 16], ⟨236, true, (129587/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [43, 32, 35, 21, 28, 10, 15], ⟨268, true, (16627/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,1, true⟩, [44, 33, 36, 22, 44], ⟨146, false, (279793/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [45, 36, 20, 60, 39, 18], ⟨247, true, (31721/200000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 0,1, false⟩, [11, 51, 36, 61, 46, 4], ⟨17, false, (81813/200000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 2,6, false⟩, [12, 52, 37, 62, 40, 9], ⟨267, false, (24599/125000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 3,4, false⟩, [13, 53, 38, 63, 64, 19], ⟨347, true, (88577/500000)⟩⟩]
def state39 : List Endpoint := [⟨347, true, (88577/500000)⟩, ⟨267, false, (24599/125000)⟩, ⟨17, false, (81813/200000)⟩, ⟨247, true, (31721/200000)⟩, ⟨146, false, (279793/1000000)⟩, ⟨268, true, (16627/62500)⟩, ⟨236, true, (129587/500000)⟩, ⟨16, false, (8937/50000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,4,6), 7, 4,5, false⟩, [14, 54, 39, 64, 29, 10], ⟨457, true, (24777/125000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,1, false⟩, [15, 55, 40, 65, 29, 39], ⟨147, true, (247307/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,8, true⟩, [16, 56, 41, 66, 38, 20], ⟨478, true, (145259/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 4,9, false⟩, [17, 57, 42, 67, 28, 12], ⟨479, true, (149541/500000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 1,6, true⟩, [18, 58, 43, 68, 45, 8], ⟨167, false, (24471/250000)⟩⟩, ⟨.barycentric ⟨(0,4,6), 7, 6,9, false⟩, [19, 59, 44, 69, 67, 31], ⟨679, false, (88047/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,2, false⟩, [54, 15, 68, 33, 49, 37], ⟨26, true, (15823/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [55, 16, 69, 34, 72, 37], ⟨36, true, (14259/50000)⟩⟩]
def state40 : List Endpoint := [⟨36, true, (14259/50000)⟩, ⟨26, true, (15823/100000)⟩, ⟨679, false, (88047/500000)⟩, ⟨167, false, (24471/250000)⟩, ⟨479, true, (149541/500000)⟩, ⟨478, true, (145259/1000000)⟩, ⟨147, true, (247307/1000000)⟩, ⟨457, true, (24777/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 4,1, false⟩, [10, 61, 47, 49, 36, 6], ⟨146, true, (247727/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [56, 8, 69, 12, 2, 36, 72], ⟨67, true, (146077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [57, 9, 70, 13, 41, 35, 54], ⟨79, true, (41007/100000)⟩⟩, ⟨.polynomial 0, [4, 73, 69], ⟨29, true, (34423/100000)⟩⟩, ⟨.polynomial 122, [4, 53, 68], ⟨13, true, (520603/1000000)⟩⟩, ⟨.polynomial 1, [40, 54, 4], ⟨14, true, (720923/1000000)⟩⟩, ⟨.polynomial 52, [78, 4, 68], ⟨46, true, (332077/1000000)⟩⟩, ⟨.polynomial 53, [63, 0, 77], ⟨469, false, (414253/1000000)⟩⟩]
def state41 : List Endpoint := [⟨469, false, (414253/1000000)⟩, ⟨46, true, (332077/1000000)⟩, ⟨14, true, (720923/1000000)⟩, ⟨13, true, (520603/1000000)⟩, ⟨29, true, (34423/100000)⟩, ⟨79, true, (41007/100000)⟩, ⟨67, true, (146077/1000000)⟩, ⟨146, true, (247727/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨469, false, (414253/1000000)⟩, ⟨46, true, (332077/1000000)⟩, ⟨14, true, (720923/1000000)⟩, ⟨13, true, (520603/1000000)⟩, ⟨29, true, (34423/100000)⟩, ⟨79, true, (41007/100000)⟩, ⟨67, true, (146077/1000000)⟩, ⟨146, true, (247727/1000000)⟩, ⟨679, false, (88047/500000)⟩, ⟨167, false, (24471/250000)⟩, ⟨479, true, (149541/500000)⟩, ⟨478, true, (145259/1000000)⟩, ⟨147, true, (247307/1000000)⟩, ⟨347, true, (88577/500000)⟩, ⟨267, false, (24599/125000)⟩, ⟨17, false, (81813/200000)⟩, ⟨247, true, (31721/200000)⟩, ⟨146, false, (279793/1000000)⟩, ⟨268, true, (16627/62500)⟩, ⟨236, true, (129587/500000)⟩, ⟨169, true, (58043/500000)⟩, ⟨246, false, (245823/500000)⟩, ⟨236, false, (339889/1000000)⟩, ⟨68, false, (8091/20000)⟩, ⟨46, false, (358897/1000000)⟩, ⟨279, true, (42763/200000)⟩, ⟨489, true, (255327/1000000)⟩, ⟨349, true, (349107/1000000)⟩, ⟨24, false, (10949/31250)⟩, ⟨239, false, (618727/1000000)⟩, ⟨367, true, (51197/500000)⟩, ⟨16, true, (142423/1000000)⟩, ⟨36, false, (377541/1000000)⟩, ⟨26, false, (45223/250000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (12813696663/15750250000)⟩, ⟨29, false, (91723/250000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (1083747377761/3451250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 27, 28, 29, 30, 31, 33, 35, 48, 49, 51, 57, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 54, [48, 5, 10], ⟨49, true, (100269/125000)⟩⟩, ⟨.polynomial 54, [35, 49, 6], ⟨479, false, (16813/50000)⟩⟩, ⟨.polynomial 97, [17, 8, 41], ⟨16, false, (42497/250000)⟩⟩, ⟨.polynomial 2, [22, 48, 45], ⟨123, true, (222587/500000)⟩⟩, ⟨.polynomial 100, [20, 29, 14], ⟨249, true, (335751/500000)⟩⟩, ⟨.polynomial 59, [50, 49, 25], ⟨129, true, (151043/500000)⟩⟩, ⟨.polynomial 101, [19, 47, 18], ⟨134, true, (517461/1000000)⟩⟩, ⟨.polynomial 60, [20, 37, 47], ⟨346, true, (93137/250000)⟩⟩]
def state42 : List Endpoint := [⟨346, true, (93137/250000)⟩, ⟨134, true, (517461/1000000)⟩, ⟨129, true, (151043/500000)⟩, ⟨249, true, (335751/500000)⟩, ⟨123, true, (222587/500000)⟩, ⟨16, false, (42497/250000)⟩, ⟨479, false, (16813/50000)⟩, ⟨49, true, (100269/125000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 61, [48, 19, 46], ⟨468, true, (331259/1000000)⟩⟩, ⟨.polynomial 4, [59, 8, 13, 58, 45], ⟨24, true, (112281/500000)⟩⟩, ⟨.polynomial 4, [38, 46, 60, 9, 14], ⟨34, false, (305673/500000)⟩⟩, ⟨.polynomial 123, [1, 58, 15, 12, 45], ⟨26, true, (6443/40000)⟩⟩, ⟨.polynomial 103, [40, 41, 62, 7, 16], ⟨234, false, (224171/500000)⟩⟩, ⟨.polynomial 124, [63, 31, 1, 59, 35], ⟨28, true, (1826/15625)⟩⟩, ⟨.polynomial 105, [10, 57, 60, 7, 1], ⟨138, true, (624/3125)⟩⟩, ⟨.polynomial 125, [34, 58, 61, 7, 2], ⟨368, true, (65519/500000)⟩⟩]
def state43 : List Endpoint := [⟨368, true, (65519/500000)⟩, ⟨138, true, (624/3125)⟩, ⟨28, true, (1826/15625)⟩, ⟨234, false, (224171/500000)⟩, ⟨26, true, (6443/40000)⟩, ⟨34, false, (305673/500000)⟩, ⟨24, true, (112281/500000)⟩, ⟨468, true, (331259/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 69, [18, 56, 64, 23, 40], ⟨147, true, (251003/1000000)⟩⟩, ⟨.polynomial 126, [19, 56, 48, 0, 32], ⟨146, true, (251291/1000000)⟩⟩, ⟨.polynomial 127, [6, 10, 19, 37, 39], ⟨36, true, (297111/1000000)⟩⟩, ⟨.polynomial 106, [0, 63, 66, 38, 52], ⟨369, true, (71499/250000)⟩⟩, ⟨.polynomial 128, [8, 2, 21, 65, 17], ⟨246, true, (419793/1000000)⟩⟩, ⟨.polynomial 17, [22, 65, 68, 0, 21], ⟨26, true, (33759/200000)⟩⟩, ⟨.polynomial 17, [55, 22, 23, 66, 69], ⟨246, false, (473677/1000000)⟩⟩, ⟨.polynomial 107, [1, 62, 29, 68, 37], ⟨16, true, (74401/500000)⟩⟩]
def state44 : List Endpoint := [⟨16, true, (74401/500000)⟩, ⟨246, false, (473677/1000000)⟩, ⟨26, true, (33759/200000)⟩, ⟨246, true, (419793/1000000)⟩, ⟨369, true, (71499/250000)⟩, ⟨36, true, (297111/1000000)⟩, ⟨146, true, (251291/1000000)⟩, ⟨147, true, (251003/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨16, true, (74401/500000)⟩, ⟨246, false, (473677/1000000)⟩, ⟨26, true, (33759/200000)⟩, ⟨369, true, (71499/250000)⟩, ⟨368, true, (65519/500000)⟩, ⟨138, true, (624/3125)⟩, ⟨28, true, (1826/15625)⟩, ⟨34, false, (305673/500000)⟩, ⟨468, true, (331259/1000000)⟩, ⟨346, true, (93137/250000)⟩, ⟨129, true, (151043/500000)⟩, ⟨249, true, (335751/500000)⟩, ⟨123, true, (222587/500000)⟩, ⟨16, false, (42497/250000)⟩, ⟨479, false, (16813/50000)⟩, ⟨49, true, (100269/125000)⟩, ⟨469, false, (414253/1000000)⟩, ⟨46, true, (332077/1000000)⟩, ⟨13, true, (520603/1000000)⟩, ⟨79, true, (41007/100000)⟩, ⟨67, true, (146077/1000000)⟩, ⟨679, false, (88047/500000)⟩, ⟨167, false, (24471/250000)⟩, ⟨17, false, (81813/200000)⟩, ⟨146, false, (279793/1000000)⟩, ⟨68, false, (8091/20000)⟩, ⟨489, true, (255327/1000000)⟩, ⟨349, true, (349107/1000000)⟩, ⟨36, false, (377541/1000000)⟩, ⟨26, false, (45223/250000)⟩, ⟨14, false, (189/251)⟩, ⟨29, false, (91723/250000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 4, 8, 9, 10, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 32, 33, 39, 41, 47, 50, 51, 56, 57, 59, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 107, [2, 33, 20, 38, 13], ⟨267, true, (34453/200000)⟩⟩, ⟨.polynomial 18, [1, 38, 41, 39, 30], ⟨169, true, (62157/500000)⟩⟩, ⟨.polynomial 129, [31, 23, 42, 1, 39], ⟨67, false, (42563/250000)⟩⟩, ⟨.polynomial 129, [32, 24, 23, 40, 43], ⟨267, false, (4911/25000)⟩⟩, ⟨.polynomial 130, [21, 39, 4, 13, 28], ⟨36, true, (30851/100000)⟩⟩, ⟨.polynomial 130, [33, 29, 22, 40, 5], ⟨346, false, (502347/1000000)⟩⟩, ⟨.polynomial 131, [1, 14, 23, 10, 0], ⟨68, true, (290061/1000000)⟩⟩, ⟨.polynomial 109, [24, 10, 47, 16, 23], ⟨36, true, (312899/1000000)⟩⟩]
def state45 : List Endpoint := [⟨36, true, (312899/1000000)⟩, ⟨68, true, (290061/1000000)⟩, ⟨346, false, (502347/1000000)⟩, ⟨36, true, (30851/100000)⟩, ⟨267, false, (4911/25000)⟩, ⟨67, false, (42563/250000)⟩, ⟨169, true, (62157/500000)⟩, ⟨267, true, (34453/200000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 132, [36, 30, 28, 43, 8], ⟨367, false, (31411/200000)⟩⟩, ⟨.polynomial 133, [9, 13, 2, 44, 37], ⟨168, true, (123097/1000000)⟩⟩, ⟨.polynomial 134, [2, 42, 30, 14, 35], ⟨367, true, (59623/500000)⟩⟩, ⟨.polynomial 74, [28, 44, 11, 45, 35], ⟨67, true, (79919/500000)⟩⟩, ⟨.polynomial 74, [29, 45, 12, 46, 9], ⟨146, true, (262679/1000000)⟩⟩, ⟨.polynomial 75, [30, 11, 53, 0, 29], ⟨16, true, (1269/8000)⟩⟩, ⟨.polynomial 75, [31, 12, 54, 1, 27], ⟨469, true, (193281/500000)⟩⟩, ⟨.polynomial 110, [1, 47, 3, 5, 37], ⟨68, true, (351719/1000000)⟩⟩]
def state46 : List Endpoint := [⟨68, true, (351719/1000000)⟩, ⟨469, true, (193281/500000)⟩, ⟨16, true, (1269/8000)⟩, ⟨146, true, (262679/1000000)⟩, ⟨67, true, (79919/500000)⟩, ⟨367, true, (59623/500000)⟩, ⟨168, true, (123097/1000000)⟩, ⟨367, false, (31411/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 110, [41, 38, 2, 48, 4], ⟨168, false, (155451/1000000)⟩⟩, ⟨.polynomial 135, [5, 15, 57, 50, 38], ⟨16, true, (161953/1000000)⟩⟩, ⟨.polynomial 135, [6, 16, 58, 51, 31], ⟨679, true, (167771/1000000)⟩⟩, ⟨.polynomial 135, [32, 40, 59, 52, 7], ⟨169, false, (66583/500000)⟩⟩, ⟨.polynomial 136, [4, 18, 60, 10, 33], ⟨689, true, (324561/1000000)⟩⟩, ⟨.polynomial 137, [46, 42, 61, 53, 9], ⟨689, false, (391583/1000000)⟩⟩, ⟨.polynomial 138, [60, 11, 21, 57, 44], ⟨236, true, (55393/200000)⟩⟩, ⟨.polynomial 139, [0, 55, 22, 27, 14], ⟨268, true, (76933/250000)⟩⟩]
def state47 : List Endpoint := [⟨268, true, (76933/250000)⟩, ⟨236, true, (55393/200000)⟩, ⟨689, false, (391583/1000000)⟩, ⟨689, true, (324561/1000000)⟩, ⟨169, false, (66583/500000)⟩, ⟨679, true, (167771/1000000)⟩, ⟨16, true, (161953/1000000)⟩, ⟨168, false, (155451/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 140, [62, 9, 61, 11, 4], ⟨246, true, (226707/500000)⟩⟩, ⟨.polynomial 140, [63, 10, 62, 12, 26], ⟨169, true, (127469/1000000)⟩⟩, ⟨.polynomial 141, [1, 58, 2, 60, 22], ⟨468, true, (360347/1000000)⟩⟩, ⟨.polynomial 142, [28, 5, 64, 0, 12], ⟨268, false, (393137/1000000)⟩⟩, ⟨.polynomial 143, [66, 7, 65, 18, 8], ⟨268, true, (312633/1000000)⟩⟩, ⟨.polynomial 144, [64, 2, 33, 16, 12], ⟨346, true, (437007/1000000)⟩⟩, ⟨.polynomial 145, [0, 4, 65, 15, 54], ⟨369, true, (327581/1000000)⟩⟩, ⟨.polynomial 146, [25, 52, 0, 65, 16], ⟨367, false, (150029/1000000)⟩⟩]
def state48 : List Endpoint := [⟨367, false, (150029/1000000)⟩, ⟨369, true, (327581/1000000)⟩, ⟨346, true, (437007/1000000)⟩, ⟨268, true, (312633/1000000)⟩, ⟨268, false, (393137/1000000)⟩, ⟨468, true, (360347/1000000)⟩, ⟨169, true, (127469/1000000)⟩, ⟨246, true, (226707/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 147, [67, 64, 36, 65, 15], ⟨367, true, (8377/62500)⟩⟩, ⟨.polynomial 147, [68, 65, 37, 66, 1], ⟨168, true, (34719/250000)⟩⟩, ⟨.polynomial 147, [2, 17, 69, 66, 67], ⟨368, false, (9861/62500)⟩⟩, ⟨.polynomial 148, [70, 16, 2, 9, 57], ⟨369, true, (166971/500000)⟩⟩, ⟨.polynomial 149, [23, 68, 70, 2, 58], ⟨468, true, (381519/1000000)⟩⟩, ⟨.polynomial 150, [71, 11, 22, 70, 58], ⟨146, true, (271473/1000000)⟩⟩, ⟨.polynomial 150, [72, 12, 23, 71, 62], ⟨679, true, (85429/500000)⟩⟩, ⟨.polynomial 150, [63, 60, 73, 13, 72], ⟨469, false, (80463/200000)⟩⟩]
def state49 : List Endpoint := [⟨469, false, (80463/200000)⟩, ⟨679, true, (85429/500000)⟩, ⟨146, true, (271473/1000000)⟩, ⟨468, true, (381519/1000000)⟩, ⟨369, true, (166971/500000)⟩, ⟨368, false, (9861/62500)⟩, ⟨168, true, (34719/250000)⟩, ⟨367, true, (8377/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨469, false, (80463/200000)⟩, ⟨679, true, (85429/500000)⟩, ⟨146, true, (271473/1000000)⟩, ⟨468, true, (381519/1000000)⟩, ⟨369, true, (166971/500000)⟩, ⟨368, false, (9861/62500)⟩, ⟨168, true, (34719/250000)⟩, ⟨268, true, (312633/1000000)⟩, ⟨268, false, (393137/1000000)⟩, ⟨169, true, (127469/1000000)⟩, ⟨246, true, (226707/500000)⟩, ⟨689, false, (391583/1000000)⟩, ⟨16, true, (161953/1000000)⟩, ⟨68, true, (351719/1000000)⟩, ⟨469, true, (193281/500000)⟩, ⟨67, false, (42563/250000)⟩, ⟨246, false, (473677/1000000)⟩, ⟨26, true, (33759/200000)⟩, ⟨368, true, (65519/500000)⟩, ⟨138, true, (624/3125)⟩, ⟨28, true, (1826/15625)⟩, ⟨34, false, (305673/500000)⟩, ⟨129, true, (151043/500000)⟩, ⟨249, true, (335751/500000)⟩, ⟨123, true, (222587/500000)⟩, ⟨16, false, (42497/250000)⟩, ⟨479, false, (16813/50000)⟩, ⟨49, true, (100269/125000)⟩, ⟨46, true, (332077/1000000)⟩, ⟨13, true, (520603/1000000)⟩, ⟨79, true, (41007/100000)⟩, ⟨679, false, (88047/500000)⟩, ⟨17, false, (81813/200000)⟩, ⟨146, false, (279793/1000000)⟩, ⟨68, false, (8091/20000)⟩, ⟨489, true, (255327/1000000)⟩, ⟨349, true, (349107/1000000)⟩, ⟨14, false, (189/251)⟩, ⟨29, false, (91723/250000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 11, 12, 14, 15, 18, 22, 24, 25, 37, 41, 42, 44, 45, 46, 47, 50, 51, 52, 53, 54, 55, 57, 58, 59, 61, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 150, [33, 31, 41, 9, 14], ⟨167, false, (9679/100000)⟩⟩, ⟨.polynomial 151, [4, 10, 15, 7, 34], ⟨689, true, (91421/250000)⟩⟩, ⟨.polynomial 152, [43, 0, 16, 41, 33], ⟨468, true, (397281/1000000)⟩⟩, ⟨.polynomial 153, [9, 4, 12, 42, 2], ⟨689, true, (367627/1000000)⟩⟩, ⟨.polynomial 153, [3, 15, 13, 43, 5], ⟨168, false, (152447/1000000)⟩⟩, ⟨.polynomial 78, [52, 6, 35, 46, 31], ⟨67, true, (40167/250000)⟩⟩, ⟨.polynomial 78, [53, 7, 36, 47, 21], ⟨479, true, (317331/1000000)⟩⟩, ⟨.polynomial 154, [39, 38, 37, 47, 1], ⟨179, false, (105489/500000)⟩⟩]
def state50 : List Endpoint := [⟨179, false, (105489/500000)⟩, ⟨479, true, (317331/1000000)⟩, ⟨67, true, (40167/250000)⟩, ⟨168, false, (152447/1000000)⟩, ⟨689, true, (367627/1000000)⟩, ⟨468, true, (397281/1000000)⟩, ⟨689, true, (91421/250000)⟩, ⟨167, false, (9679/100000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 155, [28, 26, 21, 53, 16], ⟨38, true, (61077/500000)⟩⟩, ⟨.polynomial 156, [0, 6, 22, 51, 14], ⟨48, true, (257451/500000)⟩⟩, ⟨.polynomial 157, [55, 7, 17, 52, 15], ⟨248, true, (209227/500000)⟩⟩, ⟨.polynomial 20, [49, 11, 38, 54, 57], ⟨249, false, (785011/1000000)⟩⟩, ⟨.polynomial 158, [39, 16, 58, 48, 12], ⟨39, true, (746527/1000000)⟩⟩, ⟨.polynomial 159, [40, 14, 59, 6, 13], ⟨79, true, (207009/500000)⟩⟩, ⟨.polynomial 160, [14, 6, 7, 23, 15], ⟨149, false, (6501/25000)⟩⟩, ⟨.polynomial 161, [23, 36, 25, 6, 12, 63, 4], ⟨36, false, (70741/200000)⟩⟩]
def state51 : List Endpoint := [⟨36, false, (70741/200000)⟩, ⟨149, false, (6501/25000)⟩, ⟨79, true, (207009/500000)⟩, ⟨39, true, (746527/1000000)⟩, ⟨249, false, (785011/1000000)⟩, ⟨248, true, (209227/500000)⟩, ⟨48, true, (257451/500000)⟩, ⟨38, true, (61077/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 162, [5, 3, 51, 64, 39, 7, 37], ⟨289, true, (683997/1000000)⟩⟩, ⟨.polynomial 163, [19, 8, 14, 46, 12, 38, 1], ⟨148, true, (103751/250000)⟩⟩, ⟨.polynomial 164, [15, 5, 32, 9, 29, 39, 2], ⟨489, true, (18449/62500)⟩⟩, ⟨.polynomial 165, [30, 56, 25, 46, 28, 9, 47], ⟨189, false, (354809/1000000)⟩⟩, ⟨.polynomial 166, [44, 33, 39, 37, 65, 32, 4], ⟨128, true, (145137/250000)⟩⟩, ⟨.polynomial 167, [3, 38, 0, 49, 10, 33, 55], ⟨124, true, (817221/1000000)⟩⟩, ⟨.polynomial 168, [10, 56, 11, 68, 5, 50, 39], ⟨489, false, (12209/40000)⟩⟩, ⟨.polynomial 168, [11, 57, 12, 69, 6, 51, 4], ⟨26, false, (174537/1000000)⟩⟩]
def state52 : List Endpoint := [⟨26, false, (174537/1000000)⟩, ⟨489, false, (12209/40000)⟩, ⟨124, true, (817221/1000000)⟩, ⟨128, true, (145137/250000)⟩, ⟨189, false, (354809/1000000)⟩, ⟨489, true, (18449/62500)⟩, ⟨148, true, (103751/250000)⟩, ⟨289, true, (683997/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨26, false, (174537/1000000)⟩, ⟨489, false, (12209/40000)⟩, ⟨124, true, (817221/1000000)⟩, ⟨128, true, (145137/250000)⟩, ⟨189, false, (354809/1000000)⟩, ⟨489, true, (18449/62500)⟩, ⟨148, true, (103751/250000)⟩, ⟨289, true, (683997/1000000)⟩, ⟨149, false, (6501/25000)⟩, ⟨79, true, (207009/500000)⟩, ⟨249, false, (785011/1000000)⟩, ⟨248, true, (209227/500000)⟩, ⟨67, true, (40167/250000)⟩, ⟨689, true, (367627/1000000)⟩, ⟨468, true, (397281/1000000)⟩, ⟨469, false, (80463/200000)⟩, ⟨146, true, (271473/1000000)⟩, ⟨168, true, (34719/250000)⟩, ⟨169, true, (127469/1000000)⟩, ⟨246, false, (473677/1000000)⟩, ⟨26, true, (33759/200000)⟩, ⟨129, true, (151043/500000)⟩, ⟨16, false, (42497/250000)⟩, ⟨46, true, (332077/1000000)⟩, ⟨17, false, (81813/200000)⟩, ⟨68, false, (8091/20000)⟩, ⟨126, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 18, 20, 21, 24, 26, 30, 33, 40, 41, 46, 49, 52, 56, 58, 68, 70, 71] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 168, [10, 25, 11, 27, 5, 20, 23], ⟨289, false, (689101/1000000)⟩⟩, ⟨.polynomial 168, [12, 28, 6, 21, 8, 24, 11], ⟨68, true, (402391/1000000)⟩⟩, ⟨.polynomial 169, [5, 29, 23, 0, 1, 24, 2], ⟨189, true, (334649/1000000)⟩⟩, ⟨.polynomial 170, [9, 30, 0, 26, 4, 25, 28], ⟨149, true, (241849/1000000)⟩⟩, ⟨.polynomial 171, [23, 28, 6, 16, 30, 32, 20], ⟨27, false, (24779/125000)⟩⟩, ⟨.polynomial 172, [7, 14, 26, 33, 15, 29, 13], ⟨27, true, (174271/1000000)⟩⟩, ⟨.polynomial 173, [17, 15, 11, 0, 13, 34, 16], ⟨78, true, (367257/1000000)⟩⟩, ⟨.polynomial 174, [10, 16, 28, 0, 6, 31, 2], ⟨189, true, (175081/500000)⟩⟩]
def state53 : List Endpoint := [⟨189, true, (175081/500000)⟩, ⟨78, true, (367257/1000000)⟩, ⟨27, true, (174271/1000000)⟩, ⟨27, false, (24779/125000)⟩, ⟨149, true, (241849/1000000)⟩, ⟨189, true, (334649/1000000)⟩, ⟨68, true, (402391/1000000)⟩, ⟨289, false, (689101/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 174, [12, 3, 7, 32, 11, 17, 29], ⟨78, false, (370307/1000000)⟩⟩, ⟨.polynomial 175, [24, 33, 25, 18, 27, 37, 5], ⟨67, false, (166731/1000000)⟩⟩, ⟨.polynomial 176, [11, 0, 25, 1, 24, 19, 38], ⟨689, false, (23783/62500)⟩⟩, ⟨.polynomial 176, [25, 20, 24, 39, 26, 2, 12], ⟨67, true, (407/2500)⟩⟩, ⟨.polynomial 176, [26, 21, 25, 40, 13, 2, 27], ⟨78, true, (91831/250000)⟩⟩, ⟨.polynomial 177, [2, 37, 5, 1, 31, 0, 22], ⟨168, false, (125193/1000000)⟩⟩]
def state54 : List Endpoint := [⟨168, false, (125193/1000000)⟩, ⟨78, true, (91831/250000)⟩, ⟨67, true, (407/2500)⟩, ⟨689, false, (23783/62500)⟩, ⟨67, false, (166731/1000000)⟩, ⟨78, false, (370307/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBFQ hBHP hBPS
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
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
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
  exact false_of_endpoints (index := areaIndex (1,6,8))
    (l := 31) (u := 0) (low := (34719/250000)) (high := (125193/1000000))
    hstate54 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsRpppmm.bounds_hold p hc  hAFP hAEQ hAPS hBFQ hBHP
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBFQ hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpppmmm
