module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESHBoundsRmmpppmpp

/-! The scalar contradiction of the RE/SH route Rmmpppmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpppmppm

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

open UpperSigns.RE_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (7,8,9) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmpppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-46880168857/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-28877639213/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-14794982353/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-78584942177/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1079769993/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-115988659353/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-108885235237/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-86367077973/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3076335743/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-35185735747/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-17165224061/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-19411196181/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-26907/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((85429414229/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-17972695463/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht15 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb19 := (Bracket.fact (8,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 4) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,9,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (4,1,6) true
    change 0 < sarea (W 4) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (4,1,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,6) false) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,6) false hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((38152803713/62500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (9,3,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨169, false, (414266217519/1000000000000)⟩, ⟨168, false, (398059065333/1000000000000)⟩, ⟨589, false, (325006999137/500000000000)⟩, ⟨158, false, (808315041753/1000000000000)⟩, ⟨489, false, (118791319887/200000000000)⟩, ⟨149, false, (500197939511/1000000000000)⟩, ⟨148, false, (6404660957/10000000000)⟩, ⟨458, false, (642326469/2000000000)⟩, ⟨145, false, (546203638847/1000000000000)⟩, ⟨139, false, (38152803713/62500000000)⟩, ⟨359, false, (36091/50000)⟩, ⟨135, false, (847999/1000000)⟩, ⟨134, false, (9926778691/12500000000)⟩, ⟨249, false, (873821/1000000)⟩, ⟨245, false, (678617258007/1000000000000)⟩, ⟨239, false, (36091/50000)⟩, ⟨235, false, (36091/50000)⟩, ⟨234, false, (13363667207/25000000000)⟩, ⟨19, false, (60509478183/200000000000)⟩, ⟨58, false, (108909972999/125000000000)⟩, ⟨49, false, (416136418803/500000000000)⟩, ⟨48, false, (122367/200000)⟩, ⟨14, false, (147409/200000)⟩, ⟨39, false, (98959924097/125000000000)⟩, ⟨35, false, (847999/1000000)⟩, ⟨34, false, (335845885481/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (161221747201/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (453796361153/1000000000000)⟩, ⟨345, true, (152001/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (49115396231/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (445490099581/1000000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (2447686137/20000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (28877639213/125000000000)⟩, ⟨13, true, (73063809/500000000)⟩, ⟨35, true, (14301/25000)⟩, ⟨34, true, (3819206943/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (183573348947/1000000000000)⟩, ⟨24, true, (83863581197/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmpppmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (414266217519/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((414266217519/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,8) false (398059065333/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 1 6 8 false
              [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((398059065333/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (325006999137/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((325006999137/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (808315041753/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((808315041753/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (118791319887/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((118791319887/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (500197939511/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((500197939511/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (6404660957/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((6404660957/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (642326469/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((642326469/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (546203638847/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((546203638847/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (38152803713/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((38152803713/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (36091/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((36091/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (847999/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((847999/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (9926778691/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((9926778691/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (873821/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((873821/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (678617258007/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((678617258007/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (36091/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((36091/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (36091/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((36091/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (13363667207/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((13363667207/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (60509478183/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((60509478183/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (108909972999/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((108909972999/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (416136418803/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((416136418803/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (122367/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((122367/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (147409/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((147409/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (98959924097/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((98959924097/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (847999/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((847999/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (335845885481/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((335845885481/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (161221747201/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-161221747201/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (453796361153/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-453796361153/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (152001/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-152001/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (49115396231/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-49115396231/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (445490099581/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-445490099581/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (2447686137/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-2447686137/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (28877639213/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-28877639213/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (73063809/500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-73063809/500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (14301/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-14301/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3819206943/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3819206943/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (183573348947/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-183573348947/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (83863581197/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpppmpp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-83863581197/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(-1,[24, 469]), (-1,[46, 249]), (1,[49, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,1,6⟩
def clause : Clause := [[(-1,[34, 146]), (1,[14, 346]), (-1,[46, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(1,[14, 469]), (-1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(1,[135, 568]), (-1,[356, 158]), (-1,[358, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (-1,[568, 169]), (1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (-1,[689, 35]), (-1,[389, 56]), (1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 3 5 6 8 9
def clause : Clause := [[(-1,[568, 239]), (-1,[689, 235]), (1,[589, 236]), (-1,[569, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 1 6 8 9
def clause : Clause := [[(1,[168, 359]), (-1,[689, 135]), (-1,[189, 356]), (-1,[169, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 5 1 6 7
def clause : Clause := [[(-1,[156, 379]), (-1,[167, 359]), (1,[567, 139]), (-1,[157, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (1,[158, 367]), (-1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(-1,[135, 689]), (1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(1,[135, 789]), (-1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 8 9 0 4 1 6
def clause : Clause := [[(-1,[14, 689]), (-1,[146, 89]), (1,[16, 489]), (-1,[46, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 8 9 0 4 6 7
def clause : Clause := [[(-1,[46, 789]), (-1,[467, 89]), (1,[67, 489]), (-1,[47, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (1,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,0,6,7,9⟩
def clause : Clause := [[(-1,[46, 479]), (1,[47, 469]), (-1,[49, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 5 1 6 7 8
def clause : Clause := [[(-1,[167, 358]), (-1,[678, 135]), (-1,[178, 356]), (1,[168, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 6 4 5 1 8
def clause : Clause := [[(-1,[145, 368]), (1,[158, 346]), (-1,[148, 356]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 7 0 4 1 6
def clause : Clause := [[(-1,[14, 367]), (-1,[146, 37]), (1,[16, 347]), (-1,[46, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 1 3 5 6 9
def clause : Clause := [[(-1,[356, 149]), (1,[569, 134]), (-1,[369, 145]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,0,2,1,9⟩
def clause : Clause := [[(-1,[23, 139]), (-1,[13, 239]), (1,[39, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (1,[257, 39]), (-1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (1,[567, 134]), (-1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(-1,[356, 148]), (1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨9,2,3,5,7⟩
def clause : Clause := [[(1,[239, 579]), (-1,[259, 379]), (-1,[279, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 6 4 5 7 8
def clause : Clause := [[(-1,[457, 368]), (1,[578, 346]), (-1,[478, 356]), (-1,[458, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 4 1 0 3 6 7
def clause : Clause := [[(-1,[36, 147]), (-1,[367, 14]), (1,[67, 134]), (-1,[37, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,3,4,6⟩
def clause : Clause := [[(-1,[37, 467]), (-1,[47, 367]), (1,[67, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨8,3,1,6,9⟩
def clause : Clause := [[(-1,[138, 689]), (-1,[368, 189]), (1,[389, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 6 3 4 7 8
def clause : Clause := [[(1,[347, 68]), (-1,[478, 36]), (-1,[378, 46]), (-1,[348, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 5 8 4 1 6 9
def clause : Clause := [[(-1,[146, 589]), (-1,[169, 458]), (1,[469, 158]), (-1,[149, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨8,3,1,6,7⟩
def clause : Clause := [[(-1,[138, 678]), (-1,[368, 178]), (1,[378, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 7 8 3 5 1 6
def clause : Clause := [[(-1,[135, 678]), (-1,[156, 378]), (1,[136, 578]), (-1,[356, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.1
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.2
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 67, 44], ⟨14, true, (9637/31250)⟩⟩, ⟨.polynomial 1, [6, 44, 31], ⟨479, false, (157099/500000)⟩⟩, ⟨.polynomial 2, [84, 54, 78, 65, 26], ⟨123, true, (31047/250000)⟩⟩, ⟨.polynomial 3, [80, 57, 77, 59, 28], ⟨358, true, (12531/125000)⟩⟩, ⟨.polynomial 4, [1, 0, 66, 56, 20], ⟨138, true, (106663/1000000)⟩⟩, ⟨.polynomial 5, [61, 0, 59, 57, 17], ⟨358, true, (12711/125000)⟩⟩, ⟨.polynomial 6, [87, 45, 79, 66, 26], ⟨246, true, (96291/1000000)⟩⟩, ⟨.polynomial 7, [85, 51, 80, 62, 29], ⟨346, true, (23953/250000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (23953/250000)⟩, ⟨246, true, (96291/1000000)⟩, ⟨358, true, (12711/125000)⟩, ⟨138, true, (106663/1000000)⟩, ⟨358, true, (12531/125000)⟩, ⟨123, true, (31047/250000)⟩, ⟨479, false, (157099/500000)⟩, ⟨14, true, (9637/31250)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 50, 79, 52, 30], ⟨469, true, (30693/250000)⟩⟩, ⟨.polynomial 9, [89, 60, 86, 68, 25], ⟨56, true, (97353/1000000)⟩⟩, ⟨.polynomial 10, [61, 44, 4, 46, 21], ⟨568, true, (109567/1000000)⟩⟩, ⟨.polynomial 11, [10, 46, 81, 54, 19], ⟨17, true, (100011/1000000)⟩⟩, ⟨.polynomial 12, [67, 47, 64, 55, 20], ⟨137, true, (19543/100000)⟩⟩, ⟨.polynomial 13, [49, 39, 2, 44, 14], ⟨569, true, (141979/1000000)⟩⟩, ⟨.polynomial 14, [88, 51, 78, 68, 35], ⟨389, true, (110123/1000000)⟩⟩, ⟨.polynomial 15, [69, 49, 10, 61, 21], ⟨358, true, (116261/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (116261/1000000)⟩, ⟨389, true, (110123/1000000)⟩, ⟨569, true, (141979/1000000)⟩, ⟨137, true, (19543/100000)⟩, ⟨17, true, (100011/1000000)⟩, ⟨568, true, (109567/1000000)⟩, ⟨56, true, (97353/1000000)⟩, ⟨469, true, (30693/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [76, 65, 73, 69, 14], ⟨239, true, (150429/500000)⟩⟩, ⟨.polynomial 16, [77, 66, 74, 70, 32], ⟨479, true, (130959/1000000)⟩⟩, ⟨.polynomial 17, [68, 86, 44, 95, 3, 8, 37], ⟨369, true, (12893/125000)⟩⟩, ⟨.polynomial 18, [8, 2, 45, 82, 5, 81, 21], ⟨236, true, (3467/31250)⟩⟩, ⟨.polynomial 19, [46, 72, 49, 71, 51, 4, 30], ⟨168, true, (170299/1000000)⟩⟩, ⟨.polynomial 19, [47, 73, 50, 72, 52, 5, 22], ⟨359, true, (308813/1000000)⟩⟩, ⟨.polynomial 20, [70, 71, 57, 75, 65, 0, 31], ⟨457, true, (5547/40000)⟩⟩, ⟨.polynomial 21, [59, 72, 55, 1, 58, 4, 32], ⟨567, true, (21053/200000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (21053/200000)⟩, ⟨457, true, (5547/40000)⟩, ⟨359, true, (308813/1000000)⟩, ⟨168, true, (170299/1000000)⟩, ⟨236, true, (3467/31250)⟩, ⟨369, true, (12893/125000)⟩, ⟨479, true, (130959/1000000)⟩, ⟨239, true, (150429/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [73, 85, 81, 79, 7, 67, 29], ⟨237, true, (57907/250000)⟩⟩, ⟨.polynomial 23, [52, 86, 82, 69, 83, 68, 30], ⟨267, true, (160483/1000000)⟩⟩, ⟨.polynomial 24, [78, 54, 21, 2, 10, 58, 29], ⟨367, true, (53557/500000)⟩⟩, ⟨.polynomial 25, [79, 53, 22, 13, 11, 58, 30], ⟨369, true, (138711/1000000)⟩⟩, ⟨.polynomial 26, [62, 77, 23, 61, 12, 58, 39], ⟨789, true, (100559/1000000)⟩⟩, ⟨.polynomial 27, [28, 55, 73, 93, 102, 58, 33], ⟨16, true, (40431/250000)⟩⟩, ⟨.polynomial 28, [103, 1, 71, 94, 102, 56, 34], ⟨67, true, (129183/1000000)⟩⟩, ⟨.polynomial 29, [104, 1, 75], ⟨14, true, (86931/250000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (86931/250000)⟩, ⟨67, true, (129183/1000000)⟩, ⟨16, true, (40431/250000)⟩, ⟨789, true, (100559/1000000)⟩, ⟨369, true, (138711/1000000)⟩, ⟨367, true, (53557/500000)⟩, ⟨267, true, (160483/1000000)⟩, ⟨237, true, (57907/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨14, true, (86931/250000)⟩, ⟨67, true, (129183/1000000)⟩, ⟨16, true, (40431/250000)⟩, ⟨369, true, (138711/1000000)⟩, ⟨367, true, (53557/500000)⟩, ⟨267, true, (160483/1000000)⟩, ⟨237, true, (57907/250000)⟩, ⟨567, true, (21053/200000)⟩, ⟨457, true, (5547/40000)⟩, ⟨168, true, (170299/1000000)⟩, ⟨236, true, (3467/31250)⟩, ⟨479, true, (130959/1000000)⟩, ⟨358, true, (116261/1000000)⟩, ⟨569, true, (141979/1000000)⟩, ⟨137, true, (19543/100000)⟩, ⟨17, true, (100011/1000000)⟩, ⟨568, true, (109567/1000000)⟩, ⟨469, true, (30693/250000)⟩, ⟨346, true, (23953/250000)⟩, ⟨246, true, (96291/1000000)⟩, ⟨138, true, (106663/1000000)⟩, ⟨169, false, (414266217519/1000000000000)⟩, ⟨589, false, (325006999137/500000000000)⟩, ⟨158, false, (808315041753/1000000000000)⟩, ⟨489, false, (118791319887/200000000000)⟩, ⟨149, false, (500197939511/1000000000000)⟩, ⟨148, false, (6404660957/10000000000)⟩, ⟨458, false, (642326469/2000000000)⟩, ⟨145, false, (546203638847/1000000000000)⟩, ⟨139, false, (38152803713/62500000000)⟩, ⟨135, false, (847999/1000000)⟩, ⟨249, false, (873821/1000000)⟩, ⟨245, false, (678617258007/1000000000000)⟩, ⟨239, false, (36091/50000)⟩, ⟨235, false, (36091/50000)⟩, ⟨234, false, (13363667207/25000000000)⟩, ⟨19, false, (60509478183/200000000000)⟩, ⟨49, false, (416136418803/500000000000)⟩, ⟨14, false, (147409/200000)⟩, ⟨39, false, (98959924097/125000000000)⟩, ⟨35, false, (847999/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (453796361153/1000000000000)⟩, ⟨345, true, (152001/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (49115396231/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (28877639213/125000000000)⟩, ⟨35, true, (14301/25000)⟩, ⟨34, true, (3819206943/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (183573348947/1000000000000)⟩, ⟨24, true, (83863581197/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 18, 19, 20, 21, 23, 24, 25, 27, 32, 34, 35, 36, 37, 38, 39, 40, 41, 43, 45, 46, 47, 48, 49, 50, 52, 54, 55, 56, 58, 59, 62, 63, 64, 65, 66, 67, 70, 72, 73, 75, 76, 77, 78, 79, 81, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 97, 98, 101, 103, 105, 106, 107, 109, 110, 111, 112, 113, 114] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [70, 15, 48], ⟨15, true, (286011/1000000)⟩⟩, ⟨.polynomial 31, [2, 69, 43], ⟨69, true, (315183/1000000)⟩⟩, ⟨.polynomial 32, [12, 66, 60], ⟨235, true, (18559/62500)⟩⟩, ⟨.polynomial 33, [9, 66, 60], ⟨239, true, (104407/250000)⟩⟩, ⟨.polynomial 34, [23, 9, 55], ⟨247, true, (174887/500000)⟩⟩, ⟨.polynomial 35, [10, 68, 47], ⟨269, true, (346483/1000000)⟩⟩, ⟨.polynomial 36, [24, 10, 57], ⟨347, true, (147963/500000)⟩⟩, ⟨.polynomial 37, [25, 10, 24], ⟨349, true, (71459/200000)⟩⟩]
def state4 : List Endpoint := [⟨349, true, (71459/200000)⟩, ⟨347, true, (147963/500000)⟩, ⟨269, true, (346483/1000000)⟩, ⟨247, true, (174887/500000)⟩, ⟨239, true, (104407/250000)⟩, ⟨235, true, (18559/62500)⟩, ⟨69, true, (315183/1000000)⟩, ⟨15, true, (286011/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [38, 22, 56], ⟨357, false, (559569/1000000)⟩⟩, ⟨.polynomial 39, [23, 66, 52], ⟨139, true, (38143/100000)⟩⟩, ⟨.polynomial 40, [18, 62, 58], ⟨145, true, (12987/40000)⟩⟩, ⟨.polynomial 41, [64, 61, 20], ⟨148, true, (356299/1000000)⟩⟩, ⟨.polynomial 42, [60, 19, 57], ⟨156, true, (58253/200000)⟩⟩, ⟨.polynomial 43, [29, 26, 54], ⟨589, true, (172273/500000)⟩⟩, ⟨.polynomial 44, [4, 35], ⟨136, true, (226969/1000000)⟩⟩, ⟨.polynomial 45, [14], ⟨13, true, (286011/1000000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (286011/1000000)⟩, ⟨136, true, (226969/1000000)⟩, ⟨589, true, (172273/500000)⟩, ⟨156, true, (58253/200000)⟩, ⟨148, true, (356299/1000000)⟩, ⟨145, true, (12987/40000)⟩, ⟨139, true, (38143/100000)⟩, ⟨357, false, (559569/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [5], ⟨134, false, (27013/40000)⟩⟩, ⟨.polynomial 47, [76], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,4, true⟩, [57, 75, 86, 92, 94, 55], ⟨47, false, (150211/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [57, 72, 21, 91, 55, 44], ⟨169, false, (25759/62500)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [1, 71, 21, 92, 91, 31], ⟨469, true, (127689/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [58, 0, 19, 93, 100, 86], ⟨246, true, (51641/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,4, true⟩, [55, 79, 85, 28, 101, 98, 59], ⟨47, false, (139209/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [56, 80, 86, 29, 88, 15], ⟨479, true, (135449/1000000)⟩⟩]
def state6 : List Endpoint := [⟨479, true, (135449/1000000)⟩, ⟨47, false, (139209/250000)⟩, ⟨246, true, (51641/500000)⟩, ⟨469, true, (127689/1000000)⟩, ⟨169, false, (25759/62500)⟩, ⟨47, false, (150211/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (27013/40000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [56, 80, 88, 2, 91, 84, 36], ⟨368, true, (4827/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [56, 4, 19, 3, 102, 25, 94], ⟨16, true, (194001/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [57, 2, 89, 21, 103, 26, 95], ⟨17, true, (12011/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,8, true⟩, [57, 14, 12, 85, 39, 74], ⟨568, true, (116043/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [19, 35, 32, 86, 88, 83, 77], ⟨468, true, (123913/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [58, 72, 86, 43, 4, 38, 70], ⟨678, true, (21063/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [58, 78, 82, 38, 109, 108, 107], ⟨27, true, (24229/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 79, 83, 39, 107, 106, 15], ⟨37, true, (84509/250000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (84509/250000)⟩, ⟨27, true, (24229/200000)⟩, ⟨678, true, (21063/200000)⟩, ⟨468, true, (123913/1000000)⟩, ⟨568, true, (116043/1000000)⟩, ⟨17, true, (12011/100000)⟩, ⟨16, true, (194001/1000000)⟩, ⟨368, true, (4827/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [60, 80, 84, 40, 14, 15], ⟨347, false, (497457/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [61, 81, 85, 41, 95, 63], ⟨357, false, (133337/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [62, 82, 86, 42, 94, 46, 54], ⟨378, true, (100429/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [63, 83, 87, 43, 62, 61], ⟨478, false, (9541/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [64, 84, 88, 44, 91, 59], ⟨578, false, (517223/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [65, 85, 89, 45, 25, 84], ⟨178, true, (17883/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 5,9, false⟩, [2, 8, 9, 89, 92, 84, 24], ⟨569, true, (71019/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [63, 80, 18, 10, 32, 4, 96], ⟨367, true, (12637/100000)⟩⟩]
def state8 : List Endpoint := [⟨367, true, (12637/100000)⟩, ⟨569, true, (71019/500000)⟩, ⟨178, true, (17883/100000)⟩, ⟨578, false, (517223/1000000)⟩, ⟨478, false, (9541/20000)⟩, ⟨378, true, (100429/1000000)⟩, ⟨357, false, (133337/250000)⟩, ⟨347, false, (497457/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨367, true, (12637/100000)⟩, ⟨569, true, (71019/500000)⟩, ⟨178, true, (17883/100000)⟩, ⟨578, false, (517223/1000000)⟩, ⟨357, false, (133337/250000)⟩, ⟨347, false, (497457/1000000)⟩, ⟨37, true, (84509/250000)⟩, ⟨27, true, (24229/200000)⟩, ⟨678, true, (21063/200000)⟩, ⟨468, true, (123913/1000000)⟩, ⟨568, true, (116043/1000000)⟩, ⟨17, true, (12011/100000)⟩, ⟨16, true, (194001/1000000)⟩, ⟨368, true, (4827/50000)⟩, ⟨479, true, (135449/1000000)⟩, ⟨47, false, (139209/250000)⟩, ⟨246, true, (51641/500000)⟩, ⟨469, true, (127689/1000000)⟩, ⟨169, false, (25759/62500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (27013/40000)⟩, ⟨13, true, (286011/1000000)⟩, ⟨156, true, (58253/200000)⟩, ⟨145, true, (12987/40000)⟩, ⟨139, true, (38143/100000)⟩, ⟨269, true, (346483/1000000)⟩, ⟨239, true, (104407/250000)⟩, ⟨235, true, (18559/62500)⟩, ⟨369, true, (138711/1000000)⟩, ⟨567, true, (21053/200000)⟩, ⟨358, true, (116261/1000000)⟩, ⟨137, true, (19543/100000)⟩, ⟨346, true, (23953/250000)⟩, ⟨138, true, (106663/1000000)⟩, ⟨589, false, (325006999137/500000000000)⟩, ⟨158, false, (808315041753/1000000000000)⟩, ⟨489, false, (118791319887/200000000000)⟩, ⟨149, false, (500197939511/1000000000000)⟩, ⟨145, false, (546203638847/1000000000000)⟩, ⟨139, false, (38152803713/62500000000)⟩, ⟨135, false, (847999/1000000)⟩, ⟨249, false, (873821/1000000)⟩, ⟨239, false, (36091/50000)⟩, ⟨235, false, (36091/50000)⟩, ⟨234, false, (13363667207/25000000000)⟩, ⟨19, false, (60509478183/200000000000)⟩, ⟨49, false, (416136418803/500000000000)⟩, ⟨39, false, (98959924097/125000000000)⟩, ⟨35, false, (847999/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (453796361153/1000000000000)⟩, ⟨345, true, (152001/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (49115396231/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (14301/25000)⟩, ⟨34, true, (3819206943/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (183573348947/1000000000000)⟩, ⟨24, true, (83863581197/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 27, 29, 30, 34, 36, 37, 43, 47, 52, 54, 58, 60, 62, 63, 64, 65, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [3, 8, 10, 29, 65, 31, 33], ⟨136, true, (246169/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [4, 9, 11, 30, 56, 3], ⟨168, true, (181431/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 2,3, false⟩, [36, 51, 3, 12, 29, 75, 28], ⟨236, true, (45033/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [21, 53, 54, 56, 26, 65, 63], ⟨457, true, (145277/1000000)⟩⟩, ⟨.polynomial 0, [82, 16, 63], ⟨14, true, (380001/1000000)⟩⟩, ⟨.polynomial 48, [81, 16, 61], ⟨15, true, (30611/100000)⟩⟩, ⟨.polynomial 49, [3, 76, 70], ⟨235, true, (91533/250000)⟩⟩, ⟨.polynomial 50, [39, 35, 24], ⟨349, true, (90553/250000)⟩⟩]
def state9 : List Endpoint := [⟨349, true, (90553/250000)⟩, ⟨235, true, (91533/250000)⟩, ⟨15, true, (30611/100000)⟩, ⟨14, true, (380001/1000000)⟩, ⟨457, true, (145277/1000000)⟩, ⟨236, true, (45033/250000)⟩, ⟨168, true, (181431/1000000)⟩, ⟨136, true, (246169/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [72, 36, 9], ⟨359, true, (373749/1000000)⟩⟩, ⟨.polynomial 52, [5, 67, 65], ⟨145, true, (331277/1000000)⟩⟩, ⟨.polynomial 53, [69, 19, 8], ⟨148, true, (49793/125000)⟩⟩, ⟨.polynomial 1, [69, 25, 62], ⟨149, true, (321449/1000000)⟩⟩, ⟨.polynomial 54, [69, 21, 20], ⟨478, true, (80557/250000)⟩⟩, ⟨.polynomial 2, [98, 78, 34, 6, 61], ⟨123, true, (199599/1000000)⟩⟩, ⟨.polynomial 55, [87, 6, 40, 80, 58], ⟨389, true, (5427/40000)⟩⟩, ⟨.polynomial 4, [1, 45, 88, 80, 58], ⟨138, true, (30391/250000)⟩⟩]
def state10 : List Endpoint := [⟨138, true, (30391/250000)⟩, ⟨389, true, (5427/40000)⟩, ⟨123, true, (199599/1000000)⟩, ⟨478, true, (80557/250000)⟩, ⟨149, true, (321449/1000000)⟩, ⟨148, true, (49793/125000)⟩, ⟨145, true, (331277/1000000)⟩, ⟨359, true, (373749/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [84, 0, 82, 81, 36], ⟨358, true, (122933/1000000)⟩⟩, ⟨.polynomial 56, [95, 31, 94, 74, 32], ⟨469, true, (13853/100000)⟩⟩, ⟨.polynomial 57, [76, 73, 7, 74, 56], ⟨178, true, (185989/1000000)⟩⟩, ⟨.polynomial 16, [90, 82, 88, 11, 61], ⟨479, true, (136083/1000000)⟩⟩, ⟨.polynomial 58, [73, 3, 28, 85, 1, 84, 24], ⟨168, true, (23863/125000)⟩⟩, ⟨.polynomial 59, [11, 34, 10, 85, 82, 20, 56], ⟨346, true, (113719/1000000)⟩⟩, ⟨.polynomial 60, [17, 22, 81, 28, 100, 53, 27], ⟨16, true, (24533/125000)⟩⟩, ⟨.polynomial 20, [13, 86, 79, 15, 81, 14, 62], ⟨457, true, (162591/1000000)⟩⟩]
def state11 : List Endpoint := [⟨457, true, (162591/1000000)⟩, ⟨16, true, (24533/125000)⟩, ⟨346, true, (113719/1000000)⟩, ⟨168, true, (23863/125000)⟩, ⟨479, true, (136083/1000000)⟩, ⟨178, true, (185989/1000000)⟩, ⟨469, true, (13853/100000)⟩, ⟨358, true, (122933/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [46, 87, 77, 15, 80, 52, 63], ⟨567, true, (24489/200000)⟩⟩, ⟨.polynomial 22, [88, 97, 94, 92, 51, 83, 62], ⟨237, true, (253339/1000000)⟩⟩, ⟨.polynomial 23, [76, 98, 95, 85, 51, 84, 63], ⟨267, true, (173029/1000000)⟩⟩, ⟨.polynomial 61, [91, 15, 55, 17, 18, 86, 47], ⟨569, true, (8189/50000)⟩⟩, ⟨.polynomial 62, [109, 81, 23, 28, 49, 85, 48], ⟨67, true, (15257/100000)⟩⟩, ⟨.polynomial 25, [94, 78, 13, 1, 12, 81, 64], ⟨369, true, (14691/100000)⟩⟩, ⟨.polynomial 29, [108, 7, 89], ⟨14, true, (47783/125000)⟩⟩, ⟨.polynomial 63, [109, 2, 88], ⟨47, true, (33857/100000)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (33857/100000)⟩, ⟨14, true, (47783/125000)⟩, ⟨369, true, (14691/100000)⟩, ⟨67, true, (15257/100000)⟩, ⟨569, true, (8189/50000)⟩, ⟨267, true, (173029/1000000)⟩, ⟨237, true, (253339/1000000)⟩, ⟨567, true, (24489/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨47, true, (33857/100000)⟩, ⟨14, true, (47783/125000)⟩, ⟨369, true, (14691/100000)⟩, ⟨67, true, (15257/100000)⟩, ⟨569, true, (8189/50000)⟩, ⟨267, true, (173029/1000000)⟩, ⟨237, true, (253339/1000000)⟩, ⟨567, true, (24489/200000)⟩, ⟨457, true, (162591/1000000)⟩, ⟨346, true, (113719/1000000)⟩, ⟨168, true, (23863/125000)⟩, ⟨479, true, (136083/1000000)⟩, ⟨469, true, (13853/100000)⟩, ⟨358, true, (122933/1000000)⟩, ⟨138, true, (30391/250000)⟩, ⟨389, true, (5427/40000)⟩, ⟨478, true, (80557/250000)⟩, ⟨235, true, (91533/250000)⟩, ⟨15, true, (30611/100000)⟩, ⟨136, true, (246169/1000000)⟩, ⟨367, true, (12637/100000)⟩, ⟨578, false, (517223/1000000)⟩, ⟨357, false, (133337/250000)⟩, ⟨347, false, (497457/1000000)⟩, ⟨27, true, (24229/200000)⟩, ⟨47, false, (139209/250000)⟩, ⟨246, true, (51641/500000)⟩, ⟨345, false, (153/500)⟩, ⟨139, true, (38143/100000)⟩, ⟨137, true, (19543/100000)⟩, ⟨589, false, (325006999137/500000000000)⟩, ⟨158, false, (808315041753/1000000000000)⟩, ⟨489, false, (118791319887/200000000000)⟩, ⟨149, false, (500197939511/1000000000000)⟩, ⟨145, false, (546203638847/1000000000000)⟩, ⟨139, false, (38152803713/62500000000)⟩, ⟨135, false, (847999/1000000)⟩, ⟨249, false, (873821/1000000)⟩, ⟨239, false, (36091/50000)⟩, ⟨235, false, (36091/50000)⟩, ⟨234, false, (13363667207/25000000000)⟩, ⟨19, false, (60509478183/200000000000)⟩, ⟨49, false, (416136418803/500000000000)⟩, ⟨39, false, (98959924097/125000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (152001/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (49115396231/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (14301/25000)⟩, ⟨34, true, (3819206943/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (183573348947/1000000000000)⟩, ⟨24, true, (83863581197/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 19, 25, 26, 31, 32, 35, 36, 37, 39, 47, 48, 51, 56, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 31, [3, 66, 45], ⟨69, true, (33857/100000)⟩⟩, ⟨.polynomial 33, [7, 62, 57], ⟨239, true, (439339/1000000)⟩⟩, ⟨.polynomial 34, [28, 7, 54], ⟨247, true, (369311/1000000)⟩⟩, ⟨.polynomial 35, [8, 64, 48], ⟨269, true, (359029/1000000)⟩⟩, ⟨.polynomial 36, [13, 24, 56], ⟨347, true, (333089/1000000)⟩⟩, ⟨.polynomial 37, [14, 7, 17], ⟨349, true, (399159/1000000)⟩⟩, ⟨.polynomial 64, [63, 8, 10], ⟨359, true, (40369/100000)⟩⟩, ⟨.polynomial 40, [15, 60, 58], ⟨145, true, (348591/1000000)⟩⟩]
def state13 : List Endpoint := [⟨145, true, (348591/1000000)⟩, ⟨359, true, (40369/100000)⟩, ⟨349, true, (399159/1000000)⟩, ⟨347, true, (333089/1000000)⟩, ⟨269, true, (359029/1000000)⟩, ⟨247, true, (369311/1000000)⟩, ⟨239, true, (439339/1000000)⟩, ⟨69, true, (33857/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 42, [59, 15, 56], ⟨156, true, (61689/200000)⟩⟩, ⟨.polynomial 45, [27], ⟨13, true, (30611/100000)⟩⟩, ⟨.polynomial 46, [2], ⟨134, false, (651409/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [36, 63, 14, 81, 80, 22], ⟨469, true, (34659/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [54, 0, 11, 82, 88, 75], ⟨246, true, (6593/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [51, 69, 74, 19, 76, 7], ⟨479, true, (140843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [51, 2, 10, 1, 79, 73, 29], ⟨368, true, (98151/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [52, 1, 76, 12, 89, 16, 82], ⟨17, true, (61893/500000)⟩⟩]
def state14 : List Endpoint := [⟨17, true, (61893/500000)⟩, ⟨368, true, (98151/1000000)⟩, ⟨479, true, (140843/1000000)⟩, ⟨246, true, (6593/62500)⟩, ⟨469, true, (34659/250000)⟩, ⟨134, false, (651409/1000000)⟩, ⟨13, true, (30611/100000)⟩, ⟨156, true, (61689/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [53, 2, 77, 13, 81, 75, 31], ⟨378, true, (27759/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [40, 69, 37, 26, 7, 18, 1], ⟨16, true, (223533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,8, true⟩, [54, 9, 37, 75, 31, 68], ⟨568, true, (4833/40000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [41, 26, 39, 76, 78, 74, 35], ⟨468, true, (13297/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [55, 66, 76, 49, 5, 30, 64], ⟨678, true, (1087/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [55, 72, 74, 29, 94, 93, 11], ⟨37, true, (351083/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [56, 73, 75, 30, 49, 11], ⟨347, false, (96337/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [55, 67, 11, 3, 18, 6, 79], ⟨367, true, (67401/500000)⟩⟩]
def state15 : List Endpoint := [⟨367, true, (67401/500000)⟩, ⟨347, false, (96337/200000)⟩, ⟨37, true, (351083/1000000)⟩, ⟨678, true, (1087/10000)⟩, ⟨468, true, (13297/100000)⟩, ⟨568, true, (4833/40000)⟩, ⟨16, true, (223533/1000000)⟩, ⟨378, true, (27759/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [45, 3, 5, 31, 82, 53, 38], ⟨136, true, (129561/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 2,3, false⟩, [55, 69, 29, 6, 42, 90, 23], ⟨236, true, (39291/200000)⟩⟩, ⟨.polynomial 0, [96, 8, 80], ⟨14, true, (409533/1000000)⟩⟩, ⟨.polynomial 48, [95, 11, 78], ⟨15, true, (154893/500000)⟩⟩, ⟨.polynomial 49, [2, 90, 85], ⟨235, true, (76491/200000)⟩⟩, ⟨.polynomial 65, [38, 4, 83], ⟨134, true, (465841/1000000)⟩⟩, ⟨.polynomial 50, [39, 32, 18], ⟨349, true, (79853/200000)⟩⟩, ⟨.polynomial 66, [88, 7, 38], ⟨357, true, (350247/1000000)⟩⟩]
def state16 : List Endpoint := [⟨357, true, (350247/1000000)⟩, ⟨349, true, (79853/200000)⟩, ⟨134, true, (465841/1000000)⟩, ⟨235, true, (76491/200000)⟩, ⟨15, true, (154893/500000)⟩, ⟨14, true, (409533/1000000)⟩, ⟨236, true, (39291/200000)⟩, ⟨136, true, (129561/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨357, true, (350247/1000000)⟩, ⟨349, true, (79853/200000)⟩, ⟨134, true, (465841/1000000)⟩, ⟨235, true, (76491/200000)⟩, ⟨15, true, (154893/500000)⟩, ⟨14, true, (409533/1000000)⟩, ⟨136, true, (129561/500000)⟩, ⟨367, true, (67401/500000)⟩, ⟨347, false, (96337/200000)⟩, ⟨37, true, (351083/1000000)⟩, ⟨678, true, (1087/10000)⟩, ⟨468, true, (13297/100000)⟩, ⟨368, true, (98151/1000000)⟩, ⟨479, true, (140843/1000000)⟩, ⟨246, true, (6593/62500)⟩, ⟨134, false, (651409/1000000)⟩, ⟨13, true, (30611/100000)⟩, ⟨145, true, (348591/1000000)⟩, ⟨359, true, (40369/100000)⟩, ⟨269, true, (359029/1000000)⟩, ⟨239, true, (439339/1000000)⟩, ⟨47, true, (33857/100000)⟩, ⟨369, true, (14691/100000)⟩, ⟨168, true, (23863/125000)⟩, ⟨358, true, (122933/1000000)⟩, ⟨357, false, (133337/250000)⟩, ⟨27, true, (24229/200000)⟩, ⟨47, false, (139209/250000)⟩, ⟨345, false, (153/500)⟩, ⟨139, true, (38143/100000)⟩, ⟨589, false, (325006999137/500000000000)⟩, ⟨158, false, (808315041753/1000000000000)⟩, ⟨489, false, (118791319887/200000000000)⟩, ⟨149, false, (500197939511/1000000000000)⟩, ⟨145, false, (546203638847/1000000000000)⟩, ⟨139, false, (38152803713/62500000000)⟩, ⟨135, false, (847999/1000000)⟩, ⟨249, false, (873821/1000000)⟩, ⟨239, false, (36091/50000)⟩, ⟨235, false, (36091/50000)⟩, ⟨234, false, (13363667207/25000000000)⟩, ⟨19, false, (60509478183/200000000000)⟩, ⟨49, false, (416136418803/500000000000)⟩, ⟨39, false, (98959924097/125000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (152001/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (49115396231/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (14301/25000)⟩, ⟨34, true, (3819206943/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (183573348947/1000000000000)⟩, ⟨24, true, (83863581197/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 17, 18, 19, 21, 22, 24, 25, 28, 30, 32, 34, 42, 45, 54, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [54, 11, 23], ⟨148, true, (208437/500000)⟩⟩, ⟨.polynomial 1, [54, 14, 47], ⟨149, true, (326843/1000000)⟩⟩, ⟨.polynomial 54, [54, 13, 12], ⟨478, true, (33467/100000)⟩⟩, ⟨.polynomial 67, [80, 32, 19, 23, 46], ⟨123, true, (214681/1000000)⟩⟩, ⟨.polynomial 55, [69, 5, 24, 63, 44], ⟨389, true, (145899/1000000)⟩⟩, ⟨.polynomial 4, [1, 29, 70, 63, 44], ⟨138, true, (125977/1000000)⟩⟩, ⟨.polynomial 5, [66, 0, 65, 64, 21], ⟨358, true, (32119/250000)⟩⟩, ⟨.polynomial 56, [77, 20, 76, 59, 34], ⟨469, true, (139431/1000000)⟩⟩]
def state17 : List Endpoint := [⟨469, true, (139431/1000000)⟩, ⟨358, true, (32119/250000)⟩, ⟨138, true, (125977/1000000)⟩, ⟨389, true, (145899/1000000)⟩, ⟨123, true, (214681/1000000)⟩, ⟨478, true, (33467/100000)⟩, ⟨149, true, (326843/1000000)⟩, ⟨148, true, (208437/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 57, [61, 58, 7, 59, 42], ⟨178, true, (23643/125000)⟩⟩, ⟨.polynomial 16, [72, 65, 70, 10, 47], ⟨479, true, (140857/1000000)⟩⟩, ⟨.polynomial 58, [58, 3, 20, 68, 1, 67, 35], ⟨168, true, (7873/40000)⟩⟩, ⟨.polynomial 59, [28, 23, 10, 68, 66, 17, 42], ⟨346, true, (15013/125000)⟩⟩, ⟨.polynomial 68, [87, 68, 80, 32, 38, 30, 55], ⟨257, true, (33737/250000)⟩⟩, ⟨.polynomial 20, [30, 69, 64, 14, 66, 31, 48], ⟨457, true, (35087/200000)⟩⟩, ⟨.polynomial 22, [70, 78, 75, 16, 34, 67, 47], ⟨237, true, (51923/200000)⟩⟩, ⟨.polynomial 23, [60, 79, 76, 69, 34, 68, 48], ⟨267, true, (87681/500000)⟩⟩]
def state18 : List Endpoint := [⟨267, true, (87681/500000)⟩, ⟨237, true, (51923/200000)⟩, ⟨457, true, (35087/200000)⟩, ⟨257, true, (33737/250000)⟩, ⟨346, true, (15013/125000)⟩, ⟨168, true, (7873/40000)⟩, ⟨479, true, (140857/1000000)⟩, ⟨178, true, (23643/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 69, [73, 69, 23, 33, 16, 70, 31], ⟨567, true, (67709/500000)⟩⟩, ⟨.polynomial 70, [74, 16, 29, 34, 10, 71, 32], ⟨568, true, (65191/500000)⟩⟩, ⟨.polynomial 61, [75, 16, 40, 35, 36, 72, 33], ⟨569, true, (2858/15625)⟩⟩, ⟨.polynomial 62, [92, 67, 24, 26, 35, 71, 34], ⟨67, true, (172071/1000000)⟩⟩, ⟨.polynomial 71, [93, 30, 41, 32, 29, 31, 28], ⟨68, true, (46971/200000)⟩⟩, ⟨.polynomial 25, [79, 65, 15, 2, 14, 68, 52], ⟨369, true, (152699/1000000)⟩⟩, ⟨.polynomial 63, [92, 2, 74], ⟨47, true, (358071/1000000)⟩⟩, ⟨.polynomial 31, [3, 89, 68], ⟨69, true, (358071/1000000)⟩⟩]
def state19 : List Endpoint := [⟨69, true, (358071/1000000)⟩, ⟨47, true, (358071/1000000)⟩, ⟨369, true, (152699/1000000)⟩, ⟨68, true, (46971/200000)⟩, ⟨67, true, (172071/1000000)⟩, ⟨569, true, (2858/15625)⟩, ⟨568, true, (65191/500000)⟩, ⟨567, true, (67709/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 33, [9, 85, 80], ⟨239, true, (89123/200000)⟩⟩, ⟨.polynomial 34, [39, 9, 77], ⟨247, true, (7477/20000)⟩⟩, ⟨.polynomial 72, [13, 87, 75], ⟨259, true, (80237/250000)⟩⟩, ⟨.polynomial 35, [11, 88, 72], ⟨269, true, (180681/500000)⟩⟩, ⟨.polynomial 73, [16, 34, 82], ⟨134, true, (236113/500000)⟩⟩, ⟨.polynomial 36, [17, 36, 81], ⟨347, true, (173953/500000)⟩⟩, ⟨.polynomial 37, [18, 8, 22], ⟨349, true, (206117/500000)⟩⟩, ⟨.polynomial 64, [88, 9, 12], ⟨359, true, (428611/1000000)⟩⟩]
def state20 : List Endpoint := [⟨359, true, (428611/1000000)⟩, ⟨349, true, (206117/500000)⟩, ⟨347, true, (173953/500000)⟩, ⟨134, true, (236113/500000)⟩, ⟨269, true, (180681/500000)⟩, ⟨259, true, (80237/250000)⟩, ⟨247, true, (7477/20000)⟩, ⟨239, true, (89123/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [18, 85, 83], ⟨145, true, (72287/200000)⟩⟩, ⟨.polynomial 41, [87, 44, 22], ⟨148, true, (84559/200000)⟩⟩, ⟨.polynomial 74, [17, 16, 44], ⟨578, true, (749/2000)⟩⟩, ⟨.polynomial 45, [39], ⟨13, true, (154893/500000)⟩⟩, ⟨.polynomial 46, [3], ⟨134, false, (127713/200000)⟩⟩, ⟨.polynomial 46, [8], ⟨145, false, (263887/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 6,8, true⟩, [81, 94, 104, 47, 17, 50, 82], ⟨678, true, (110269/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [66, 91, 19, 109, 108, 29], ⟨469, true, (139433/1000000)⟩⟩]
def state21 : List Endpoint := [⟨469, true, (139433/1000000)⟩, ⟨678, true, (110269/1000000)⟩, ⟨145, false, (263887/500000)⟩, ⟨134, false, (127713/200000)⟩, ⟨13, true, (154893/500000)⟩, ⟨578, true, (749/2000)⟩, ⟨148, true, (84559/200000)⟩, ⟨145, true, (72287/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨469, true, (139433/1000000)⟩, ⟨678, true, (110269/1000000)⟩, ⟨145, false, (263887/500000)⟩, ⟨134, false, (127713/200000)⟩, ⟨13, true, (154893/500000)⟩, ⟨578, true, (749/2000)⟩, ⟨148, true, (84559/200000)⟩, ⟨145, true, (72287/200000)⟩, ⟨359, true, (428611/1000000)⟩, ⟨349, true, (206117/500000)⟩, ⟨347, true, (173953/500000)⟩, ⟨134, true, (236113/500000)⟩, ⟨269, true, (180681/500000)⟩, ⟨259, true, (80237/250000)⟩, ⟨247, true, (7477/20000)⟩, ⟨239, true, (89123/200000)⟩, ⟨69, true, (358071/1000000)⟩, ⟨47, true, (358071/1000000)⟩, ⟨369, true, (152699/1000000)⟩, ⟨569, true, (2858/15625)⟩, ⟨568, true, (65191/500000)⟩, ⟨567, true, (67709/500000)⟩, ⟨237, true, (51923/200000)⟩, ⟨457, true, (35087/200000)⟩, ⟨257, true, (33737/250000)⟩, ⟨346, true, (15013/125000)⟩, ⟨479, true, (140857/1000000)⟩, ⟨358, true, (32119/250000)⟩, ⟨138, true, (125977/1000000)⟩, ⟨389, true, (145899/1000000)⟩, ⟨123, true, (214681/1000000)⟩, ⟨478, true, (33467/100000)⟩, ⟨235, true, (76491/200000)⟩, ⟨15, true, (154893/500000)⟩, ⟨14, true, (409533/1000000)⟩, ⟨367, true, (67401/500000)⟩, ⟨347, false, (96337/200000)⟩, ⟨357, false, (133337/250000)⟩, ⟨47, false, (139209/250000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (325006999137/500000000000)⟩, ⟨158, false, (808315041753/1000000000000)⟩, ⟨489, false, (118791319887/200000000000)⟩, ⟨149, false, (500197939511/1000000000000)⟩, ⟨135, false, (847999/1000000)⟩, ⟨249, false, (873821/1000000)⟩, ⟨239, false, (36091/50000)⟩, ⟨235, false, (36091/50000)⟩, ⟨234, false, (13363667207/25000000000)⟩, ⟨19, false, (60509478183/200000000000)⟩, ⟨49, false, (416136418803/500000000000)⟩, ⟨39, false, (98959924097/125000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (152001/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (49115396231/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (14301/25000)⟩, ⟨34, true, (3819206943/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (83863581197/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 25, 26, 27, 28, 30, 33, 34, 35, 36, 37, 43, 44, 45, 47, 48, 65, 67, 68, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [50, 0, 16, 77, 82, 70], ⟨246, true, (6603/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 1,9, false⟩, [51, 1, 17, 78, 50, 44], ⟨169, false, (51399/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [52, 28, 75, 19, 80, 68, 31], ⟨378, true, (57879/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [49, 66, 71, 25, 73, 12], ⟨479, true, (2227/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,9, false⟩, [50, 67, 72, 26, 17, 12], ⟨579, true, (96573/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [50, 5, 17, 4, 77, 71, 34], ⟨368, true, (19879/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [51, 2, 74, 20, 87, 40, 80], ⟨17, true, (3959/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [43, 66, 42, 32, 11, 41, 0], ⟨16, true, (120597/500000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (120597/500000)⟩, ⟨17, true, (3959/31250)⟩, ⟨368, true, (19879/200000)⟩, ⟨579, true, (96573/1000000)⟩, ⟨479, true, (2227/15625)⟩, ⟨378, true, (57879/500000)⟩, ⟨169, false, (51399/125000)⟩, ⟨246, true, (6603/62500)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [45, 29, 43, 72, 74, 70, 39], ⟨468, true, (6757/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [11, 67, 69, 32, 89, 88, 13], ⟨37, true, (35391/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [12, 68, 70, 33, 44, 43], ⟨17, true, (3961/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [13, 69, 71, 34, 50, 14], ⟨347, false, (467441/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [14, 70, 72, 35, 79, 56], ⟨357, false, (13059/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [15, 71, 73, 36, 24, 78], ⟨137, true, (102751/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [16, 72, 74, 37, 76, 55], ⟨578, false, (507059/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [17, 73, 75, 38, 21, 72], ⟨178, true, (24599/125000)⟩⟩]
def state23 : List Endpoint := [⟨178, true, (24599/125000)⟩, ⟨578, false, (507059/1000000)⟩, ⟨137, true, (102751/500000)⟩, ⟨357, false, (13059/25000)⟩, ⟨347, false, (467441/1000000)⟩, ⟨17, true, (3961/31250)⟩, ⟨37, true, (35391/100000)⟩, ⟨468, true, (6757/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [58, 68, 16, 7, 26, 13, 79], ⟨367, true, (69127/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 4,5, false⟩, [58, 1, 22, 75, 24, 79], ⟨457, true, (44539/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [59, 2, 23, 76, 59], ⟨178, false, (21301/62500)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [4, 20, 39, 40, 98, 9, 97], ⟨36, true, (33033/125000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [5, 21, 40, 41, 85, 6, 48], ⟨136, true, (4218/15625)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [6, 22, 41, 42, 78, 5], ⟨168, true, (50381/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 2,3, false⟩, [62, 74, 41, 42, 54, 94, 37], ⟨236, true, (102571/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [21, 76, 77, 79, 53, 0, 38], ⟨237, true, (261687/1000000)⟩⟩]
def state24 : List Endpoint := [⟨237, true, (261687/1000000)⟩, ⟨236, true, (102571/500000)⟩, ⟨168, true, (50381/250000)⟩, ⟨136, true, (4218/15625)⟩, ⟨36, true, (33033/125000)⟩, ⟨178, false, (21301/62500)⟩, ⟨457, true, (44539/250000)⟩, ⟨367, true, (69127/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨237, true, (261687/1000000)⟩, ⟨236, true, (102571/500000)⟩, ⟨168, true, (50381/250000)⟩, ⟨136, true, (4218/15625)⟩, ⟨36, true, (33033/125000)⟩, ⟨178, false, (21301/62500)⟩, ⟨457, true, (44539/250000)⟩, ⟨367, true, (69127/500000)⟩, ⟨578, false, (507059/1000000)⟩, ⟨137, true, (102751/500000)⟩, ⟨357, false, (13059/25000)⟩, ⟨347, false, (467441/1000000)⟩, ⟨17, true, (3961/31250)⟩, ⟨37, true, (35391/100000)⟩, ⟨468, true, (6757/50000)⟩, ⟨16, true, (120597/500000)⟩, ⟨368, true, (19879/200000)⟩, ⟨579, true, (96573/1000000)⟩, ⟨479, true, (2227/15625)⟩, ⟨469, true, (139433/1000000)⟩, ⟨678, true, (110269/1000000)⟩, ⟨145, false, (263887/500000)⟩, ⟨134, false, (127713/200000)⟩, ⟨13, true, (154893/500000)⟩, ⟨359, true, (428611/1000000)⟩, ⟨269, true, (180681/500000)⟩, ⟨47, true, (358071/1000000)⟩, ⟨369, true, (152699/1000000)⟩, ⟨568, true, (65191/500000)⟩, ⟨567, true, (67709/500000)⟩, ⟨257, true, (33737/250000)⟩, ⟨346, true, (15013/125000)⟩, ⟨358, true, (32119/250000)⟩, ⟨47, false, (139209/250000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (325006999137/500000000000)⟩, ⟨158, false, (808315041753/1000000000000)⟩, ⟨149, false, (500197939511/1000000000000)⟩, ⟨135, false, (847999/1000000)⟩, ⟨249, false, (873821/1000000)⟩, ⟨239, false, (36091/50000)⟩, ⟨235, false, (36091/50000)⟩, ⟨234, false, (13363667207/25000000000)⟩, ⟨19, false, (60509478183/200000000000)⟩, ⟨49, false, (416136418803/500000000000)⟩, ⟨39, false, (98959924097/125000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (152001/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (49115396231/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (14301/25000)⟩, ⟨34, true, (3819206943/12500000000)⟩, ⟨24, true, (83863581197/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 24, 25, 26, 27, 28, 32, 36, 41, 42, 44, 45, 48, 49, 51, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 106, 107] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 0, [70, 15, 55], ⟨14, true, (213597/500000)⟩⟩, ⟨.polynomial 48, [69, 13, 53], ⟨15, true, (19547/62500)⟩⟩, ⟨.polynomial 49, [3, 65, 60], ⟨235, true, (195571/500000)⟩⟩, ⟨.polynomial 75, [3, 65, 60], ⟨239, true, (447687/1000000)⟩⟩, ⟨.polynomial 76, [34, 66, 21], ⟨259, true, (324521/1000000)⟩⟩, ⟨.polynomial 65, [36, 8, 60], ⟨134, true, (30191/62500)⟩⟩, ⟨.polynomial 50, [37, 33, 25], ⟨349, true, (103059/250000)⟩⟩, ⟨.polynomial 66, [65, 14, 36], ⟨357, true, (22917/62500)⟩⟩]
def state25 : List Endpoint := [⟨357, true, (22917/62500)⟩, ⟨349, true, (103059/250000)⟩, ⟨134, true, (30191/62500)⟩, ⟨259, true, (324521/1000000)⟩, ⟨239, true, (447687/1000000)⟩, ⟨235, true, (195571/500000)⟩, ⟨15, true, (19547/62500)⟩, ⟨14, true, (213597/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 77, [17, 65, 56], ⟨139, true, (195751/500000)⟩⟩, ⟨.polynomial 52, [15, 63, 61], ⟨145, true, (91039/250000)⟩⟩, ⟨.polynomial 53, [65, 24, 12], ⟨148, true, (13427/31250)⟩⟩, ⟨.polynomial 1, [65, 29, 59], ⟨149, true, (20533/62500)⟩⟩, ⟨.polynomial 54, [65, 26, 32], ⟨478, true, (338409/1000000)⟩⟩, ⟨.polynomial 78, [42, 41, 33], ⟨578, true, (376069/1000000)⟩⟩, ⟨.polynomial 67, [89, 5, 37, 10, 59], ⟨123, true, (221171/1000000)⟩⟩, ⟨.polynomial 55, [81, 8, 11, 75, 57], ⟨389, true, (18701/125000)⟩⟩]
def state26 : List Endpoint := [⟨389, true, (18701/125000)⟩, ⟨123, true, (221171/1000000)⟩, ⟨578, true, (376069/1000000)⟩, ⟨478, true, (338409/1000000)⟩, ⟨149, true, (20533/62500)⟩, ⟨148, true, (13427/31250)⟩, ⟨145, true, (91039/250000)⟩, ⟨139, true, (195751/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 4, [1, 48, 82, 75, 57], ⟨138, true, (128781/1000000)⟩⟩, ⟨.polynomial 5, [78, 0, 77, 76, 39], ⟨358, true, (131727/1000000)⟩⟩, ⟨.polynomial 56, [88, 36, 87, 71, 51], ⟨469, true, (2183/15625)⟩⟩, ⟨.polynomial 11, [18, 71, 17, 73, 40], ⟨17, true, (130387/1000000)⟩⟩, ⟨.polynomial 57, [74, 71, 9, 72, 41], ⟨178, true, (99001/500000)⟩⟩, ⟨.polynomial 79, [75, 7, 8, 73, 26], ⟨457, true, (97481/500000)⟩⟩, ⟨.polynomial 80, [17, 79, 84, 46, 62], ⟨579, true, (48517/500000)⟩⟩, ⟨.polynomial 58, [73, 5, 43, 82, 2, 81, 33], ⟨168, true, (102603/500000)⟩⟩]
def state27 : List Endpoint := [⟨168, true, (102603/500000)⟩, ⟨579, true, (48517/500000)⟩, ⟨457, true, (97481/500000)⟩, ⟨178, true, (99001/500000)⟩, ⟨17, true, (130387/1000000)⟩, ⟨469, true, (2183/15625)⟩, ⟨358, true, (131727/1000000)⟩, ⟨138, true, (128781/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 81, [2, 40, 11, 82, 80, 31, 32], ⟨346, true, (62821/500000)⟩⟩, ⟨.polynomial 82, [29, 79, 32, 24, 38, 80, 47], ⟨67, true, (4563/25000)⟩⟩, ⟨.polynomial 22, [83, 91, 88, 20, 22, 80, 63], ⟨237, true, (16523/62500)⟩⟩, ⟨.polynomial 23, [74, 92, 89, 82, 52, 81, 64], ⟨267, true, (43949/250000)⟩⟩, ⟨.polynomial 69, [86, 82, 35, 18, 20, 83, 50], ⟨567, true, (36447/250000)⟩⟩, ⟨.polynomial 70, [87, 18, 45, 19, 11, 84, 51], ⟨568, true, (69221/500000)⟩⟩, ⟨.polynomial 61, [88, 18, 57, 20, 54, 85, 52], ⟨569, true, (197349/1000000)⟩⟩, ⟨.polynomial 71, [104, 51, 57, 47, 44, 45, 42], ⟨68, true, (62633/250000)⟩⟩]
def state28 : List Endpoint := [⟨68, true, (62633/250000)⟩, ⟨569, true, (197349/1000000)⟩, ⟨568, true, (69221/500000)⟩, ⟨567, true, (36447/250000)⟩, ⟨267, true, (43949/250000)⟩, ⟨237, true, (16523/62500)⟩, ⟨67, true, (4563/25000)⟩, ⟨346, true, (62821/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨68, true, (62633/250000)⟩, ⟨569, true, (197349/1000000)⟩, ⟨568, true, (69221/500000)⟩, ⟨567, true, (36447/250000)⟩, ⟨267, true, (43949/250000)⟩, ⟨237, true, (16523/62500)⟩, ⟨67, true, (4563/25000)⟩, ⟨346, true, (62821/500000)⟩, ⟨168, true, (102603/500000)⟩, ⟨579, true, (48517/500000)⟩, ⟨457, true, (97481/500000)⟩, ⟨17, true, (130387/1000000)⟩, ⟨469, true, (2183/15625)⟩, ⟨358, true, (131727/1000000)⟩, ⟨138, true, (128781/1000000)⟩, ⟨389, true, (18701/125000)⟩, ⟨123, true, (221171/1000000)⟩, ⟨478, true, (338409/1000000)⟩, ⟨235, true, (195571/500000)⟩, ⟨14, true, (213597/500000)⟩, ⟨136, true, (4218/15625)⟩, ⟨367, true, (69127/500000)⟩, ⟨357, false, (13059/25000)⟩, ⟨347, false, (467441/1000000)⟩, ⟨37, true, (35391/100000)⟩, ⟨468, true, (6757/50000)⟩, ⟨368, true, (19879/200000)⟩, ⟨479, true, (2227/15625)⟩, ⟨678, true, (110269/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (325006999137/500000000000)⟩, ⟨158, false, (808315041753/1000000000000)⟩, ⟨149, false, (500197939511/1000000000000)⟩, ⟨135, false, (847999/1000000)⟩, ⟨249, false, (873821/1000000)⟩, ⟨239, false, (36091/50000)⟩, ⟨235, false, (36091/50000)⟩, ⟨19, false, (60509478183/200000000000)⟩, ⟨49, false, (416136418803/500000000000)⟩, ⟨39, false, (98959924097/125000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (152001/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (49115396231/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (14301/25000)⟩, ⟨34, true, (3819206943/12500000000)⟩, ⟨24, true, (83863581197/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 29, 31, 35, 39, 42, 43, 45, 46, 48, 50, 52, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 25, [53, 40, 14, 1, 13, 43, 31], ⟨369, true, (39189/250000)⟩⟩, ⟨.polynomial 26, [46, 52, 15, 10, 14, 43, 34], ⟨789, true, (105293/1000000)⟩⟩, ⟨.polynomial 63, [65, 8, 49], ⟨47, true, (9213/25000)⟩⟩, ⟨.polynomial 30, [65, 14, 49], ⟨15, true, (316387/1000000)⟩⟩, ⟨.polynomial 31, [10, 65, 45], ⟨69, true, (9213/25000)⟩⟩, ⟨.polynomial 33, [10, 61, 56], ⟨239, true, (7037/15625)⟩⟩, ⟨.polynomial 35, [10, 62, 47], ⟨269, true, (90449/250000)⟩⟩, ⟨.polynomial 73, [14, 27, 56], ⟨134, true, (244297/500000)⟩⟩]
def state29 : List Endpoint := [⟨134, true, (244297/500000)⟩, ⟨269, true, (90449/250000)⟩, ⟨239, true, (7037/15625)⟩, ⟨69, true, (9213/25000)⟩, ⟨15, true, (316387/1000000)⟩, ⟨47, true, (9213/25000)⟩, ⟨789, true, (105293/1000000)⟩, ⟨369, true, (39189/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 37, [15, 7, 20], ⟨349, true, (42211/100000)⟩⟩, ⟨.polynomial 83, [61, 30, 12], ⟨357, true, (188521/500000)⟩⟩, ⟨.polynomial 64, [62, 9, 11], ⟨359, true, (89421/200000)⟩⟩, ⟨.polynomial 40, [21, 59, 57], ⟨145, true, (190481/500000)⟩⟩, ⟨.polynomial 41, [61, 37, 20], ⟨148, true, (216673/500000)⟩⟩, ⟨.polynomial 42, [59, 16, 57], ⟨156, true, (82947/250000)⟩⟩, ⟨.polynomial 84, [0, 45, 16], ⟨168, false, (169043/500000)⟩⟩, ⟨.polynomial 74, [18, 17, 43], ⟨578, true, (394499/1000000)⟩⟩]
def state30 : List Endpoint := [⟨578, true, (394499/1000000)⟩, ⟨168, false, (169043/500000)⟩, ⟨156, true, (82947/250000)⟩, ⟨148, true, (216673/500000)⟩, ⟨145, true, (190481/500000)⟩, ⟨359, true, (89421/200000)⟩, ⟨357, true, (188521/500000)⟩, ⟨349, true, (42211/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 43, [18, 17, 56], ⟨589, true, (428791/1000000)⟩⟩, ⟨.polynomial 45, [13], ⟨13, true, (316387/1000000)⟩⟩, ⟨.polynomial 46, [6], ⟨134, false, (309519/500000)⟩⟩, ⟨.polynomial 46, [11], ⟨145, false, (255703/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 6,8, true⟩, [59, 71, 81, 44, 20, 46, 60], ⟨678, true, (1754/15625)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [59, 33, 16, 84, 88, 79], ⟨246, true, (21141/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 1,9, false⟩, [60, 34, 17, 85, 59, 54], ⟨169, false, (205563/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [61, 50, 84, 20, 87, 77, 38], ⟨378, true, (23613/200000)⟩⟩]
def state31 : List Endpoint := [⟨378, true, (23613/200000)⟩, ⟨169, false, (205563/500000)⟩, ⟨246, true, (21141/200000)⟩, ⟨678, true, (1754/15625)⟩, ⟨145, false, (255703/500000)⟩, ⟨134, false, (309519/500000)⟩, ⟨13, true, (316387/1000000)⟩, ⟨589, true, (428791/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [59, 75, 80, 29, 82, 15], ⟨479, true, (719/5000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [59, 37, 18, 3, 85, 79, 40], ⟨368, true, (99847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [49, 73, 47, 33, 8, 45, 37], ⟨16, true, (127589/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [49, 30, 48, 79, 81, 77, 44], ⟨468, true, (34173/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [8, 74, 76, 38, 94, 93, 10], ⟨37, true, (358137/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [9, 75, 77, 39, 48, 25], ⟨17, true, (135221/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [10, 76, 78, 40, 59, 11], ⟨347, false, (449539/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [11, 77, 79, 41, 86, 64], ⟨357, false, (255969/500000)⟩⟩]
def state32 : List Endpoint := [⟨357, false, (255969/500000)⟩, ⟨347, false, (449539/1000000)⟩, ⟨17, true, (135221/1000000)⟩, ⟨37, true, (358137/1000000)⟩, ⟨468, true, (34173/250000)⟩, ⟨16, true, (127589/500000)⟩, ⟨368, true, (99847/1000000)⟩, ⟨479, true, (719/5000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [12, 78, 80, 42, 24, 85], ⟨137, true, (13441/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [13, 79, 81, 43, 13], ⟨457, false, (162703/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [14, 80, 82, 44, 84, 65], ⟨578, false, (497417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [15, 81, 83, 45, 22, 80], ⟨178, true, (205009/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 4,5, false⟩, [67, 0, 20, 82, 24, 86], ⟨457, true, (49157/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [68, 1, 21, 83, 68], ⟨178, false, (320817/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [3, 17, 40, 41, 103, 9, 102], ⟨36, true, (137451/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [4, 18, 41, 42, 92, 6, 53], ⟨136, true, (5607/20000)⟩⟩]
def state33 : List Endpoint := [⟨136, true, (5607/20000)⟩, ⟨36, true, (137451/500000)⟩, ⟨178, false, (320817/1000000)⟩, ⟨457, true, (49157/250000)⟩, ⟨178, true, (205009/1000000)⟩, ⟨578, false, (497417/1000000)⟩, ⟨457, false, (162703/500000)⟩, ⟨137, true, (13441/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨136, true, (5607/20000)⟩, ⟨36, true, (137451/500000)⟩, ⟨178, false, (320817/1000000)⟩, ⟨457, true, (49157/250000)⟩, ⟨178, true, (205009/1000000)⟩, ⟨578, false, (497417/1000000)⟩, ⟨457, false, (162703/500000)⟩, ⟨137, true, (13441/62500)⟩, ⟨357, false, (255969/500000)⟩, ⟨347, false, (449539/1000000)⟩, ⟨17, true, (135221/1000000)⟩, ⟨37, true, (358137/1000000)⟩, ⟨468, true, (34173/250000)⟩, ⟨16, true, (127589/500000)⟩, ⟨368, true, (99847/1000000)⟩, ⟨479, true, (719/5000)⟩, ⟨378, true, (23613/200000)⟩, ⟨169, false, (205563/500000)⟩, ⟨678, true, (1754/15625)⟩, ⟨145, false, (255703/500000)⟩, ⟨134, false, (309519/500000)⟩, ⟨13, true, (316387/1000000)⟩, ⟨589, true, (428791/1000000)⟩, ⟨168, false, (169043/500000)⟩, ⟨156, true, (82947/250000)⟩, ⟨359, true, (89421/200000)⟩, ⟨357, true, (188521/500000)⟩, ⟨239, true, (7037/15625)⟩, ⟨47, true, (9213/25000)⟩, ⟨789, true, (105293/1000000)⟩, ⟨569, true, (197349/1000000)⟩, ⟨568, true, (69221/500000)⟩, ⟨567, true, (36447/250000)⟩, ⟨346, true, (62821/500000)⟩, ⟨358, true, (131727/1000000)⟩, ⟨123, true, (221171/1000000)⟩, ⟨235, true, (195571/500000)⟩, ⟨589, false, (325006999137/500000000000)⟩, ⟨158, false, (808315041753/1000000000000)⟩, ⟨149, false, (500197939511/1000000000000)⟩, ⟨249, false, (873821/1000000)⟩, ⟨235, false, (36091/50000)⟩, ⟨19, false, (60509478183/200000000000)⟩, ⟨49, false, (416136418803/500000000000)⟩, ⟨39, false, (98959924097/125000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (152001/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (49115396231/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨24, true, (83863581197/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 29, 30, 34, 37, 38, 41, 42, 43, 47, 53, 56, 58, 70, 71, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [5, 18, 31, 32, 50, 4], ⟨168, true, (106839/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 2,3, false⟩, [38, 46, 31, 32, 37, 65, 28], ⟨236, true, (211769/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 3,7, true⟩, [39, 47, 32, 33, 28, 18, 58], ⟨367, true, (2207/15625)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [20, 49, 50, 52, 38, 1, 30], ⟨237, true, (66967/250000)⟩⟩, ⟨.polynomial 0, [71, 17, 58], ⟨14, true, (220589/500000)⟩⟩, ⟨.polynomial 48, [71, 15, 56], ⟨15, true, (321221/1000000)⟩⟩, ⟨.polynomial 49, [4, 67, 63], ⟨235, true, (397769/1000000)⟩⟩, ⟨.polynomial 75, [3, 67, 63], ⟨239, true, (113467/250000)⟩⟩]
def state34 : List Endpoint := [⟨239, true, (113467/250000)⟩, ⟨235, true, (397769/1000000)⟩, ⟨15, true, (321221/1000000)⟩, ⟨14, true, (220589/500000)⟩, ⟨237, true, (66967/250000)⟩, ⟨367, true, (2207/15625)⟩, ⟨236, true, (211769/1000000)⟩, ⟨168, true, (106839/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 65, [41, 8, 62], ⟨134, true, (31187/62500)⟩⟩, ⟨.polynomial 85, [66, 9, 33], ⟨135, true, (352569/500000)⟩⟩, ⟨.polynomial 66, [67, 7, 42], ⟨357, true, (95009/250000)⟩⟩, ⟨.polynomial 77, [18, 67, 58], ⟨139, true, (12533/31250)⟩⟩, ⟨.polynomial 52, [15, 65, 63], ⟨145, true, (95657/250000)⟩⟩, ⟨.polynomial 53, [67, 25, 12], ⟨148, true, (44337/100000)⟩⟩, ⟨.polynomial 1, [67, 29, 61], ⟨149, true, (1649/5000)⟩⟩, ⟨.polynomial 54, [67, 27, 33], ⟨478, true, (85487/250000)⟩⟩]
def state35 : List Endpoint := [⟨478, true, (85487/250000)⟩, ⟨149, true, (1649/5000)⟩, ⟨148, true, (44337/100000)⟩, ⟨145, true, (95657/250000)⟩, ⟨139, true, (12533/31250)⟩, ⟨357, true, (95009/250000)⟩, ⟨135, true, (352569/500000)⟩, ⟨134, true, (31187/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 78, [48, 47, 34], ⟨578, true, (198243/500000)⟩⟩, ⟨.polynomial 86, [21, 64, 46], ⟨189, true, (201651/500000)⟩⟩, ⟨.polynomial 67, [88, 6, 39, 10, 62], ⟨123, true, (14281/62500)⟩⟩, ⟨.polynomial 4, [0, 53, 83, 9, 60], ⟨138, true, (132549/1000000)⟩⟩, ⟨.polynomial 5, [79, 0, 78, 10, 40], ⟨358, true, (138481/1000000)⟩⟩, ⟨.polynomial 11, [16, 72, 15, 74, 40], ⟨17, true, (138643/1000000)⟩⟩, ⟨.polynomial 87, [22, 67, 36, 70, 45], ⟨369, true, (31903/200000)⟩⟩, ⟨.polynomial 88, [34, 75, 51, 20, 32], ⟨67, true, (94941/500000)⟩⟩]
def state36 : List Endpoint := [⟨67, true, (94941/500000)⟩, ⟨369, true, (31903/200000)⟩, ⟨17, true, (138643/1000000)⟩, ⟨358, true, (138481/1000000)⟩, ⟨138, true, (132549/1000000)⟩, ⟨123, true, (14281/62500)⟩, ⟨189, true, (201651/500000)⟩, ⟨578, true, (198243/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 79, [77, 7, 8, 75, 26], ⟨457, true, (10703/50000)⟩⟩, ⟨.polynomial 79, [78, 8, 9, 76, 31], ⟨178, true, (105521/500000)⟩⟩, ⟨.polynomial 89, [6, 71, 40, 8, 49], ⟨389, true, (9723/62500)⟩⟩, ⟨.polynomial 90, [11, 28, 43, 94, 85, 3, 36], ⟨68, true, (54563/200000)⟩⟩, ⟨.polynomial 58, [77, 7, 46, 18, 2, 85, 36], ⟨168, true, (43623/200000)⟩⟩, ⟨.polynomial 81, [4, 43, 13, 86, 84, 26, 34], ⟨346, true, (133309/1000000)⟩⟩, ⟨.polynomial 82, [31, 83, 27, 25, 41, 84, 50], ⟨67, true, (24471/125000)⟩⟩, ⟨.polynomial 91, [29, 84, 28, 94, 27, 85, 51], ⟨267, true, (1473/8000)⟩⟩]
def state37 : List Endpoint := [⟨267, true, (1473/8000)⟩, ⟨67, true, (24471/125000)⟩, ⟨346, true, (133309/1000000)⟩, ⟨168, true, (43623/200000)⟩, ⟨68, true, (54563/200000)⟩, ⟨389, true, (9723/62500)⟩, ⟨178, true, (105521/500000)⟩, ⟨457, true, (10703/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨267, true, (1473/8000)⟩, ⟨67, true, (24471/125000)⟩, ⟨346, true, (133309/1000000)⟩, ⟨168, true, (43623/200000)⟩, ⟨68, true, (54563/200000)⟩, ⟨389, true, (9723/62500)⟩, ⟨457, true, (10703/50000)⟩, ⟨369, true, (31903/200000)⟩, ⟨17, true, (138643/1000000)⟩, ⟨358, true, (138481/1000000)⟩, ⟨138, true, (132549/1000000)⟩, ⟨123, true, (14281/62500)⟩, ⟨478, true, (85487/250000)⟩, ⟨149, true, (1649/5000)⟩, ⟨148, true, (44337/100000)⟩, ⟨145, true, (95657/250000)⟩, ⟨357, true, (95009/250000)⟩, ⟨135, true, (352569/500000)⟩, ⟨134, true, (31187/62500)⟩, ⟨239, true, (113467/250000)⟩, ⟨235, true, (397769/1000000)⟩, ⟨367, true, (2207/15625)⟩, ⟨136, true, (5607/20000)⟩, ⟨357, false, (255969/500000)⟩, ⟨37, true, (358137/1000000)⟩, ⟨468, true, (34173/250000)⟩, ⟨368, true, (99847/1000000)⟩, ⟨479, true, (719/5000)⟩, ⟨678, true, (1754/15625)⟩, ⟨134, false, (309519/500000)⟩, ⟨589, true, (428791/1000000)⟩, ⟨359, true, (89421/200000)⟩, ⟨589, false, (325006999137/500000000000)⟩, ⟨158, false, (808315041753/1000000000000)⟩, ⟨149, false, (500197939511/1000000000000)⟩, ⟨249, false, (873821/1000000)⟩, ⟨235, false, (36091/50000)⟩, ⟨19, false, (60509478183/200000000000)⟩, ⟨49, false, (416136418803/500000000000)⟩, ⟨39, false, (98959924097/125000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (152001/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (49115396231/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨24, true, (83863581197/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 16, 17, 18, 19, 21, 22, 23, 24, 25, 29, 32, 40, 43, 44, 46, 47, 50, 52, 54, 57, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 22, [50, 56, 54, 18, 19, 47, 34], ⟨237, true, (839/3125)⟩⟩, ⟨.polynomial 69, [52, 48, 22, 16, 17, 49, 30], ⟨567, true, (158371/1000000)⟩⟩, ⟨.polynomial 70, [53, 16, 28, 17, 11, 50, 31], ⟨568, true, (18641/125000)⟩⟩, ⟨.polynomial 61, [54, 16, 10, 18, 34, 51, 32], ⟨569, true, (215313/1000000)⟩⟩, ⟨.polynomial 92, [52, 34, 47, 53, 17, 1, 37], ⟨469, true, (142279/1000000)⟩⟩, ⟨.polynomial 63, [65, 6, 51], ⟨47, true, (47721/125000)⟩⟩, ⟨.polynomial 30, [65, 14, 51], ⟨15, true, (324643/1000000)⟩⟩, ⟨.polynomial 31, [8, 65, 48], ⟨69, true, (47721/125000)⟩⟩]
def state38 : List Endpoint := [⟨69, true, (47721/125000)⟩, ⟨15, true, (324643/1000000)⟩, ⟨47, true, (47721/125000)⟩, ⟨469, true, (142279/1000000)⟩, ⟨569, true, (215313/1000000)⟩, ⟨568, true, (18641/125000)⟩, ⟨567, true, (158371/1000000)⟩, ⟨237, true, (839/3125)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 33, [7, 62, 58], ⟨239, true, (5681/12500)⟩⟩, ⟨.polynomial 35, [9, 63, 50], ⟨269, true, (2961/8000)⟩⟩, ⟨.polynomial 73, [12, 32, 58], ⟨134, true, (506659/1000000)⟩⟩, ⟨.polynomial 83, [62, 32, 9], ⟨357, true, (392619/1000000)⟩⟩, ⟨.polynomial 40, [18, 59, 57], ⟨145, true, (20003/50000)⟩⟩, ⟨.polynomial 41, [61, 38, 16], ⟨148, true, (447807/1000000)⟩⟩, ⟨.polynomial 42, [59, 12, 58], ⟨156, true, (344371/1000000)⟩⟩, ⟨.polynomial 84, [0, 12, 18], ⟨158, true, (355807/500000)⟩⟩]
def state39 : List Endpoint := [⟨158, true, (355807/500000)⟩, ⟨156, true, (344371/1000000)⟩, ⟨148, true, (447807/1000000)⟩, ⟨145, true, (20003/50000)⟩, ⟨357, true, (392619/1000000)⟩, ⟨134, true, (506659/1000000)⟩, ⟨269, true, (2961/8000)⟩, ⟨239, true, (5681/12500)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 84, [1, 49, 13], ⟨168, false, (314817/1000000)⟩⟩, ⟨.polynomial 74, [15, 14, 45], ⟨578, true, (83951/200000)⟩⟩, ⟨.polynomial 45, [11], ⟨13, true, (324643/1000000)⟩⟩, ⟨.polynomial 46, [6], ⟨134, false, (29997/50000)⟩⟩, ⟨.polynomial 46, [9], ⟨145, false, (493341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 6,8, true⟩, [60, 71, 79, 45, 25, 47, 61], ⟨678, true, (114927/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [60, 17, 14, 82, 84, 77], ⟨246, true, (53111/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 1,9, false⟩, [61, 18, 15, 83, 60, 57], ⟨169, false, (102629/250000)⟩⟩]
def state40 : List Endpoint := [⟨169, false, (102629/250000)⟩, ⟨246, true, (53111/500000)⟩, ⟨678, true, (114927/1000000)⟩, ⟨145, false, (493341/1000000)⟩, ⟨134, false, (29997/50000)⟩, ⟨13, true, (324643/1000000)⟩, ⟨578, true, (83951/200000)⟩, ⟨168, false, (314817/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨169, false, (102629/250000)⟩, ⟨246, true, (53111/500000)⟩, ⟨678, true, (114927/1000000)⟩, ⟨145, false, (493341/1000000)⟩, ⟨134, false, (29997/50000)⟩, ⟨13, true, (324643/1000000)⟩, ⟨578, true, (83951/200000)⟩, ⟨168, false, (314817/1000000)⟩, ⟨158, true, (355807/500000)⟩, ⟨156, true, (344371/1000000)⟩, ⟨148, true, (447807/1000000)⟩, ⟨145, true, (20003/50000)⟩, ⟨357, true, (392619/1000000)⟩, ⟨134, true, (506659/1000000)⟩, ⟨269, true, (2961/8000)⟩, ⟨239, true, (5681/12500)⟩, ⟨47, true, (47721/125000)⟩, ⟨469, true, (142279/1000000)⟩, ⟨569, true, (215313/1000000)⟩, ⟨568, true, (18641/125000)⟩, ⟨567, true, (158371/1000000)⟩, ⟨389, true, (9723/62500)⟩, ⟨457, true, (10703/50000)⟩, ⟨358, true, (138481/1000000)⟩, ⟨138, true, (132549/1000000)⟩, ⟨123, true, (14281/62500)⟩, ⟨478, true, (85487/250000)⟩, ⟨135, true, (352569/500000)⟩, ⟨235, true, (397769/1000000)⟩, ⟨367, true, (2207/15625)⟩, ⟨357, false, (255969/500000)⟩, ⟨479, true, (719/5000)⟩, ⟨589, false, (325006999137/500000000000)⟩, ⟨158, false, (808315041753/1000000000000)⟩, ⟨249, false, (873821/1000000)⟩, ⟨235, false, (36091/50000)⟩, ⟨49, false, (416136418803/500000000000)⟩, ⟨39, false, (98959924097/125000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (152001/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 29, 30, 33, 34, 35, 36, 41, 44, 45, 47, 51, 56, 57, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 81, 82, 85, 87] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [36, 31, 53, 16, 54, 49, 21], ⟨378, true, (1217/10000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [35, 18, 15, 2, 53, 50, 22], ⟨368, true, (20121/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [32, 22, 31, 50, 51, 48, 28], ⟨468, true, (8639/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [6, 45, 47, 25, 16, 30], ⟨137, true, (57109/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [7, 46, 48, 26, 7], ⟨457, false, (307341/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [8, 47, 49, 27, 51, 38], ⟨578, false, (30377/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [9, 48, 50, 28, 16, 14], ⟨178, true, (218563/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 4,5, false⟩, [40, 0, 13, 49, 18, 53], ⟨457, true, (218449/1000000)⟩⟩]
def state41 : List Endpoint := [⟨457, true, (218449/1000000)⟩, ⟨178, true, (218563/1000000)⟩, ⟨578, false, (30377/62500)⟩, ⟨457, false, (307341/1000000)⟩, ⟨137, true, (57109/250000)⟩, ⟨468, true, (8639/62500)⟩, ⟨368, true, (20121/200000)⟩, ⟨378, true, (1217/10000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [41, 1, 14, 50, 41], ⟨178, false, (295561/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [3, 11, 28, 29, 36, 5, 33], ⟨136, true, (74341/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 2,3, false⟩, [42, 48, 28, 29, 38, 62, 25], ⟨236, true, (13721/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 3,7, true⟩, [43, 49, 29, 30, 23, 10, 58], ⟨367, true, (72687/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [12, 51, 52, 53, 37, 1, 27], ⟨237, true, (274791/1000000)⟩⟩, ⟨.polynomial 75, [0, 64, 60], ⟨239, true, (460791/1000000)⟩⟩, ⟨.polynomial 85, [62, 4, 23], ⟨135, true, (146947/200000)⟩⟩, ⟨.polynomial 66, [63, 3, 35], ⟨357, true, (79349/200000)⟩⟩]
def state42 : List Endpoint := [⟨357, true, (79349/200000)⟩, ⟨135, true, (146947/200000)⟩, ⟨239, true, (460791/1000000)⟩, ⟨237, true, (274791/1000000)⟩, ⟨367, true, (72687/500000)⟩, ⟨236, true, (13721/62500)⟩, ⟨136, true, (74341/250000)⟩, ⟨178, false, (295561/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨357, true, (79349/200000)⟩, ⟨135, true, (146947/200000)⟩, ⟨239, true, (460791/1000000)⟩, ⟨367, true, (72687/500000)⟩, ⟨178, false, (295561/1000000)⟩, ⟨457, true, (218449/1000000)⟩, ⟨578, false, (30377/62500)⟩, ⟨457, false, (307341/1000000)⟩, ⟨137, true, (57109/250000)⟩, ⟨468, true, (8639/62500)⟩, ⟨368, true, (20121/200000)⟩, ⟨678, true, (114927/1000000)⟩, ⟨134, false, (29997/50000)⟩, ⟨13, true, (324643/1000000)⟩, ⟨168, false, (314817/1000000)⟩, ⟨156, true, (344371/1000000)⟩, ⟨568, true, (18641/125000)⟩, ⟨567, true, (158371/1000000)⟩, ⟨358, true, (138481/1000000)⟩, ⟨158, false, (808315041753/1000000000000)⟩, ⟨235, false, (36091/50000)⟩, ⟨39, false, (98959924097/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (152001/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 4, 7, 8, 10, 11, 12, 13, 14, 18, 20, 21, 23, 25, 35, 36, 39, 49, 51, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 71] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 77, [8, 29, 22], ⟨139, true, (103609/250000)⟩⟩, ⟨.polynomial 52, [6, 27, 25], ⟨145, true, (404449/1000000)⟩⟩, ⟨.polynomial 54, [27, 11, 13], ⟨478, true, (346151/1000000)⟩⟩, ⟨.polynomial 78, [20, 19, 14], ⟨578, true, (211213/500000)⟩⟩, ⟨.polynomial 67, [38, 3, 17, 6, 25], ⟨123, true, (5941/25000)⟩⟩, ⟨.polynomial 4, [0, 23, 38, 6, 25], ⟨138, true, (28051/200000)⟩⟩, ⟨.polynomial 5, [38, 0, 37, 7, 18], ⟨358, true, (14943/100000)⟩⟩, ⟨.polynomial 79, [33, 3, 4, 31, 11], ⟨457, true, (241837/1000000)⟩⟩]
def state43 : List Endpoint := [⟨457, true, (241837/1000000)⟩, ⟨358, true, (14943/100000)⟩, ⟨138, true, (28051/200000)⟩, ⟨123, true, (5941/25000)⟩, ⟨578, true, (211213/500000)⟩, ⟨478, true, (346151/1000000)⟩, ⟨145, true, (404449/1000000)⟩, ⟨139, true, (103609/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 79, [34, 4, 5, 32, 15], ⟨178, true, (232567/1000000)⟩⟩, ⟨.polynomial 93, [3, 20, 19, 0, 23], ⟨378, true, (62761/500000)⟩⟩, ⟨.polynomial 81, [2, 20, 7, 40, 38, 13, 16], ⟨346, true, (144109/1000000)⟩⟩, ⟨.polynomial 69, [41, 37, 14, 9, 11, 38, 23], ⟨567, true, (173921/1000000)⟩⟩, ⟨.polynomial 24, [13, 23, 6, 0, 5, 35, 31], ⟨367, true, (30367/200000)⟩⟩, ⟨.polynomial 94, [14, 24, 28, 3, 43, 4, 19], ⟨136, true, (76793/250000)⟩⟩, ⟨.polynomial 73, [3, 0, 41], ⟨134, true, (544281/1000000)⟩⟩, ⟨.polynomial 40, [7, 41, 39], ⟨145, true, (427837/1000000)⟩⟩]
def state44 : List Endpoint := [⟨145, true, (427837/1000000)⟩, ⟨134, true, (544281/1000000)⟩, ⟨136, true, (76793/250000)⟩, ⟨367, true, (30367/200000)⟩, ⟨567, true, (173921/1000000)⟩, ⟨346, true, (144109/1000000)⟩, ⟨378, true, (62761/500000)⟩, ⟨178, true, (232567/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨145, true, (427837/1000000)⟩, ⟨134, true, (544281/1000000)⟩, ⟨136, true, (76793/250000)⟩, ⟨367, true, (30367/200000)⟩, ⟨346, true, (144109/1000000)⟩, ⟨457, true, (241837/1000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 5, 8, 40, 42, 43, 46] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 46, [0], ⟨134, false, (572163/1000000)⟩⟩, ⟨.polynomial 46, [2], ⟨145, false, (455719/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [1, 10, 4, 6, 1], ⟨136, false, (167527/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [1, 9, 10, 8, 7, 12, 0], ⟨367, false, (37479/250000)⟩⟩]
def state45 : List Endpoint := [⟨367, false, (37479/250000)⟩, ⟨136, false, (167527/500000)⟩, ⟨145, false, (455719/1000000)⟩, ⟨134, false, (572163/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmpppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP hCQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 7) (u := 0) (low := (30367/200000)) (high := (37479/250000))
    hstate45 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmmpppmpp.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBFP hBQS hCFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpppmppm
