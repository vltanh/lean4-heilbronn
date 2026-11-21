module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmppmmppp

/-! The scalar contradiction of the BC/SH route Rpmppmmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmmpppm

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-10586265497/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-12196070449/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4078356883/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-87734788451/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-1917729593/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((25501138729/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-48822645711/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-18150136609/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-32207989809/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-24820485797/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,1,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-103512666307/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((11723206663/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-6082418897/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-2846693313/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-7231456227/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,8,9) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb19 := (Bracket.fact (2,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨169, false, (401533050677/1000000000000)⟩, ⟨159, false, (33967883309/100000000000)⟩, ⟨369, false, (13611344791/31250000000)⟩, ⟨139, false, (128170523/195312500)⟩, ⟨356, false, (130973/250000)⟩, ⟨135, false, (875617/1000000)⟩, ⟨134, false, (175157104583/200000000000)⟩, ⟨345, false, (54959184209/200000000000)⟩, ⟨129, false, (11875646707/25000000000)⟩, ⟨259, false, (751319/1000000)⟩, ⟨125, false, (103235397599/125000000000)⟩, ⟨124, false, (43807008779/50000000000)⟩, ⟨239, false, (726309/1000000)⟩, ⟨123, false, (79551898461/125000000000)⟩, ⟨89, false, (871969/1000000)⟩, ⟨69, false, (231474378433/500000000000)⟩, ⟨18, false, (748201/1000000)⟩, ⟨39, false, (25760979347/31250000000)⟩, ⟨13, false, (655137515017/1000000000000)⟩, ⟨34, false, (411098370197/500000000000)⟩, ⟨29, false, (18976691241/40000000000)⟩, ⟨25, false, (130611374637/200000000000)⟩, ⟨24, false, (162404389713/250000000000)⟩, ⟨23, false, (64806373143/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12421393281/100000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18130088367/25000000000)⟩, ⟨349, true, (14706328281/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (239956174911/500000000000)⟩, ⟨345, true, (124383/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (87687024399/200000000000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (174363945273/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (55268977801/500000000000)⟩, ⟨35, true, (29023366821/40000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (401533050677/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((401533050677/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (33967883309/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((33967883309/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (13611344791/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((13611344791/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (128170523/195312500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((128170523/195312500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (130973/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((130973/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (875617/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((875617/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (175157104583/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((175157104583/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (54959184209/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((54959184209/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (11875646707/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((11875646707/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (751319/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((751319/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (103235397599/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((103235397599/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (43807008779/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((43807008779/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (726309/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((726309/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (79551898461/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((79551898461/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (871969/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((871969/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (231474378433/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((231474378433/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (748201/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((748201/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (25760979347/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((25760979347/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (655137515017/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((655137515017/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (411098370197/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((411098370197/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (18976691241/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((18976691241/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (130611374637/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((130611374637/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (162404389713/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((162404389713/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (64806373143/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((64806373143/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (12421393281/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-12421393281/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (18130088367/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-18130088367/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (14706328281/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-14706328281/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (239956174911/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-239956174911/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (124383/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-124383/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (87687024399/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-87687024399/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (174363945273/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-174363945273/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (55268977801/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-55268977801/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (29023366821/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-29023366821/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(-1,[245, 126]), (-1,[124, 256]), (1,[246, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [[(-1,[125, 269]), (-1,[256, 129]), (1,[259, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 3 5 1 7
def clause : Clause := [[(-1,[135, 267]), (-1,[157, 236]), (-1,[137, 256]), (1,[357, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (-1,[167, 29]), (1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (1,[689, 13]), (-1,[89, 136]), (-1,[69, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (1,[567, 123]), (-1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 6 0 2 7 9
def clause : Clause := [[(1,[27, 169]), (-1,[279, 16]), (-1,[79, 126]), (-1,[29, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [[(-1,[125, 267]), (-1,[256, 127]), (1,[257, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [[(1,[29, 379]), (-1,[39, 279]), (-1,[79, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 8 3 6 7 9
def clause : Clause := [[(-1,[367, 89]), (-1,[679, 38]), (-1,[379, 68]), (1,[369, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 1 0 2 7 9
def clause : Clause := [[(1,[27, 139]), (-1,[279, 13]), (-1,[79, 123]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 8 0 2 3 9
def clause : Clause := [[(-1,[23, 689]), (-1,[239, 68]), (1,[39, 268]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(1,[27, 579]), (-1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 5 4 1 6 9
def clause : Clause := [[(-1,[146, 259]), (-1,[169, 245]), (1,[469, 125]), (-1,[149, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨9,0,2,5,7⟩
def clause : Clause := [[(1,[29, 579]), (-1,[59, 279]), (-1,[79, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 61, 44], ⟨27, false, (144209/500000)⟩⟩, ⟨.polynomial 1, [11, 53, 50], ⟨156, false, (159971/250000)⟩⟩, ⟨.polynomial 2, [7, 39, 31], ⟨357, false, (689617/1000000)⟩⟩, ⟨.polynomial 3, [78, 63, 75, 73, 20], ⟨28, true, (23141/200000)⟩⟩, ⟨.polynomial 4, [74, 66, 73, 67, 18], ⟨36, true, (109387/1000000)⟩⟩, ⟨.polynomial 5, [61, 54, 60, 57, 15], ⟨246, true, (97783/1000000)⟩⟩, ⟨.polynomial 6, [59, 51, 58, 54, 15], ⟨126, true, (3011/25000)⟩⟩, ⟨.polynomial 7, [78, 48, 77, 50, 26], ⟨358, true, (49397/500000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (49397/500000)⟩, ⟨126, true, (3011/25000)⟩, ⟨246, true, (97783/1000000)⟩, ⟨36, true, (109387/1000000)⟩, ⟨28, true, (23141/200000)⟩, ⟨357, false, (689617/1000000)⟩, ⟨156, false, (159971/250000)⟩, ⟨27, false, (144209/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [78, 48, 77, 49, 27], ⟨389, true, (59021/500000)⟩⟩, ⟨.polynomial 9, [48, 44, 1, 47, 13], ⟨138, true, (146273/1000000)⟩⟩, ⟨.polynomial 10, [51, 42, 50, 43, 17], ⟨489, true, (16377/125000)⟩⟩, ⟨.polynomial 11, [64, 38, 4, 40, 9], ⟨127, true, (118369/1000000)⟩⟩, ⟨.polynomial 12, [51, 38, 50, 40, 10], ⟨139, true, (329717/1000000)⟩⟩, ⟨.polynomial 13, [8, 39, 75, 51, 15], ⟨16, true, (129639/1000000)⟩⟩, ⟨.polynomial 14, [52, 74, 40, 84, 1, 77, 30], ⟨369, true, (33693/200000)⟩⟩, ⟨.polynomial 15, [54, 62, 44, 74, 52, 67, 12], ⟨126, true, (61441/500000)⟩⟩]
def state1 : List Endpoint := [⟨126, true, (61441/500000)⟩, ⟨369, true, (33693/200000)⟩, ⟨16, true, (129639/1000000)⟩, ⟨139, true, (329717/1000000)⟩, ⟨127, true, (118369/1000000)⟩, ⟨489, true, (16377/125000)⟩, ⟨138, true, (146273/1000000)⟩, ⟨389, true, (59021/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [2, 60, 43, 88, 81, 61, 24], ⟨67, true, (9821/100000)⟩⟩, ⟨.polynomial 17, [48, 61, 44, 71, 47, 62, 25], ⟨467, true, (79333/500000)⟩⟩, ⟨.polynomial 18, [86, 8, 81, 60, 85, 56, 36], ⟨468, true, (25699/200000)⟩⟩, ⟨.polynomial 19, [82, 6, 79, 57, 81, 9, 37], ⟨689, true, (103807/500000)⟩⟩, ⟨.polynomial 20, [72, 57, 67, 59, 71, 58, 33], ⟨567, true, (32067/200000)⟩⟩, ⟨.polynomial 21, [73, 8, 66, 60, 71, 59, 34], ⟨569, true, (194927/1000000)⟩⟩, ⟨.polynomial 22, [66, 8, 83, 6, 94, 49, 22], ⟨27, true, (61553/500000)⟩⟩, ⟨.polynomial 23, [93, 47, 14, 6, 83, 59, 40], ⟨678, true, (104827/1000000)⟩⟩]
def state2 : List Endpoint := [⟨678, true, (104827/1000000)⟩, ⟨27, true, (61553/500000)⟩, ⟨569, true, (194927/1000000)⟩, ⟨567, true, (32067/200000)⟩, ⟨689, true, (103807/500000)⟩, ⟨468, true, (25699/200000)⟩, ⟨467, true, (79333/500000)⟩, ⟨67, true, (9821/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [1, 85, 68], ⟨29, true, (154553/500000)⟩⟩, ⟨.polynomial 25, [20, 11, 63], ⟨13, true, (166013/500000)⟩⟩, ⟨.polynomial 26, [94, 89, 7], ⟨48, true, (62899/200000)⟩⟩, ⟨.polynomial 27, [10, 88, 51], ⟨69, true, (28421/100000)⟩⟩, ⟨.polynomial 28, [87, 73, 13], ⟨239, true, (70893/200000)⟩⟩, ⟨.polynomial 29, [81, 76, 8], ⟨257, true, (69267/200000)⟩⟩, ⟨.polynomial 30, [82, 75, 8], ⟨259, true, (380927/1000000)⟩⟩, ⟨.polynomial 31, [77, 76, 11], ⟨289, true, (196807/500000)⟩⟩]
def state3 : List Endpoint := [⟨289, true, (196807/500000)⟩, ⟨259, true, (380927/1000000)⟩, ⟨257, true, (69267/200000)⟩, ⟨239, true, (70893/200000)⟩, ⟨69, true, (28421/100000)⟩, ⟨48, true, (62899/200000)⟩, ⟨13, true, (166013/500000)⟩, ⟨29, true, (154553/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [62, 14, 59], ⟨146, true, (172333/500000)⟩⟩, ⟨.polynomial 33, [62, 12, 60], ⟨156, true, (69267/200000)⟩⟩, ⟨.polynomial 34, [7, 56], ⟨248, true, (57393/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,3, true⟩, [55, 79, 96, 12, 110, 52], ⟨37, false, (241463/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [56, 80, 97, 13, 32, 50], ⟨78, false, (15857/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,3, true⟩, [57, 81, 98, 14, 60, 49], ⟨237, false, (505073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,5, true⟩, [58, 82, 99, 15, 59, 47], ⟨257, false, (73097/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [59, 83, 100, 16, 108, 10], ⟨379, true, (20553/100000)⟩⟩]
def state4 : List Endpoint := [⟨379, true, (20553/100000)⟩, ⟨257, false, (73097/125000)⟩, ⟨237, false, (505073/1000000)⟩, ⟨78, false, (15857/31250)⟩, ⟨37, false, (241463/500000)⟩, ⟨248, true, (57393/500000)⟩, ⟨156, true, (69267/200000)⟩, ⟨146, true, (172333/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨379, true, (20553/100000)⟩, ⟨257, false, (73097/125000)⟩, ⟨237, false, (505073/1000000)⟩, ⟨78, false, (15857/31250)⟩, ⟨37, false, (241463/500000)⟩, ⟨248, true, (57393/500000)⟩, ⟨156, true, (69267/200000)⟩, ⟨146, true, (172333/500000)⟩, ⟨289, true, (196807/500000)⟩, ⟨259, true, (380927/1000000)⟩, ⟨257, true, (69267/200000)⟩, ⟨69, true, (28421/100000)⟩, ⟨48, true, (62899/200000)⟩, ⟨13, true, (166013/500000)⟩, ⟨29, true, (154553/500000)⟩, ⟨678, true, (104827/1000000)⟩, ⟨27, true, (61553/500000)⟩, ⟨567, true, (32067/200000)⟩, ⟨67, true, (9821/100000)⟩, ⟨126, true, (61441/500000)⟩, ⟨127, true, (118369/1000000)⟩, ⟨489, true, (16377/125000)⟩, ⟨138, true, (146273/1000000)⟩, ⟨389, true, (59021/500000)⟩, ⟨358, true, (49397/500000)⟩, ⟨246, true, (97783/1000000)⟩, ⟨36, true, (109387/1000000)⟩, ⟨27, false, (144209/500000)⟩, ⟨159, false, (33967883309/100000000000)⟩, ⟨139, false, (128170523/195312500)⟩, ⟨356, false, (130973/250000)⟩, ⟨135, false, (875617/1000000)⟩, ⟨134, false, (175157104583/200000000000)⟩, ⟨129, false, (11875646707/25000000000)⟩, ⟨259, false, (751319/1000000)⟩, ⟨125, false, (103235397599/125000000000)⟩, ⟨124, false, (43807008779/50000000000)⟩, ⟨123, false, (79551898461/125000000000)⟩, ⟨89, false, (871969/1000000)⟩, ⟨69, false, (231474378433/500000000000)⟩, ⟨39, false, (25760979347/31250000000)⟩, ⟨29, false, (18976691241/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12421393281/100000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18130088367/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124383/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (87687024399/200000000000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (174363945273/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (55268977801/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 23, 24, 28, 29, 30, 31, 32, 34, 35, 39, 41, 43, 44, 45, 46, 48, 49, 50, 51, 53, 54, 55, 57, 60, 64, 65, 66, 67, 68, 69, 70, 72, 74, 76, 77, 78, 79, 81, 83, 84, 85, 87, 92, 93, 94, 95, 96, 97, 98, 100, 101, 103, 104, 105, 106, 108, 109, 110, 113, 114, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [41, 57, 68, 16, 12, 5, 21], ⟨478, true, (79073/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [42, 58, 69, 17, 68, 9], ⟨789, true, (53301/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [6, 53, 20, 28, 76, 2], ⟨369, true, (90101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [7, 54, 21, 29, 15, 58, 2], ⟨468, true, (15041/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [8, 55, 22, 30, 71, 27, 2], ⟨689, true, (15657/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [44, 47, 73, 23, 17, 1, 26], ⟨478, true, (17177/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 21, 75, 24, 84, 72, 71], ⟨236, true, (127089/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [45, 2, 18, 76, 82, 81], ⟨36, true, (110047/1000000)⟩⟩]
def state5 : List Endpoint := [⟨36, true, (110047/1000000)⟩, ⟨236, true, (127089/1000000)⟩, ⟨478, true, (17177/100000)⟩, ⟨689, true, (15657/62500)⟩, ⟨468, true, (15041/100000)⟩, ⟨369, true, (90101/500000)⟩, ⟨789, true, (53301/250000)⟩, ⟨478, true, (79073/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [10, 59, 67, 1, 85, 21, 79], ⟨16, true, (34253/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [45, 16, 28, 34, 18, 58, 55], ⟨569, true, (51567/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [45, 16, 29, 70, 75, 34, 32], ⟨368, true, (4993/50000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [12, 28, 70, 71, 72, 31], ⟨126, true, (25839/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [46, 2, 70, 72, 47, 58], ⟨156, false, (76239/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 1,9, false⟩, [47, 3, 71, 73, 46, 41], ⟨169, false, (399473/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [1, 59, 31, 61, 75, 2], ⟨127, true, (125521/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [1, 57, 58, 60, 92, 91, 29], ⟨27, true, (14331/100000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (14331/100000)⟩, ⟨127, true, (125521/1000000)⟩, ⟨169, false, (399473/1000000)⟩, ⟨156, false, (76239/125000)⟩, ⟨126, true, (25839/200000)⟩, ⟨368, true, (4993/50000)⟩, ⟨569, true, (51567/250000)⟩, ⟨16, true, (34253/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [31, 58], ⟨89, true, (704677/1000000)⟩⟩, ⟨.polynomial 0, [1, 85, 74], ⟨29, true, (32931/100000)⟩⟩, ⟨.polynomial 36, [10, 9, 71], ⟨13, true, (340059/1000000)⟩⟩, ⟨.polynomial 37, [92, 88, 15], ⟨48, true, (33641/100000)⟩⟩, ⟨.polynomial 38, [13, 8, 73], ⟨123, true, (87321/250000)⟩⟩, ⟨.polynomial 39, [14, 80, 72], ⟨237, true, (313089/1000000)⟩⟩, ⟨.polynomial 40, [15, 80, 19], ⟨239, true, (400291/1000000)⟩⟩, ⟨.polynomial 1, [58, 83, 11], ⟨156, false, (603689/1000000)⟩⟩]
def state7 : List Endpoint := [⟨156, false, (603689/1000000)⟩, ⟨239, true, (400291/1000000)⟩, ⟨237, true, (313089/1000000)⟩, ⟨123, true, (87321/250000)⟩, ⟨48, true, (33641/100000)⟩, ⟨13, true, (340059/1000000)⟩, ⟨29, true, (32931/100000)⟩, ⟨89, true, (704677/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [84, 82, 14], ⟨259, true, (98067/250000)⟩⟩, ⟨.polynomial 42, [77, 25, 68], ⟨139, true, (39153/100000)⟩⟩, ⟨.polynomial 3, [104, 9, 8, 101, 66], ⟨28, true, (15457/125000)⟩⟩, ⟨.polynomial 5, [91, 15, 90, 87, 62], ⟨246, true, (4217/40000)⟩⟩, ⟨.polynomial 43, [89, 87, 88, 13, 29], ⟨126, true, (32583/250000)⟩⟩, ⟨.polynomial 9, [83, 18, 53, 82, 59], ⟨138, true, (15577/100000)⟩⟩, ⟨.polynomial 11, [91, 75, 1, 77, 6], ⟨127, true, (12699/100000)⟩⟩, ⟨.polynomial 44, [105, 88, 99, 8, 72], ⟨379, true, (214513/1000000)⟩⟩]
def state8 : List Endpoint := [⟨379, true, (214513/1000000)⟩, ⟨127, true, (12699/100000)⟩, ⟨138, true, (15577/100000)⟩, ⟨126, true, (32583/250000)⟩, ⟨246, true, (4217/40000)⟩, ⟨28, true, (15457/125000)⟩, ⟨139, true, (39153/100000)⟩, ⟨259, true, (98067/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨379, true, (214513/1000000)⟩, ⟨127, true, (12699/100000)⟩, ⟨138, true, (15577/100000)⟩, ⟨126, true, (32583/250000)⟩, ⟨246, true, (4217/40000)⟩, ⟨28, true, (15457/125000)⟩, ⟨139, true, (39153/100000)⟩, ⟨259, true, (98067/250000)⟩, ⟨239, true, (400291/1000000)⟩, ⟨237, true, (313089/1000000)⟩, ⟨123, true, (87321/250000)⟩, ⟨48, true, (33641/100000)⟩, ⟨13, true, (340059/1000000)⟩, ⟨29, true, (32931/100000)⟩, ⟨89, true, (704677/1000000)⟩, ⟨169, false, (399473/1000000)⟩, ⟨368, true, (4993/50000)⟩, ⟨16, true, (34253/250000)⟩, ⟨36, true, (110047/1000000)⟩, ⟨236, true, (127089/1000000)⟩, ⟨478, true, (17177/100000)⟩, ⟨689, true, (15657/62500)⟩, ⟨257, false, (73097/125000)⟩, ⟨78, false, (15857/31250)⟩, ⟨37, false, (241463/500000)⟩, ⟨146, true, (172333/500000)⟩, ⟨257, true, (69267/200000)⟩, ⟨69, true, (28421/100000)⟩, ⟨489, true, (16377/125000)⟩, ⟨389, true, (59021/500000)⟩, ⟨358, true, (49397/500000)⟩, ⟨27, false, (144209/500000)⟩, ⟨139, false, (128170523/195312500)⟩, ⟨356, false, (130973/250000)⟩, ⟨135, false, (875617/1000000)⟩, ⟨134, false, (175157104583/200000000000)⟩, ⟨129, false, (11875646707/25000000000)⟩, ⟨125, false, (103235397599/125000000000)⟩, ⟨124, false, (43807008779/50000000000)⟩, ⟨123, false, (79551898461/125000000000)⟩, ⟨89, false, (871969/1000000)⟩, ⟨69, false, (231474378433/500000000000)⟩, ⟨39, false, (25760979347/31250000000)⟩, ⟨29, false, (18976691241/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12421393281/100000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18130088367/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124383/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (87687024399/200000000000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (174363945273/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (55268977801/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 21, 23, 24, 25, 26, 27, 33, 35, 36, 39, 42, 43, 53, 55, 56, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [53, 14, 44, 75, 0, 69, 23], ⟨369, true, (188727/1000000)⟩⟩, ⟨.polynomial 46, [56, 15, 17, 71, 3, 28, 43], ⟨168, true, (144469/1000000)⟩⟩, ⟨.polynomial 16, [19, 61, 49, 15, 73, 62, 38], ⟨67, true, (109503/1000000)⟩⟩, ⟨.polynomial 17, [28, 62, 50, 67, 53, 63, 39], ⟨467, true, (85761/500000)⟩⟩, ⟨.polynomial 47, [63, 16, 72, 14, 17, 58, 36], ⟨27, true, (144361/1000000)⟩⟩, ⟨.polynomial 20, [67, 59, 66, 61, 31, 60, 44], ⟨567, true, (6807/40000)⟩⟩, ⟨.polynomial 21, [68, 12, 66, 62, 13, 61, 45], ⟨569, true, (220511/1000000)⟩⟩, ⟨.polynomial 23, [82, 51, 36, 4, 21, 60, 49], ⟨678, true, (107649/1000000)⟩⟩]
def state9 : List Endpoint := [⟨678, true, (107649/1000000)⟩, ⟨569, true, (220511/1000000)⟩, ⟨567, true, (6807/40000)⟩, ⟨27, true, (144361/1000000)⟩, ⟨467, true, (85761/500000)⟩, ⟨67, true, (109503/1000000)⟩, ⟨168, true, (144469/1000000)⟩, ⟨369, true, (188727/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [86, 29, 16, 77, 21, 24, 50], ⟨268, true, (3541/31250)⟩⟩, ⟨.polynomial 24, [4, 77, 68], ⟨29, true, (330361/1000000)⟩⟩, ⟨.polynomial 27, [7, 78, 54], ⟨69, true, (295503/1000000)⟩⟩, ⟨.polynomial 49, [80, 0, 51], ⟨689, false, (241733/500000)⟩⟩, ⟨.polynomial 28, [31, 72, 11], ⟨239, true, (25551/62500)⟩⟩, ⟨.polynomial 50, [50, 75, 16], ⟨156, false, (75319/125000)⟩⟩, ⟨.polynomial 29, [76, 75, 8], ⟨257, true, (14247/40000)⟩⟩, ⟨.polynomial 30, [77, 75, 8], ⟨259, true, (406511/1000000)⟩⟩]
def state10 : List Endpoint := [⟨259, true, (406511/1000000)⟩, ⟨257, true, (14247/40000)⟩, ⟨156, false, (75319/125000)⟩, ⟨239, true, (25551/62500)⟩, ⟨689, false, (241733/500000)⟩, ⟨69, true, (295503/1000000)⟩, ⟨29, true, (330361/1000000)⟩, ⟨268, true, (3541/31250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 31, [7, 76, 37], ⟨289, true, (57103/125000)⟩⟩, ⟨.polynomial 32, [67, 13, 64], ⟨146, true, (178761/500000)⟩⟩, ⟨.polynomial 33, [67, 12, 65], ⟨156, true, (14247/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [62, 78, 87, 14, 24, 59], ⟨78, false, (101173/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [63, 79, 88, 15, 94, 7], ⟨379, true, (27023/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [64, 80, 89, 16, 35, 4], ⟨789, true, (28461/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [46, 75, 19, 40, 33, 79, 42], ⟨468, true, (2466/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [47, 76, 20, 41, 37, 52, 1], ⟨689, true, (255999/1000000)⟩⟩]
def state11 : List Endpoint := [⟨689, true, (255999/1000000)⟩, ⟨468, true, (2466/15625)⟩, ⟨789, true, (28461/125000)⟩, ⟨379, true, (27023/125000)⟩, ⟨78, false, (101173/200000)⟩, ⟨156, true, (14247/40000)⟩, ⟨146, true, (178761/500000)⟩, ⟨289, true, (57103/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [65, 68, 92, 21, 35, 1, 52], ⟨478, true, (88831/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 17, 94, 22, 103, 34, 92], ⟨236, true, (133461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [66, 2, 15, 95, 101, 100], ⟨36, true, (111479/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [65, 9, 30, 31, 11, 78, 75], ⟨569, true, (55233/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [65, 9, 31, 90, 95, 58, 30], ⟨368, true, (50491/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [66, 10, 32, 91, 67, 81], ⟨146, false, (19363/31250)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [52, 24, 91, 92, 93, 31], ⟨126, true, (65283/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [1, 78, 27, 81, 89, 65, 64], ⟨357, false, (672733/1000000)⟩⟩]
def state12 : List Endpoint := [⟨357, false, (672733/1000000)⟩, ⟨126, true, (65283/500000)⟩, ⟨146, false, (19363/31250)⟩, ⟨368, true, (50491/500000)⟩, ⟨569, true, (55233/250000)⟩, ⟨36, true, (111479/1000000)⟩, ⟨236, true, (133461/1000000)⟩, ⟨478, true, (88831/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨357, false, (672733/1000000)⟩, ⟨126, true, (65283/500000)⟩, ⟨368, true, (50491/500000)⟩, ⟨569, true, (55233/250000)⟩, ⟨36, true, (111479/1000000)⟩, ⟨236, true, (133461/1000000)⟩, ⟨478, true, (88831/500000)⟩, ⟨689, true, (255999/1000000)⟩, ⟨468, true, (2466/15625)⟩, ⟨379, true, (27023/125000)⟩, ⟨78, false, (101173/200000)⟩, ⟨146, true, (178761/500000)⟩, ⟨257, true, (14247/40000)⟩, ⟨156, false, (75319/125000)⟩, ⟨689, false, (241733/500000)⟩, ⟨69, true, (295503/1000000)⟩, ⟨29, true, (330361/1000000)⟩, ⟨678, true, (107649/1000000)⟩, ⟨567, true, (6807/40000)⟩, ⟨168, true, (144469/1000000)⟩, ⟨369, true, (188727/1000000)⟩, ⟨138, true, (15577/100000)⟩, ⟨169, false, (399473/1000000)⟩, ⟨37, false, (241463/500000)⟩, ⟨489, true, (16377/125000)⟩, ⟨389, true, (59021/500000)⟩, ⟨27, false, (144209/500000)⟩, ⟨356, false, (130973/250000)⟩, ⟨135, false, (875617/1000000)⟩, ⟨134, false, (175157104583/200000000000)⟩, ⟨129, false, (11875646707/25000000000)⟩, ⟨125, false, (103235397599/125000000000)⟩, ⟨124, false, (43807008779/50000000000)⟩, ⟨123, false, (79551898461/125000000000)⟩, ⟨89, false, (871969/1000000)⟩, ⟨69, false, (231474378433/500000000000)⟩, ⟨39, false, (25760979347/31250000000)⟩, ⟨29, false, (18976691241/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12421393281/100000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18130088367/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124383/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (87687024399/200000000000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (174363945273/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (55268977801/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 17, 18, 20, 21, 22, 24, 26, 30, 31, 34, 47, 56, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [13, 41, 18, 43, 57, 1], ⟨127, true, (63633/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [23, 39, 40, 42, 72, 71, 17], ⟨27, true, (148259/1000000)⟩⟩, ⟨.polynomial 35, [19, 40], ⟨89, true, (707499/1000000)⟩⟩, ⟨.polynomial 0, [1, 65, 56], ⟨29, true, (334259/1000000)⟩⟩, ⟨.polynomial 37, [71, 67, 12], ⟨48, true, (21489/62500)⟩⟩, ⟨.polynomial 39, [10, 60, 52], ⟨237, true, (319461/1000000)⟩⟩, ⟨.polynomial 40, [11, 60, 26], ⟨239, true, (103797/250000)⟩⟩, ⟨.polynomial 41, [63, 61, 10], ⟨259, true, (101733/250000)⟩⟩]
def state13 : List Endpoint := [⟨259, true, (101733/250000)⟩, ⟨239, true, (103797/250000)⟩, ⟨237, true, (319461/1000000)⟩, ⟨48, true, (21489/62500)⟩, ⟨29, true, (334259/1000000)⟩, ⟨89, true, (707499/1000000)⟩, ⟨27, true, (148259/1000000)⟩, ⟨127, true, (63633/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 51, [7, 61, 47], ⟨129, true, (156633/500000)⟩⟩, ⟨.polynomial 42, [57, 18, 48], ⟨139, true, (50273/125000)⟩⟩, ⟨.polynomial 3, [82, 7, 6, 79, 46], ⟨28, true, (62319/500000)⟩⟩, ⟨.polynomial 52, [63, 32, 62, 61, 40], ⟨358, true, (24783/250000)⟩⟩, ⟨.polynomial 9, [62, 14, 0, 61, 39], ⟨138, true, (157383/1000000)⟩⟩, ⟨.polynomial 53, [72, 55, 4, 59, 44], ⟨149, true, (7829/62500)⟩⟩, ⟨.polynomial 54, [77, 54, 29, 33, 28], ⟨16, true, (14197/100000)⟩⟩, ⟨.polynomial 55, [81, 68, 77, 27, 41], ⟨579, true, (28967/200000)⟩⟩]
def state14 : List Endpoint := [⟨579, true, (28967/200000)⟩, ⟨16, true, (14197/100000)⟩, ⟨149, true, (7829/62500)⟩, ⟨138, true, (157383/1000000)⟩, ⟨358, true, (24783/250000)⟩, ⟨28, true, (62319/500000)⟩, ⟨139, true, (50273/125000)⟩, ⟨129, true, (156633/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [84, 69, 78, 9, 53], ⟨379, true, (108717/500000)⟩⟩, ⟨.polynomial 45, [64, 14, 55, 86, 0, 80, 27], ⟨369, true, (47591/250000)⟩⟩, ⟨.polynomial 46, [67, 15, 20, 82, 5, 33, 54], ⟨168, true, (73813/500000)⟩⟩, ⟨.polynomial 56, [30, 11, 59, 79, 5, 75, 50], ⟨469, true, (15573/62500)⟩⟩, ⟨.polynomial 15, [70, 75, 63, 25, 68, 76, 20], ⟨126, true, (3289/25000)⟩⟩, ⟨.polynomial 16, [6, 74, 62, 17, 86, 75, 51], ⟨67, true, (55721/500000)⟩⟩, ⟨.polynomial 17, [33, 75, 63, 80, 66, 76, 52], ⟨467, true, (87019/500000)⟩⟩, ⟨.polynomial 20, [79, 71, 78, 73, 35, 72, 56], ⟨567, true, (171613/1000000)⟩⟩]
def state15 : List Endpoint := [⟨567, true, (171613/1000000)⟩, ⟨467, true, (87019/500000)⟩, ⟨67, true, (55721/500000)⟩, ⟨126, true, (3289/25000)⟩, ⟨469, true, (15573/62500)⟩, ⟨168, true, (73813/500000)⟩, ⟨369, true, (47591/250000)⟩, ⟨379, true, (108717/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 21, [80, 14, 78, 74, 16, 73, 57], ⟨569, true, (224211/1000000)⟩⟩, ⟨.polynomial 23, [94, 63, 50, 3, 22, 72, 61], ⟨678, true, (21649/200000)⟩⟩, ⟨.polynomial 48, [98, 33, 19, 89, 22, 28, 62], ⟨268, true, (58333/500000)⟩⟩, ⟨.polynomial 57, [93, 89, 11], ⟨59, true, (66167/200000)⟩⟩, ⟨.polynomial 27, [6, 90, 66], ⟨69, true, (148721/500000)⟩⟩, ⟨.polynomial 49, [92, 0, 63], ⟨689, false, (481527/1000000)⟩⟩, ⟨.polynomial 28, [35, 84, 12], ⟨239, true, (16673/40000)⟩⟩, ⟨.polynomial 50, [62, 87, 10], ⟨156, false, (150331/250000)⟩⟩]
def state16 : List Endpoint := [⟨156, false, (150331/250000)⟩, ⟨239, true, (16673/40000)⟩, ⟨689, false, (481527/1000000)⟩, ⟨69, true, (148721/500000)⟩, ⟨59, true, (66167/200000)⟩, ⟨268, true, (58333/500000)⟩, ⟨678, true, (21649/200000)⟩, ⟨569, true, (224211/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 29, [88, 87, 8], ⟨257, true, (357613/1000000)⟩⟩, ⟨.polynomial 30, [89, 87, 8], ⟨259, true, (410211/1000000)⟩⟩, ⟨.polynomial 31, [7, 88, 41], ⟨289, true, (93133/200000)⟩⟩, ⟨.polynomial 32, [79, 12, 76], ⟨146, true, (180019/500000)⟩⟩, ⟨.polynomial 33, [79, 12, 77], ⟨156, true, (357613/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [74, 90, 99, 35, 26, 71], ⟨78, false, (505673/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [75, 91, 100, 36, 106, 7], ⟨379, true, (108877/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [76, 92, 101, 37, 11, 5], ⟨579, true, (145267/1000000)⟩⟩]
def state17 : List Endpoint := [⟨579, true, (145267/1000000)⟩, ⟨379, true, (108877/500000)⟩, ⟨78, false, (505673/1000000)⟩, ⟨156, true, (357613/1000000)⟩, ⟨146, true, (180019/500000)⟩, ⟨289, true, (93133/200000)⟩, ⟨259, true, (410211/1000000)⟩, ⟨257, true, (357613/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨579, true, (145267/1000000)⟩, ⟨379, true, (108877/500000)⟩, ⟨78, false, (505673/1000000)⟩, ⟨156, true, (357613/1000000)⟩, ⟨146, true, (180019/500000)⟩, ⟨289, true, (93133/200000)⟩, ⟨259, true, (410211/1000000)⟩, ⟨257, true, (357613/1000000)⟩, ⟨156, false, (150331/250000)⟩, ⟨689, false, (481527/1000000)⟩, ⟨69, true, (148721/500000)⟩, ⟨678, true, (21649/200000)⟩, ⟨567, true, (171613/1000000)⟩, ⟨467, true, (87019/500000)⟩, ⟨67, true, (55721/500000)⟩, ⟨126, true, (3289/25000)⟩, ⟨469, true, (15573/62500)⟩, ⟨168, true, (73813/500000)⟩, ⟨369, true, (47591/250000)⟩, ⟨138, true, (157383/1000000)⟩, ⟨358, true, (24783/250000)⟩, ⟨237, true, (319461/1000000)⟩, ⟨48, true, (21489/62500)⟩, ⟨29, true, (334259/1000000)⟩, ⟨89, true, (707499/1000000)⟩, ⟨27, true, (148259/1000000)⟩, ⟨36, true, (111479/1000000)⟩, ⟨478, true, (88831/500000)⟩, ⟨169, false, (399473/1000000)⟩, ⟨37, false, (241463/500000)⟩, ⟨489, true, (16377/125000)⟩, ⟨389, true, (59021/500000)⟩, ⟨356, false, (130973/250000)⟩, ⟨135, false, (875617/1000000)⟩, ⟨134, false, (175157104583/200000000000)⟩, ⟨129, false, (11875646707/25000000000)⟩, ⟨125, false, (103235397599/125000000000)⟩, ⟨124, false, (43807008779/50000000000)⟩, ⟨123, false, (79551898461/125000000000)⟩, ⟨89, false, (871969/1000000)⟩, ⟨69, false, (231474378433/500000000000)⟩, ⟨39, false, (25760979347/31250000000)⟩, ⟨29, false, (18976691241/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12421393281/100000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18130088367/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124383/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (174363945273/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (55268977801/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 16, 17, 18, 19, 20, 21, 22, 27, 28, 34, 35, 36, 37, 38, 44, 46, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [42, 58, 66, 25, 24, 5], ⟨789, true, (9199/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [30, 53, 15, 27, 23, 57, 28], ⟨468, true, (80423/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [31, 54, 16, 28, 26, 33, 1], ⟨689, true, (64349/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [43, 46, 69, 17, 25, 1, 33], ⟨478, true, (89879/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 15, 71, 18, 80, 25, 69], ⟨236, true, (134649/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [44, 2, 15, 72, 78, 77], ⟨36, true, (27931/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,4, false⟩, [42, 9, 21, 67, 70, 69], ⟨246, true, (26481/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [43, 10, 22, 68, 72, 27, 26], ⟨368, true, (50613/500000)⟩⟩]
def state18 : List Endpoint := [⟨368, true, (50613/500000)⟩, ⟨246, true, (26481/250000)⟩, ⟨36, true, (27931/250000)⟩, ⟨236, true, (134649/1000000)⟩, ⟨478, true, (89879/500000)⟩, ⟨689, true, (64349/250000)⟩, ⟨468, true, (80423/500000)⟩, ⟨789, true, (9199/40000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [44, 11, 23, 69, 45, 59], ⟨146, false, (618129/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [0, 55, 22, 58, 66, 42, 41], ⟨357, false, (134449/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [18, 56, 22, 58, 72, 25], ⟨127, true, (399/3125)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [39, 54, 55, 57, 86, 85, 34], ⟨27, true, (74583/500000)⟩⟩, ⟨.polynomial 35, [23, 55], ⟨89, true, (141619/200000)⟩⟩, ⟨.polynomial 0, [1, 79, 71], ⟨29, true, (167583/500000)⟩⟩, ⟨.polynomial 37, [85, 81, 12], ⟨48, true, (173423/500000)⟩⟩, ⟨.polynomial 58, [85, 81, 15], ⟨59, true, (331267/1000000)⟩⟩]
def state19 : List Endpoint := [⟨59, true, (331267/1000000)⟩, ⟨48, true, (173423/500000)⟩, ⟨29, true, (167583/500000)⟩, ⟨89, true, (141619/200000)⟩, ⟨27, true, (74583/500000)⟩, ⟨127, true, (399/3125)⟩, ⟨357, false, (134449/200000)⟩, ⟨146, false, (618129/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 39, [11, 76, 68], ⟨237, true, (320649/1000000)⟩⟩, ⟨.polynomial 40, [12, 76, 35], ⟨239, true, (418013/1000000)⟩⟩, ⟨.polynomial 59, [11, 77, 34], ⟨249, true, (112023/250000)⟩⟩, ⟨.polynomial 51, [8, 77, 63], ⟨129, true, (3921/12500)⟩⟩, ⟨.polynomial 42, [73, 21, 64], ⟨139, true, (201877/500000)⟩⟩, ⟨.polynomial 3, [97, 8, 7, 94, 62], ⟨28, true, (124827/1000000)⟩⟩, ⟨.polynomial 52, [79, 41, 78, 77, 56], ⟨358, true, (99361/1000000)⟩⟩, ⟨.polynomial 9, [78, 15, 0, 77, 55], ⟨138, true, (157761/1000000)⟩⟩]
def state20 : List Endpoint := [⟨138, true, (157761/1000000)⟩, ⟨358, true, (99361/1000000)⟩, ⟨28, true, (124827/1000000)⟩, ⟨139, true, (201877/500000)⟩, ⟨129, true, (3921/12500)⟩, ⟨249, true, (112023/250000)⟩, ⟨239, true, (418013/1000000)⟩, ⟨237, true, (320649/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [87, 71, 4, 75, 60], ⟨149, true, (62663/500000)⟩⟩, ⟨.polynomial 54, [92, 70, 35, 42, 34], ⟨16, true, (72537/500000)⟩⟩, ⟨.polynomial 44, [98, 84, 92, 8, 68], ⟨379, true, (217987/1000000)⟩⟩, ⟨.polynomial 60, [11, 85, 93, 33, 69], ⟨579, true, (145351/1000000)⟩⟩, ⟨.polynomial 45, [80, 15, 71, 101, 1, 95, 30], ⟨369, true, (23831/125000)⟩⟩, ⟨.polynomial 46, [83, 16, 21, 97, 5, 39, 70], ⟨168, true, (148227/1000000)⟩⟩, ⟨.polynomial 56, [34, 36, 75, 94, 5, 91, 66], ⟨469, true, (62961/250000)⟩⟩, ⟨.polynomial 15, [86, 91, 79, 26, 84, 92, 21], ⟨126, true, (131819/1000000)⟩⟩]
def state21 : List Endpoint := [⟨126, true, (131819/1000000)⟩, ⟨469, true, (62961/250000)⟩, ⟨168, true, (148227/1000000)⟩, ⟨369, true, (23831/125000)⟩, ⟨579, true, (145351/1000000)⟩, ⟨379, true, (217987/1000000)⟩, ⟨16, true, (72537/500000)⟩, ⟨149, true, (62663/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨126, true, (131819/1000000)⟩, ⟨469, true, (62961/250000)⟩, ⟨168, true, (148227/1000000)⟩, ⟨369, true, (23831/125000)⟩, ⟨579, true, (145351/1000000)⟩, ⟨16, true, (72537/500000)⟩, ⟨138, true, (157761/1000000)⟩, ⟨358, true, (99361/1000000)⟩, ⟨28, true, (124827/1000000)⟩, ⟨139, true, (201877/500000)⟩, ⟨249, true, (112023/250000)⟩, ⟨239, true, (418013/1000000)⟩, ⟨237, true, (320649/1000000)⟩, ⟨48, true, (173423/500000)⟩, ⟨29, true, (167583/500000)⟩, ⟨89, true, (141619/200000)⟩, ⟨27, true, (74583/500000)⟩, ⟨368, true, (50613/500000)⟩, ⟨36, true, (27931/250000)⟩, ⟨236, true, (134649/1000000)⟩, ⟨478, true, (89879/500000)⟩, ⟨689, true, (64349/250000)⟩, ⟨146, true, (180019/500000)⟩, ⟨259, true, (410211/1000000)⟩, ⟨257, true, (357613/1000000)⟩, ⟨169, false, (399473/1000000)⟩, ⟨37, false, (241463/500000)⟩, ⟨489, true, (16377/125000)⟩, ⟨389, true, (59021/500000)⟩, ⟨356, false, (130973/250000)⟩, ⟨135, false, (875617/1000000)⟩, ⟨134, false, (175157104583/200000000000)⟩, ⟨129, false, (11875646707/25000000000)⟩, ⟨125, false, (103235397599/125000000000)⟩, ⟨124, false, (43807008779/50000000000)⟩, ⟨123, false, (79551898461/125000000000)⟩, ⟨89, false, (871969/1000000)⟩, ⟨69, false, (231474378433/500000000000)⟩, ⟨39, false, (25760979347/31250000000)⟩, ⟨29, false, (18976691241/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12421393281/100000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18130088367/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124383/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (174363945273/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (55268977801/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 24, 26, 27, 28, 29, 36, 38, 39, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 16, [5, 55, 43, 14, 66, 56, 32], ⟨67, true, (28057/250000)⟩⟩, ⟨.polynomial 17, [23, 56, 44, 11, 47, 57, 33], ⟨467, true, (88211/500000)⟩⟩, ⟨.polynomial 20, [60, 52, 59, 54, 26, 53, 37], ⟨567, true, (171823/1000000)⟩⟩, ⟨.polynomial 21, [61, 12, 59, 55, 26, 54, 38], ⟨569, true, (5623/25000)⟩⟩, ⟨.polynomial 23, [74, 44, 32, 3, 19, 53, 42], ⟨678, true, (4337/40000)⟩⟩, ⟨.polynomial 48, [78, 26, 16, 69, 19, 22, 43], ⟨268, true, (117353/1000000)⟩⟩, ⟨.polynomial 57, [73, 69, 10], ⟨59, true, (331351/1000000)⟩⟩, ⟨.polynomial 27, [6, 70, 47], ⟨69, true, (74557/250000)⟩⟩]
def state22 : List Endpoint := [⟨69, true, (74557/250000)⟩, ⟨59, true, (331351/1000000)⟩, ⟨268, true, (117353/1000000)⟩, ⟨678, true, (4337/40000)⟩, ⟨569, true, (5623/25000)⟩, ⟨567, true, (171823/1000000)⟩, ⟨467, true, (88211/500000)⟩, ⟨67, true, (28057/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 49, [72, 0, 44], ⟨689, false, (480741/1000000)⟩⟩, ⟨.polynomial 28, [28, 65, 12], ⟨239, true, (418297/1000000)⟩⟩, ⟨.polynomial 50, [43, 68, 10], ⟨156, false, (120213/200000)⟩⟩, ⟨.polynomial 29, [69, 68, 8], ⟨257, true, (357823/1000000)⟩⟩, ⟨.polynomial 30, [70, 68, 8], ⟨259, true, (10273/25000)⟩⟩, ⟨.polynomial 31, [7, 69, 34], ⟨289, true, (467749/1000000)⟩⟩, ⟨.polynomial 32, [60, 12, 57], ⟨146, true, (181211/500000)⟩⟩, ⟨.polynomial 33, [60, 12, 58], ⟨156, true, (357823/1000000)⟩⟩]
def state23 : List Endpoint := [⟨156, true, (357823/1000000)⟩, ⟨146, true, (181211/500000)⟩, ⟨289, true, (467749/1000000)⟩, ⟨259, true, (10273/25000)⟩, ⟨257, true, (357823/1000000)⟩, ⟨156, false, (120213/200000)⟩, ⟨239, true, (418297/1000000)⟩, ⟨689, false, (480741/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [55, 71, 79, 32, 24, 52], ⟨78, false, (126409/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [56, 72, 80, 33, 86, 7], ⟨379, true, (218043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [57, 73, 81, 34, 11, 5], ⟨579, true, (145507/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [58, 74, 82, 35, 34, 5], ⟨789, true, (461/2000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [46, 69, 19, 38, 33, 73, 40], ⟨468, true, (32391/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [47, 70, 20, 39, 36, 49, 1], ⟨689, true, (257689/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [59, 62, 85, 21, 35, 1, 49], ⟨478, true, (45147/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 18, 87, 22, 96, 35, 85], ⟨236, true, (13487/100000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (13487/100000)⟩, ⟨478, true, (45147/250000)⟩, ⟨689, true, (257689/1000000)⟩, ⟨468, true, (32391/200000)⟩, ⟨789, true, (461/2000)⟩, ⟨579, true, (145507/1000000)⟩, ⟨379, true, (218043/1000000)⟩, ⟨78, false, (126409/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [60, 2, 16, 88, 94, 93], ⟨36, true, (6989/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,4, false⟩, [58, 9, 25, 83, 86, 85], ⟨246, true, (105979/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [59, 10, 26, 84, 88, 33, 32], ⟨368, true, (101307/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [60, 11, 27, 85, 61, 75], ⟨146, false, (123563/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [0, 71, 26, 74, 82, 58, 57], ⟨357, false, (336071/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [18, 72, 26, 74, 88, 29], ⟨127, true, (5111/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [55, 70, 71, 73, 102, 101, 44], ⟨27, true, (149377/1000000)⟩⟩, ⟨.polynomial 35, [26, 71], ⟨89, true, (28331/40000)⟩⟩]
def state25 : List Endpoint := [⟨89, true, (28331/40000)⟩, ⟨27, true, (149377/1000000)⟩, ⟨127, true, (5111/40000)⟩, ⟨357, false, (336071/500000)⟩, ⟨146, false, (123563/200000)⟩, ⟨368, true, (101307/1000000)⟩, ⟨246, true, (105979/1000000)⟩, ⟨36, true, (6989/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨89, true, (28331/40000)⟩, ⟨27, true, (149377/1000000)⟩, ⟨127, true, (5111/40000)⟩, ⟨357, false, (336071/500000)⟩, ⟨368, true, (101307/1000000)⟩, ⟨246, true, (105979/1000000)⟩, ⟨36, true, (6989/62500)⟩, ⟨236, true, (13487/100000)⟩, ⟨478, true, (45147/250000)⟩, ⟨689, true, (257689/1000000)⟩, ⟨468, true, (32391/200000)⟩, ⟨579, true, (145507/1000000)⟩, ⟨379, true, (218043/1000000)⟩, ⟨78, false, (126409/250000)⟩, ⟨146, true, (181211/500000)⟩, ⟨259, true, (10273/25000)⟩, ⟨257, true, (357823/1000000)⟩, ⟨689, false, (480741/1000000)⟩, ⟨69, true, (74557/250000)⟩, ⟨469, true, (62961/250000)⟩, ⟨168, true, (148227/1000000)⟩, ⟨369, true, (23831/125000)⟩, ⟨138, true, (157761/1000000)⟩, ⟨169, false, (399473/1000000)⟩, ⟨37, false, (241463/500000)⟩, ⟨489, true, (16377/125000)⟩, ⟨389, true, (59021/500000)⟩, ⟨356, false, (130973/250000)⟩, ⟨135, false, (875617/1000000)⟩, ⟨134, false, (175157104583/200000000000)⟩, ⟨129, false, (11875646707/25000000000)⟩, ⟨125, false, (103235397599/125000000000)⟩, ⟨124, false, (43807008779/50000000000)⟩, ⟨123, false, (79551898461/125000000000)⟩, ⟨89, false, (871969/1000000)⟩, ⟨69, false, (231474378433/500000000000)⟩, ⟨39, false, (25760979347/31250000000)⟩, ⟨29, false, (18976691241/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12421393281/100000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18130088367/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124383/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (174363945273/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (55268977801/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 20, 23, 24, 33, 34, 35, 38, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 0, [1, 61, 53], ⟨29, true, (335377/1000000)⟩⟩, ⟨.polynomial 37, [67, 63, 11], ⟨48, true, (69591/200000)⟩⟩, ⟨.polynomial 58, [67, 63, 13], ⟨59, true, (331507/1000000)⟩⟩, ⟨.polynomial 39, [10, 58, 50], ⟨237, true, (32087/100000)⟩⟩, ⟨.polynomial 40, [11, 58, 25], ⟨239, true, (209259/500000)⟩⟩, ⟨.polynomial 59, [10, 59, 24], ⟨249, true, (450823/1000000)⟩⟩, ⟨.polynomial 51, [8, 59, 45], ⟨129, true, (12551/40000)⟩⟩, ⟨.polynomial 42, [55, 19, 46], ⟨139, true, (404043/1000000)⟩⟩]
def state26 : List Endpoint := [⟨139, true, (404043/1000000)⟩, ⟨129, true, (12551/40000)⟩, ⟨249, true, (450823/1000000)⟩, ⟨239, true, (209259/500000)⟩, ⟨237, true, (32087/100000)⟩, ⟨59, true, (331507/1000000)⟩, ⟨48, true, (69591/200000)⟩, ⟨29, true, (335377/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 3, [79, 8, 7, 76, 44], ⟨28, true, (999/8000)⟩⟩, ⟨.polynomial 52, [61, 31, 60, 59, 38], ⟨358, true, (19883/200000)⟩⟩, ⟨.polynomial 9, [60, 14, 0, 59, 37], ⟨138, true, (157883/1000000)⟩⟩, ⟨.polynomial 53, [69, 53, 4, 57, 42], ⟨149, true, (125341/1000000)⟩⟩, ⟨.polynomial 54, [74, 52, 30, 32, 29], ⟨16, true, (5837/40000)⟩⟩, ⟨.polynomial 44, [80, 66, 74, 8, 50], ⟨379, true, (109043/500000)⟩⟩, ⟨.polynomial 60, [11, 67, 75, 29, 51], ⟨579, true, (145537/1000000)⟩⟩, ⟨.polynomial 45, [62, 15, 53, 83, 1, 77, 28], ⟨369, true, (190713/1000000)⟩⟩]
def state27 : List Endpoint := [⟨369, true, (190713/1000000)⟩, ⟨579, true, (145537/1000000)⟩, ⟨379, true, (109043/500000)⟩, ⟨16, true, (5837/40000)⟩, ⟨149, true, (125341/1000000)⟩, ⟨138, true, (157883/1000000)⟩, ⟨358, true, (19883/200000)⟩, ⟨28, true, (999/8000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 46, [65, 16, 20, 79, 5, 34, 52], ⟨168, true, (148451/1000000)⟩⟩, ⟨.polynomial 56, [31, 32, 57, 76, 5, 73, 48], ⟨469, true, (253341/1000000)⟩⟩, ⟨.polynomial 15, [68, 73, 61, 25, 66, 74, 21], ⟨126, true, (13187/100000)⟩⟩, ⟨.polynomial 16, [6, 72, 60, 18, 83, 73, 49], ⟨67, true, (28109/250000)⟩⟩, ⟨.polynomial 17, [34, 73, 61, 14, 64, 74, 50], ⟨467, true, (177423/1000000)⟩⟩, ⟨.polynomial 20, [77, 69, 76, 71, 37, 70, 54], ⟨567, true, (171853/1000000)⟩⟩, ⟨.polynomial 21, [78, 14, 76, 72, 37, 71, 55], ⟨569, true, (112533/500000)⟩⟩, ⟨.polynomial 23, [91, 61, 49, 3, 23, 70, 59], ⟨678, true, (4339/40000)⟩⟩]
def state28 : List Endpoint := [⟨678, true, (4339/40000)⟩, ⟨569, true, (112533/500000)⟩, ⟨567, true, (171853/1000000)⟩, ⟨467, true, (177423/1000000)⟩, ⟨67, true, (28109/250000)⟩, ⟨126, true, (13187/100000)⟩, ⟨469, true, (253341/1000000)⟩, ⟨168, true, (148451/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 48, [95, 33, 19, 86, 23, 28, 60], ⟨268, true, (58751/500000)⟩⟩, ⟨.polynomial 57, [90, 86, 10], ⟨59, true, (331537/1000000)⟩⟩, ⟨.polynomial 27, [6, 87, 64], ⟨69, true, (74609/250000)⟩⟩, ⟨.polynomial 49, [89, 0, 61], ⟨689, false, (480533/1000000)⟩⟩, ⟨.polynomial 28, [35, 82, 12], ⟨239, true, (418583/1000000)⟩⟩, ⟨.polynomial 50, [60, 85, 10], ⟨156, false, (300507/500000)⟩⟩, ⟨.polynomial 29, [86, 85, 8], ⟨257, true, (357853/1000000)⟩⟩, ⟨.polynomial 30, [87, 85, 8], ⟨259, true, (205533/500000)⟩⟩]
def state29 : List Endpoint := [⟨259, true, (205533/500000)⟩, ⟨257, true, (357853/1000000)⟩, ⟨156, false, (300507/500000)⟩, ⟨239, true, (418583/1000000)⟩, ⟨689, false, (480533/1000000)⟩, ⟨69, true, (74609/250000)⟩, ⟨59, true, (331537/1000000)⟩, ⟨268, true, (58751/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 31, [7, 86, 41], ⟨289, true, (468191/1000000)⟩⟩, ⟨.polynomial 32, [77, 12, 74], ⟨146, true, (363423/1000000)⟩⟩, ⟨.polynomial 33, [77, 12, 75], ⟨156, true, (357853/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [72, 88, 96, 36, 26, 69], ⟨78, false, (252813/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [73, 89, 97, 37, 103, 7], ⟨379, true, (218099/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [74, 90, 98, 38, 11, 5], ⟨579, true, (36393/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [75, 91, 99, 39, 38, 5], ⟨789, true, (115311/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [63, 86, 19, 45, 37, 90, 47], ⟨468, true, (162379/1000000)⟩⟩]
def state30 : List Endpoint := [⟨468, true, (162379/1000000)⟩, ⟨789, true, (115311/500000)⟩, ⟨579, true, (36393/250000)⟩, ⟨379, true, (218099/1000000)⟩, ⟨78, false, (252813/500000)⟩, ⟨156, true, (357853/1000000)⟩, ⟨146, true, (363423/1000000)⟩, ⟨289, true, (468191/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨468, true, (162379/1000000)⟩, ⟨789, true, (115311/500000)⟩, ⟨579, true, (36393/250000)⟩, ⟨379, true, (218099/1000000)⟩, ⟨78, false, (252813/500000)⟩, ⟨156, true, (357853/1000000)⟩, ⟨146, true, (363423/1000000)⟩, ⟨259, true, (205533/500000)⟩, ⟨257, true, (357853/1000000)⟩, ⟨156, false, (300507/500000)⟩, ⟨689, false, (480533/1000000)⟩, ⟨69, true, (74609/250000)⟩, ⟨678, true, (4339/40000)⟩, ⟨567, true, (171853/1000000)⟩, ⟨467, true, (177423/1000000)⟩, ⟨67, true, (28109/250000)⟩, ⟨126, true, (13187/100000)⟩, ⟨469, true, (253341/1000000)⟩, ⟨168, true, (148451/1000000)⟩, ⟨369, true, (190713/1000000)⟩, ⟨138, true, (157883/1000000)⟩, ⟨358, true, (19883/200000)⟩, ⟨237, true, (32087/100000)⟩, ⟨48, true, (69591/200000)⟩, ⟨29, true, (335377/1000000)⟩, ⟨89, true, (28331/40000)⟩, ⟨36, true, (6989/62500)⟩, ⟨169, false, (399473/1000000)⟩, ⟨37, false, (241463/500000)⟩, ⟨489, true, (16377/125000)⟩, ⟨389, true, (59021/500000)⟩, ⟨356, false, (130973/250000)⟩, ⟨135, false, (875617/1000000)⟩, ⟨134, false, (175157104583/200000000000)⟩, ⟨129, false, (11875646707/25000000000)⟩, ⟨125, false, (103235397599/125000000000)⟩, ⟨124, false, (43807008779/50000000000)⟩, ⟨123, false, (79551898461/125000000000)⟩, ⟨89, false, (871969/1000000)⟩, ⟨69, false, (231474378433/500000000000)⟩, ⟨39, false, (25760979347/31250000000)⟩, ⟨29, false, (18976691241/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12421393281/100000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18130088367/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124383/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (174363945273/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (55268977801/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 16, 18, 19, 20, 21, 22, 23, 24, 29, 30, 36, 38, 39, 40, 46, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [28, 51, 15, 26, 25, 30, 1], ⟨689, true, (10311/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [40, 43, 66, 16, 24, 1, 30], ⟨478, true, (5653/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 14, 68, 17, 77, 24, 66], ⟨236, true, (2108/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [41, 2, 14, 69, 75, 74], ⟨36, true, (2237/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,4, false⟩, [39, 9, 20, 64, 67, 66], ⟨246, true, (10599/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [40, 10, 21, 65, 69, 26, 25], ⟨368, true, (10133/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [41, 11, 22, 66, 42, 56], ⟨146, false, (617753/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [0, 52, 21, 55, 63, 39, 38], ⟨357, false, (672121/1000000)⟩⟩]
def state31 : List Endpoint := [⟨357, false, (672121/1000000)⟩, ⟨146, false, (617753/1000000)⟩, ⟨368, true, (10133/100000)⟩, ⟨246, true, (10599/100000)⟩, ⟨36, true, (2237/20000)⟩, ⟨236, true, (2108/15625)⟩, ⟨478, true, (5653/31250)⟩, ⟨689, true, (10311/40000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [17, 53, 21, 55, 69, 24], ⟨127, true, (127793/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [36, 51, 52, 54, 83, 82, 33], ⟨27, true, (74713/500000)⟩⟩, ⟨.polynomial 35, [22, 52], ⟨89, true, (28333/40000)⟩⟩, ⟨.polynomial 0, [1, 76, 68], ⟨29, true, (167713/500000)⟩⟩, ⟨.polynomial 37, [82, 78, 12], ⟨48, true, (348379/1000000)⟩⟩, ⟨.polynomial 58, [82, 78, 15], ⟨59, true, (82893/250000)⟩⟩, ⟨.polynomial 39, [11, 73, 65], ⟨237, true, (20057/62500)⟩⟩, ⟨.polynomial 40, [12, 73, 34], ⟨239, true, (3349/8000)⟩⟩]
def state32 : List Endpoint := [⟨239, true, (3349/8000)⟩, ⟨237, true, (20057/62500)⟩, ⟨59, true, (82893/250000)⟩, ⟨48, true, (348379/1000000)⟩, ⟨29, true, (167713/500000)⟩, ⟨89, true, (28333/40000)⟩, ⟨27, true, (74713/500000)⟩, ⟨127, true, (127793/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 59, [11, 74, 33], ⟨249, true, (452331/1000000)⟩⟩, ⟨.polynomial 51, [8, 74, 60], ⟨129, true, (313793/1000000)⟩⟩, ⟨.polynomial 42, [70, 21, 61], ⟨139, true, (404099/1000000)⟩⟩, ⟨.polynomial 3, [94, 8, 7, 91, 59], ⟨28, true, (124887/1000000)⟩⟩, ⟨.polynomial 52, [76, 40, 75, 74, 53], ⟨358, true, (12429/125000)⟩⟩, ⟨.polynomial 9, [75, 15, 0, 74, 52], ⟨138, true, (78959/500000)⟩⟩, ⟨.polynomial 53, [84, 68, 4, 72, 57], ⟨149, true, (125343/1000000)⟩⟩, ⟨.polynomial 54, [89, 67, 34, 41, 33], ⟨16, true, (9137/62500)⟩⟩]
def state33 : List Endpoint := [⟨16, true, (9137/62500)⟩, ⟨149, true, (125343/1000000)⟩, ⟨138, true, (78959/500000)⟩, ⟨358, true, (12429/125000)⟩, ⟨28, true, (124887/1000000)⟩, ⟨139, true, (404099/1000000)⟩, ⟨129, true, (313793/1000000)⟩, ⟨249, true, (452331/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [95, 81, 89, 8, 65], ⟨379, true, (218107/1000000)⟩⟩, ⟨.polynomial 60, [11, 82, 90, 32, 66], ⟨579, true, (145579/1000000)⟩⟩, ⟨.polynomial 45, [77, 15, 68, 98, 1, 92, 30], ⟨369, true, (19073/100000)⟩⟩, ⟨.polynomial 46, [80, 16, 21, 94, 5, 38, 67], ⟨168, true, (4641/31250)⟩⟩, ⟨.polynomial 56, [34, 35, 72, 91, 5, 88, 63], ⟨469, true, (15869/62500)⟩⟩, ⟨.polynomial 15, [83, 88, 76, 26, 81, 89, 21], ⟨126, true, (3297/25000)⟩⟩, ⟨.polynomial 16, [6, 87, 75, 18, 98, 88, 64], ⟨67, true, (56249/500000)⟩⟩, ⟨.polynomial 17, [37, 88, 76, 14, 79, 89, 65], ⟨467, true, (88957/500000)⟩⟩]
def state34 : List Endpoint := [⟨467, true, (88957/500000)⟩, ⟨67, true, (56249/500000)⟩, ⟨126, true, (3297/25000)⟩, ⟨469, true, (15869/62500)⟩, ⟨168, true, (4641/31250)⟩, ⟨369, true, (19073/100000)⟩, ⟨579, true, (145579/1000000)⟩, ⟨379, true, (218107/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨467, true, (88957/500000)⟩, ⟨67, true, (56249/500000)⟩, ⟨126, true, (3297/25000)⟩, ⟨469, true, (15869/62500)⟩, ⟨168, true, (4641/31250)⟩, ⟨369, true, (19073/100000)⟩, ⟨579, true, (145579/1000000)⟩, ⟨138, true, (78959/500000)⟩, ⟨358, true, (12429/125000)⟩, ⟨28, true, (124887/1000000)⟩, ⟨139, true, (404099/1000000)⟩, ⟨239, true, (3349/8000)⟩, ⟨237, true, (20057/62500)⟩, ⟨48, true, (348379/1000000)⟩, ⟨29, true, (167713/500000)⟩, ⟨89, true, (28333/40000)⟩, ⟨27, true, (74713/500000)⟩, ⟨368, true, (10133/100000)⟩, ⟨246, true, (10599/100000)⟩, ⟨36, true, (2237/20000)⟩, ⟨478, true, (5653/31250)⟩, ⟨689, true, (10311/40000)⟩, ⟨259, true, (205533/500000)⟩, ⟨257, true, (357853/1000000)⟩, ⟨169, false, (399473/1000000)⟩, ⟨37, false, (241463/500000)⟩, ⟨489, true, (16377/125000)⟩, ⟨389, true, (59021/500000)⟩, ⟨356, false, (130973/250000)⟩, ⟨135, false, (875617/1000000)⟩, ⟨134, false, (175157104583/200000000000)⟩, ⟨129, false, (11875646707/25000000000)⟩, ⟨125, false, (103235397599/125000000000)⟩, ⟨124, false, (43807008779/50000000000)⟩, ⟨123, false, (79551898461/125000000000)⟩, ⟨89, false, (871969/1000000)⟩, ⟨69, false, (231474378433/500000000000)⟩, ⟨39, false, (25760979347/31250000000)⟩, ⟨29, false, (18976691241/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12421393281/100000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18130088367/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124383/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (174363945273/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (55268977801/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 16, 17, 19, 20, 21, 22, 26, 27, 28, 30, 31, 39, 40, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 20, [57, 49, 56, 51, 23, 50, 34], ⟨567, true, (85929/500000)⟩⟩, ⟨.polynomial 21, [58, 11, 56, 52, 23, 51, 35], ⟨569, true, (45019/200000)⟩⟩, ⟨.polynomial 23, [71, 41, 29, 3, 17, 50, 39], ⟨678, true, (108489/1000000)⟩⟩, ⟨.polynomial 48, [75, 24, 14, 66, 17, 20, 40], ⟨268, true, (117539/1000000)⟩⟩, ⟨.polynomial 57, [70, 66, 10], ⟨59, true, (331579/1000000)⟩⟩, ⟨.polynomial 27, [6, 67, 44], ⟨69, true, (149249/500000)⟩⟩, ⟨.polynomial 49, [69, 0, 41], ⟨689, false, (480471/1000000)⟩⟩, ⟨.polynomial 50, [39, 64, 9], ⟨156, false, (150251/250000)⟩⟩]
def state35 : List Endpoint := [⟨156, false, (150251/250000)⟩, ⟨689, false, (480471/1000000)⟩, ⟨69, true, (149249/500000)⟩, ⟨59, true, (331579/1000000)⟩, ⟨268, true, (117539/1000000)⟩, ⟨678, true, (108489/1000000)⟩, ⟨569, true, (45019/200000)⟩, ⟨567, true, (85929/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 29, [65, 64, 7], ⟨257, true, (178929/500000)⟩⟩, ⟨.polynomial 30, [66, 64, 7], ⟨259, true, (82219/200000)⟩⟩, ⟨.polynomial 31, [6, 65, 31], ⟨289, true, (234157/500000)⟩⟩, ⟨.polynomial 32, [56, 11, 53], ⟨146, true, (181957/500000)⟩⟩, ⟨.polynomial 33, [56, 11, 54], ⟨156, true, (178929/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [51, 67, 75, 29, 22, 48], ⟨78, false, (63203/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [52, 68, 76, 30, 9, 4], ⟨579, true, (72793/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [53, 69, 77, 31, 30, 4], ⟨789, true, (3604/15625)⟩⟩]
def state36 : List Endpoint := [⟨789, true, (3604/15625)⟩, ⟨579, true, (72793/500000)⟩, ⟨78, false, (63203/125000)⟩, ⟨156, true, (178929/500000)⟩, ⟨146, true, (181957/500000)⟩, ⟨289, true, (234157/500000)⟩, ⟨259, true, (82219/200000)⟩, ⟨257, true, (178929/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [41, 64, 17, 35, 29, 68, 36], ⟨468, true, (162537/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [42, 65, 18, 36, 32, 44, 1], ⟨689, true, (128899/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [54, 57, 80, 19, 31, 1, 44], ⟨478, true, (181013/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 16, 82, 20, 91, 31, 80], ⟨236, true, (3373/25000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [55, 2, 14, 83, 89, 88], ⟨36, true, (55929/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [54, 9, 23, 39, 11, 67, 64], ⟨569, true, (56281/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,4, false⟩, [54, 9, 24, 79, 82, 81], ⟨246, true, (13249/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [55, 10, 25, 80, 84, 31, 30], ⟨368, true, (101337/1000000)⟩⟩]
def state37 : List Endpoint := [⟨368, true, (101337/1000000)⟩, ⟨246, true, (13249/125000)⟩, ⟨569, true, (56281/250000)⟩, ⟨36, true, (55929/500000)⟩, ⟨236, true, (3373/25000)⟩, ⟨478, true, (181013/1000000)⟩, ⟨689, true, (128899/500000)⟩, ⟨468, true, (162537/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [56, 11, 26, 81, 57, 71], ⟨146, false, (617741/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [0, 67, 25, 70, 78, 54, 53], ⟨357, false, (672117/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [18, 68, 25, 70, 84, 28], ⟨127, true, (127797/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [51, 66, 67, 69, 98, 97, 41], ⟨27, true, (74719/500000)⟩⟩, ⟨.polynomial 35, [25, 67], ⟨89, true, (708339/1000000)⟩⟩, ⟨.polynomial 0, [1, 91, 83], ⟨29, true, (167719/500000)⟩⟩, ⟨.polynomial 37, [97, 93, 13], ⟨48, true, (348537/1000000)⟩⟩, ⟨.polynomial 58, [97, 93, 16], ⟨59, true, (165793/500000)⟩⟩]
def state38 : List Endpoint := [⟨59, true, (165793/500000)⟩, ⟨48, true, (348537/1000000)⟩, ⟨29, true, (167719/500000)⟩, ⟨89, true, (708339/1000000)⟩, ⟨27, true, (74719/500000)⟩, ⟨127, true, (127797/1000000)⟩, ⟨357, false, (672117/1000000)⟩, ⟨146, false, (617741/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨59, true, (165793/500000)⟩, ⟨48, true, (348537/1000000)⟩, ⟨29, true, (167719/500000)⟩, ⟨89, true, (708339/1000000)⟩, ⟨27, true, (74719/500000)⟩, ⟨127, true, (127797/1000000)⟩, ⟨357, false, (672117/1000000)⟩, ⟨368, true, (101337/1000000)⟩, ⟨246, true, (13249/125000)⟩, ⟨569, true, (56281/250000)⟩, ⟨36, true, (55929/500000)⟩, ⟨236, true, (3373/25000)⟩, ⟨478, true, (181013/1000000)⟩, ⟨689, true, (128899/500000)⟩, ⟨78, false, (63203/125000)⟩, ⟨146, true, (181957/500000)⟩, ⟨257, true, (178929/500000)⟩, ⟨689, false, (480471/1000000)⟩, ⟨69, true, (149249/500000)⟩, ⟨469, true, (15869/62500)⟩, ⟨168, true, (4641/31250)⟩, ⟨369, true, (19073/100000)⟩, ⟨138, true, (78959/500000)⟩, ⟨169, false, (399473/1000000)⟩, ⟨37, false, (241463/500000)⟩, ⟨489, true, (16377/125000)⟩, ⟨389, true, (59021/500000)⟩, ⟨356, false, (130973/250000)⟩, ⟨134, false, (175157104583/200000000000)⟩, ⟨129, false, (11875646707/25000000000)⟩, ⟨125, false, (103235397599/125000000000)⟩, ⟨124, false, (43807008779/50000000000)⟩, ⟨123, false, (79551898461/125000000000)⟩, ⟨89, false, (871969/1000000)⟩, ⟨69, false, (231474378433/500000000000)⟩, ⟨39, false, (25760979347/31250000000)⟩, ⟨29, false, (18976691241/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12421393281/100000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18130088367/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124383/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (174363945273/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (55268977801/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 18, 20, 23, 25, 26, 35, 36, 37, 39, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 39, [11, 54, 46], ⟨237, true, (8023/25000)⟩⟩, ⟨.polynomial 40, [12, 54, 22], ⟨239, true, (8373/20000)⟩⟩, ⟨.polynomial 59, [10, 55, 21], ⟨249, true, (14153/31250)⟩⟩, ⟨.polynomial 41, [58, 56, 12], ⟨259, true, (102781/250000)⟩⟩, ⟨.polynomial 51, [9, 56, 42], ⟨129, true, (313797/1000000)⟩⟩, ⟨.polynomial 3, [75, 8, 7, 72, 40], ⟨28, true, (124891/1000000)⟩⟩, ⟨.polynomial 52, [57, 28, 56, 55, 34], ⟨358, true, (99437/1000000)⟩⟩, ⟨.polynomial 9, [56, 14, 0, 55, 34], ⟨138, true, (19741/125000)⟩⟩]
def state39 : List Endpoint := [⟨138, true, (19741/125000)⟩, ⟨358, true, (99437/1000000)⟩, ⟨28, true, (124891/1000000)⟩, ⟨129, true, (313797/1000000)⟩, ⟨259, true, (102781/250000)⟩, ⟨249, true, (14153/31250)⟩, ⟨239, true, (8373/20000)⟩, ⟨237, true, (8023/25000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 53, [65, 49, 3, 53, 38], ⟨149, true, (3917/31250)⟩⟩, ⟨.polynomial 54, [70, 48, 27, 29, 26], ⟨16, true, (36567/250000)⟩⟩, ⟨.polynomial 44, [76, 62, 70, 8, 46], ⟨379, true, (3408/15625)⟩⟩, ⟨.polynomial 60, [11, 63, 71, 7, 47], ⟨579, true, (145593/1000000)⟩⟩, ⟨.polynomial 45, [58, 15, 49, 79, 1, 73, 26], ⟨369, true, (95367/500000)⟩⟩, ⟨.polynomial 46, [61, 16, 20, 75, 5, 31, 48], ⟨168, true, (14853/100000)⟩⟩, ⟨.polynomial 56, [29, 10, 53, 72, 5, 69, 44], ⟨469, true, (127087/500000)⟩⟩, ⟨.polynomial 15, [64, 69, 57, 26, 62, 70, 21], ⟨126, true, (65941/500000)⟩⟩]
def state40 : List Endpoint := [⟨126, true, (65941/500000)⟩, ⟨469, true, (127087/500000)⟩, ⟨168, true, (14853/100000)⟩, ⟨369, true, (95367/500000)⟩, ⟨579, true, (145593/1000000)⟩, ⟨379, true, (3408/15625)⟩, ⟨16, true, (36567/250000)⟩, ⟨149, true, (3917/31250)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 16, [6, 68, 56, 18, 79, 69, 45], ⟨67, true, (22503/200000)⟩⟩, ⟨.polynomial 17, [32, 69, 57, 14, 60, 70, 46], ⟨467, true, (178121/1000000)⟩⟩, ⟨.polynomial 20, [73, 65, 72, 67, 34, 66, 50], ⟨567, true, (171859/1000000)⟩⟩, ⟨.polynomial 23, [86, 56, 45, 2, 22, 65, 54], ⟨678, true, (108493/1000000)⟩⟩, ⟨.polynomial 48, [90, 33, 18, 81, 22, 27, 55], ⟨268, true, (117549/1000000)⟩⟩, ⟨.polynomial 57, [85, 81, 9], ⟨59, true, (331593/1000000)⟩⟩, ⟨.polynomial 27, [5, 82, 59], ⟨69, true, (59703/200000)⟩⟩, ⟨.polynomial 49, [84, 0, 56], ⟨689, false, (240227/500000)⟩⟩]
def state41 : List Endpoint := [⟨689, false, (240227/500000)⟩, ⟨69, true, (59703/200000)⟩, ⟨59, true, (331593/1000000)⟩, ⟨268, true, (117549/1000000)⟩, ⟨678, true, (108493/1000000)⟩, ⟨567, true, (171859/1000000)⟩, ⟨467, true, (178121/1000000)⟩, ⟨67, true, (22503/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 28, [35, 77, 11], ⟨239, true, (209327/500000)⟩⟩, ⟨.polynomial 61, [33, 78, 10], ⟨249, true, (226583/500000)⟩⟩, ⟨.polynomial 50, [56, 81, 10], ⟨156, false, (300501/500000)⟩⟩, ⟨.polynomial 31, [6, 80, 40], ⟨289, true, (468347/1000000)⟩⟩, ⟨.polynomial 32, [71, 10, 68], ⟨146, true, (364121/1000000)⟩⟩, ⟨.polynomial 33, [71, 10, 69], ⟨156, true, (357859/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [66, 82, 90, 34, 24, 63], ⟨78, false, (505623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [67, 83, 91, 35, 97, 6], ⟨379, true, (218113/1000000)⟩⟩]
def state42 : List Endpoint := [⟨379, true, (218113/1000000)⟩, ⟨78, false, (505623/1000000)⟩, ⟨156, true, (357859/1000000)⟩, ⟨146, true, (364121/1000000)⟩, ⟨289, true, (468347/1000000)⟩, ⟨156, false, (300501/500000)⟩, ⟨249, true, (226583/500000)⟩, ⟨239, true, (209327/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [68, 84, 92, 36, 10, 28], ⟨579, true, (72797/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [69, 85, 93, 37, 36, 5], ⟨789, true, (46133/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [58, 80, 17, 44, 35, 84, 46], ⟨468, true, (40649/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [59, 81, 18, 45, 38, 61, 1], ⟨689, true, (51561/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [70, 73, 96, 19, 37, 1, 61], ⟨478, true, (2829/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 17, 98, 20, 107, 36, 96], ⟨236, true, (134921/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [71, 2, 15, 99, 105, 104], ⟨36, true, (5593/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [70, 10, 23, 47, 35, 83, 80], ⟨569, true, (225211/1000000)⟩⟩]
def state43 : List Endpoint := [⟨569, true, (225211/1000000)⟩, ⟨36, true, (5593/50000)⟩, ⟨236, true, (134921/1000000)⟩, ⟨478, true, (2829/15625)⟩, ⟨689, true, (51561/200000)⟩, ⟨468, true, (40649/250000)⟩, ⟨789, true, (46133/200000)⟩, ⟨579, true, (72797/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨569, true, (225211/1000000)⟩, ⟨36, true, (5593/50000)⟩, ⟨236, true, (134921/1000000)⟩, ⟨478, true, (2829/15625)⟩, ⟨689, true, (51561/200000)⟩, ⟨468, true, (40649/250000)⟩, ⟨579, true, (72797/500000)⟩, ⟨379, true, (218113/1000000)⟩, ⟨78, false, (505623/1000000)⟩, ⟨156, true, (357859/1000000)⟩, ⟨146, true, (364121/1000000)⟩, ⟨156, false, (300501/500000)⟩, ⟨249, true, (226583/500000)⟩, ⟨689, false, (240227/500000)⟩, ⟨69, true, (59703/200000)⟩, ⟨678, true, (108493/1000000)⟩, ⟨567, true, (171859/1000000)⟩, ⟨126, true, (65941/500000)⟩, ⟨168, true, (14853/100000)⟩, ⟨369, true, (95367/500000)⟩, ⟨149, true, (3917/31250)⟩, ⟨138, true, (19741/125000)⟩, ⟨358, true, (99437/1000000)⟩, ⟨29, true, (167719/500000)⟩, ⟨246, true, (13249/125000)⟩, ⟨169, false, (399473/1000000)⟩, ⟨37, false, (241463/500000)⟩, ⟨489, true, (16377/125000)⟩, ⟨389, true, (59021/500000)⟩, ⟨356, false, (130973/250000)⟩, ⟨134, false, (175157104583/200000000000)⟩, ⟨129, false, (11875646707/25000000000)⟩, ⟨125, false, (103235397599/125000000000)⟩, ⟨124, false, (43807008779/50000000000)⟩, ⟨89, false, (871969/1000000)⟩, ⟨69, false, (231474378433/500000000000)⟩, ⟨39, false, (25760979347/31250000000)⟩, ⟨29, false, (18976691241/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (18130088367/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124383/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (174363945273/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (55268977801/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16, 17, 20, 21, 24, 26, 27, 31, 32, 33, 42, 48, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [32, 9, 17, 54, 57, 22, 21], ⟨368, true, (101339/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [12, 42, 17, 44, 56, 18], ⟨127, true, (63899/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [27, 40, 41, 43, 69, 68, 25], ⟨27, true, (149441/1000000)⟩⟩, ⟨.polynomial 35, [18, 41], ⟨89, true, (708343/1000000)⟩⟩, ⟨.polynomial 0, [1, 62, 55], ⟨29, true, (335441/1000000)⟩⟩, ⟨.polynomial 37, [68, 64, 10], ⟨48, true, (87149/250000)⟩⟩, ⟨.polynomial 58, [68, 64, 12], ⟨59, true, (165797/500000)⟩⟩, ⟨.polynomial 38, [9, 24, 54], ⟨123, true, (359803/1000000)⟩⟩]
def state44 : List Endpoint := [⟨123, true, (359803/1000000)⟩, ⟨59, true, (165797/500000)⟩, ⟨48, true, (87149/250000)⟩, ⟨29, true, (335441/1000000)⟩, ⟨89, true, (708343/1000000)⟩, ⟨27, true, (149441/1000000)⟩, ⟨127, true, (63899/500000)⟩, ⟨368, true, (101339/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 39, [10, 61, 54], ⟨237, true, (320921/1000000)⟩⟩, ⟨.polynomial 40, [11, 61, 28], ⟨239, true, (83731/200000)⟩⟩, ⟨.polynomial 41, [64, 62, 10], ⟨259, true, (411211/1000000)⟩⟩, ⟨.polynomial 51, [9, 62, 50], ⟨129, true, (156899/500000)⟩⟩, ⟨.polynomial 52, [62, 33, 61, 60, 42], ⟨358, true, (99439/1000000)⟩⟩, ⟨.polynomial 9, [61, 12, 0, 60, 42], ⟨138, true, (157931/1000000)⟩⟩, ⟨.polynomial 54, [73, 54, 28, 32, 27], ⟨16, true, (146289/1000000)⟩⟩, ⟨.polynomial 60, [8, 66, 73, 4, 52], ⟨579, true, (36403/250000)⟩⟩]
def state45 : List Endpoint := [⟨579, true, (36403/250000)⟩, ⟨16, true, (146289/1000000)⟩, ⟨138, true, (157931/1000000)⟩, ⟨358, true, (99439/1000000)⟩, ⟨129, true, (156899/500000)⟩, ⟨259, true, (411211/1000000)⟩, ⟨239, true, (83731/200000)⟩, ⟨237, true, (320921/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 46, [63, 12, 15, 76, 2, 30, 52], ⟨168, true, (29707/200000)⟩⟩, ⟨.polynomial 56, [27, 6, 57, 73, 37, 71, 49], ⟨469, true, (50863/200000)⟩⟩, ⟨.polynomial 16, [3, 69, 59, 13, 79, 70, 49], ⟨67, true, (112519/1000000)⟩⟩, ⟨.polynomial 17, [29, 70, 60, 31, 63, 71, 50], ⟨467, true, (89107/500000)⟩⟩, ⟨.polynomial 23, [85, 58, 48, 1, 16, 66, 56], ⟨678, true, (54247/500000)⟩⟩, ⟨.polynomial 48, [89, 25, 11, 80, 16, 20, 57], ⟨268, true, (117551/1000000)⟩⟩, ⟨.polynomial 57, [84, 80, 6], ⟨59, true, (82903/250000)⟩⟩, ⟨.polynomial 27, [4, 81, 61], ⟨69, true, (298519/1000000)⟩⟩]
def state46 : List Endpoint := [⟨69, true, (298519/1000000)⟩, ⟨59, true, (82903/250000)⟩, ⟨268, true, (117551/1000000)⟩, ⟨678, true, (54247/500000)⟩, ⟨467, true, (89107/500000)⟩, ⟨67, true, (112519/1000000)⟩, ⟨469, true, (50863/200000)⟩, ⟨168, true, (29707/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨69, true, (298519/1000000)⟩, ⟨59, true, (82903/250000)⟩, ⟨268, true, (117551/1000000)⟩, ⟨678, true, (54247/500000)⟩, ⟨467, true, (89107/500000)⟩, ⟨67, true, (112519/1000000)⟩, ⟨469, true, (50863/200000)⟩, ⟨168, true, (29707/200000)⟩, ⟨129, true, (156899/500000)⟩, ⟨259, true, (411211/1000000)⟩, ⟨237, true, (320921/1000000)⟩, ⟨123, true, (359803/1000000)⟩, ⟨48, true, (87149/250000)⟩, ⟨29, true, (335441/1000000)⟩, ⟨89, true, (708343/1000000)⟩, ⟨27, true, (149441/1000000)⟩, ⟨36, true, (5593/50000)⟩, ⟨236, true, (134921/1000000)⟩, ⟨478, true, (2829/15625)⟩, ⟨689, true, (51561/200000)⟩, ⟨379, true, (218113/1000000)⟩, ⟨78, false, (505623/1000000)⟩, ⟨126, true, (65941/500000)⟩, ⟨246, true, (13249/125000)⟩, ⟨37, false, (241463/500000)⟩, ⟨489, true, (16377/125000)⟩, ⟨389, true, (59021/500000)⟩, ⟨356, false, (130973/250000)⟩, ⟨129, false, (11875646707/25000000000)⟩, ⟨124, false, (43807008779/50000000000)⟩, ⟨89, false, (871969/1000000)⟩, ⟨69, false, (231474378433/500000000000)⟩, ⟨39, false, (25760979347/31250000000)⟩, ⟨29, false, (18976691241/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (55268977801/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 15, 16, 18, 19, 20, 21, 25, 26, 27, 28, 31, 32, 41, 48, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 73, 75, 76, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 92] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 49, [49, 0, 30], ⟨689, false, (9609/20000)⟩⟩, ⟨.polynomial 61, [24, 45, 7], ⟨249, true, (453307/1000000)⟩⟩, ⟨.polynomial 31, [4, 46, 21], ⟨289, true, (117089/250000)⟩⟩, ⟨.polynomial 32, [41, 7, 39], ⟨146, true, (182107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [37, 47, 52, 19, 5, 13], ⟨579, true, (29123/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [38, 48, 53, 20, 19, 2], ⟨789, true, (57667/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [30, 46, 11, 22, 18, 48, 24], ⟨468, true, (81309/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [31, 47, 12, 23, 21, 33, 1], ⟨689, true, (257807/1000000)⟩⟩]
def state47 : List Endpoint := [⟨689, true, (257807/1000000)⟩, ⟨468, true, (81309/500000)⟩, ⟨789, true, (57667/250000)⟩, ⟨579, true, (29123/200000)⟩, ⟨146, true, (182107/500000)⟩, ⟨289, true, (117089/250000)⟩, ⟨249, true, (453307/1000000)⟩, ⟨689, false, (9609/20000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [39, 42, 56, 13, 20, 1, 33], ⟨478, true, (181073/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [39, 1, 9, 58, 63, 62], ⟨36, true, (111861/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [39, 6, 32, 33, 19, 49, 47], ⟨569, true, (225281/1000000)⟩⟩, ⟨.polynomial 35, [14, 45], ⟨89, true, (88543/125000)⟩⟩, ⟨.polynomial 37, [64, 61, 5], ⟨48, true, (174309/500000)⟩⟩, ⟨.polynomial 58, [64, 61, 8], ⟨59, true, (66323/200000)⟩⟩, ⟨.polynomial 41, [59, 58, 3], ⟨259, true, (411281/1000000)⟩⟩, ⟨.polynomial 54, [64, 50, 15, 22, 14], ⟨16, true, (29259/200000)⟩⟩]
def state48 : List Endpoint := [⟨16, true, (29259/200000)⟩, ⟨259, true, (411281/1000000)⟩, ⟨59, true, (66323/200000)⟩, ⟨48, true, (174309/500000)⟩, ⟨89, true, (88543/125000)⟩, ⟨569, true, (225281/1000000)⟩, ⟨36, true, (111861/1000000)⟩, ⟨478, true, (181073/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 60, [2, 59, 64, 1, 49], ⟨579, true, (145629/1000000)⟩⟩, ⟨.polynomial 45, [57, 5, 51, 71, 37, 66, 38], ⟨369, true, (11921/62500)⟩⟩, ⟨.polynomial 16, [2, 61, 54, 31, 68, 62, 46], ⟨67, true, (112521/1000000)⟩⟩, ⟨.polynomial 17, [15, 62, 55, 17, 57, 63, 47], ⟨467, true, (8913/50000)⟩⟩, ⟨.polynomial 23, [74, 54, 46, 1, 8, 60, 52], ⟨678, true, (21699/200000)⟩⟩, ⟨.polynomial 57, [72, 69, 4], ⟨59, true, (331629/1000000)⟩⟩, ⟨.polynomial 27, [3, 70, 56], ⟨69, true, (298521/1000000)⟩⟩, ⟨.polynomial 28, [40, 67, 5], ⟨239, true, (418657/1000000)⟩⟩]
def state49 : List Endpoint := [⟨239, true, (418657/1000000)⟩, ⟨69, true, (298521/1000000)⟩, ⟨59, true, (331629/1000000)⟩, ⟨678, true, (21699/200000)⟩, ⟨467, true, (8913/50000)⟩, ⟨67, true, (112521/1000000)⟩, ⟨369, true, (11921/62500)⟩, ⟨579, true, (145629/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨239, true, (418657/1000000)⟩, ⟨69, true, (298521/1000000)⟩, ⟨59, true, (331629/1000000)⟩, ⟨678, true, (21699/200000)⟩, ⟨467, true, (8913/50000)⟩, ⟨67, true, (112521/1000000)⟩, ⟨259, true, (411281/1000000)⟩, ⟨48, true, (174309/500000)⟩, ⟨36, true, (111861/1000000)⟩, ⟨478, true, (181073/1000000)⟩, ⟨129, true, (156899/500000)⟩, ⟨237, true, (320921/1000000)⟩, ⟨123, true, (359803/1000000)⟩, ⟨29, true, (335441/1000000)⟩, ⟨27, true, (149441/1000000)⟩, ⟨126, true, (65941/500000)⟩, ⟨246, true, (13249/125000)⟩, ⟨37, false, (241463/500000)⟩, ⟨356, false, (130973/250000)⟩, ⟨124, false, (43807008779/50000000000)⟩, ⟨29, false, (18976691241/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 9, 11, 14, 15, 32, 34, 35, 37, 39, 46, 47, 48, 51, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 32, [25, 4, 23], ⟨146, true, (18213/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [21, 31, 36, 15, 3, 7], ⟨579, true, (4551/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [19, 29, 7, 10, 9, 31, 11], ⟨468, true, (81313/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [22, 2, 18, 19, 9, 29, 27], ⟨569, true, (225327/1000000)⟩⟩, ⟨.polynomial 35, [7, 25], ⟨89, true, (141669/200000)⟩⟩, ⟨.polynomial 37, [43, 41, 2], ⟨48, true, (174313/500000)⟩⟩, ⟨.polynomial 58, [43, 41, 4], ⟨59, true, (20727/62500)⟩⟩, ⟨.polynomial 41, [39, 38, 3], ⟨259, true, (411327/1000000)⟩⟩]
def state50 : List Endpoint := [⟨259, true, (411327/1000000)⟩, ⟨59, true, (20727/62500)⟩, ⟨48, true, (174313/500000)⟩, ⟨89, true, (141669/200000)⟩, ⟨569, true, (225327/1000000)⟩, ⟨468, true, (81313/500000)⟩, ⟨579, true, (4551/31250)⟩, ⟨146, true, (18213/50000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 60, [1, 38, 43, 0, 28], ⟨579, true, (72821/500000)⟩⟩, ⟨.polynomial 57, [46, 44, 0], ⟨59, true, (165821/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,9, false⟩, [30, 40, 45, 24, 0, 2], ⟨579, true, (36411/250000)⟩⟩]
def state51 : List Endpoint := [⟨579, true, (36411/250000)⟩, ⟨59, true, (165821/500000)⟩, ⟨579, true, (72821/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-335441/1000000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-174313/500000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-141669/200000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-418657/1000000),[])]
def factor7 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-359803/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-411327/1000000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor10 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-156899/500000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-320921/1000000),[])]
def factor15 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-36411/250000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-298521/1000000),[])]
def factor23 : Polynomial := [(1,[5]),(-1,[3])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation32
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (323761/250000)
end CoordinateRelation32
def factor32 : Polynomial := [((130973/250000),[4, 13]), ((48197/62500),[2, 13]), ((-130973/250000),[12]), ((-48197/62500),[2]), ((-323761/250000),[6, 13]), ((323761/250000),[6]), ((323761/250000),[7, 12]), ((-323761/250000),[4, 7])]
def factor33 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (335441/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((335441/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (174313/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((174313/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (141669/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((141669/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (418657/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((418657/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (359803/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((359803/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (411327/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((411327/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (156899/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((156899/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (320921/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((320921/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (36411/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((36411/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (298521/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((298521/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (130973/250000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((130973/250000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]

def terminalBox : Box := [((31221/200000),(402673/1000000)), ((136551/500000),(56249/125000)), ((183663/250000),(867231/1000000)), ((511763/1000000),(6849/8000)), ((91787/125000),(867231/1000000)), ((25267/40000),(6849/8000)), ((201109/500000),(25401/50000)), ((241209/1000000),(360257/1000000)), ((39439/200000),(181513/500000)), ((514927/1000000),(95523/125000)), ((444559/500000),1), ((31221/200000),(56329/125000)), ((220841/1000000),(457887/1000000)), ((434021/500000),1)]

def box0 : Box := [((32011/250000),(54977/125000)), ((44573/200000),(236893/500000)), ((726129/1000000),(875617/1000000)), ((476657/1000000),(875617/1000000)), ((362547/500000),(875617/1000000)), ((54789/100000),(109529/125000)), ((14069/40000),(272059/500000)), ((220593/1000000),(203183/500000)), ((30979/200000),(201603/500000)), ((116901/250000),(391583/500000)), ((436051/500000),1), ((142473/1000000),(526991/1000000)), ((62149/500000),(475201/1000000)), ((851137/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(32011/250000)⟩, ⟨1,1,true,(44573/200000)⟩, ⟨2,2,true,(726129/1000000)⟩, ⟨2,13,true,(851137/1000000)⟩, ⟨3,3,true,(476657/1000000)⟩, ⟨3,11,false,(526991/1000000)⟩, ⟨4,0,false,(54977/125000)⟩, ⟨5,11,true,(142473/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((32011/250000),(54977/125000)), ((44573/200000),(1428/3125)), ((726129/1000000),(17463/20000)), ((7532/15625),(875617/1000000)), ((727481/1000000),(875617/1000000)), ((566191/1000000),(109529/125000)), ((14069/40000),(272059/500000)), ((220593/1000000),(203183/500000)), ((30979/200000),(201603/500000)), ((116901/250000),(391583/500000)), ((436051/500000),1), ((142473/1000000),(526991/1000000)), ((51027/250000),(46429/100000)), ((851137/1000000),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(1428/3125)⟩, ⟨7,5,true,(551209/1000000)⟩, ⟨8,12,false,(46429/100000)⟩, ⟨9,4,true,(727481/1000000)⟩, ⟨9,5,true,(566191/1000000)⟩, ⟨10,12,true,(51027/250000)⟩, ⟨11,2,false,(17463/20000)⟩, ⟨11,3,true,(7532/15625)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((32011/250000),(54977/125000)), ((44573/200000),(1428/3125)), ((726129/1000000),(17463/20000)), ((7532/15625),(875617/1000000)), ((727481/1000000),(875617/1000000)), ((566191/1000000),(430753/500000)), ((14069/40000),(4333/8000)), ((226119/1000000),(203183/500000)), ((30979/200000),(15809/40000)), ((123377/250000),(193521/250000)), ((876901/1000000),1), ((142473/1000000),(526991/1000000)), ((51027/250000),(46429/100000)), ((851137/1000000),1)]
def cutGroup2 : List Cut := [⟨11,10,true,(876901/1000000)⟩, ⟨12,5,false,(430753/500000)⟩, ⟨13,6,false,(4333/8000)⟩, ⟨14,9,true,(123377/250000)⟩, ⟨15,9,false,(78311/100000)⟩, ⟨16,8,false,(15809/40000)⟩, ⟨17,9,false,(193521/250000)⟩, ⟨18,7,true,(226119/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((71507/500000),(54977/125000)), ((44573/200000),(1428/3125)), ((727481/1000000),(17463/20000)), ((7532/15625),(430753/500000)), ((727481/1000000),(17463/20000)), ((566191/1000000),(430753/500000)), ((177891/500000),(66761/125000)), ((226119/1000000),(203183/500000)), ((9279/50000),(73927/200000)), ((123377/250000),(193521/250000)), ((876901/1000000),1), ((142473/1000000),(526991/1000000)), ((51027/250000),(46429/100000)), ((851137/1000000),1)]
def cutGroup3 : List Cut := [⟨19,8,true,(9279/50000)⟩, ⟨20,6,false,(66761/125000)⟩, ⟨21,8,false,(73927/200000)⟩, ⟨22,6,true,(177891/500000)⟩, ⟨23,3,false,(430753/500000)⟩, ⟨24,2,true,(727481/1000000)⟩, ⟨24,4,false,(17463/20000)⟩, ⟨25,0,true,(71507/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((71507/500000),(54977/125000)), ((44573/200000),(1428/3125)), ((727481/1000000),(870563/1000000)), ((242137/500000),(107557/125000)), ((727481/1000000),(870563/1000000)), ((566191/1000000),(107557/125000)), ((38241/100000),(66761/125000)), ((226119/1000000),(203183/500000)), ((9279/50000),(73927/200000)), ((123377/250000),(193521/250000)), ((876901/1000000),1), ((71507/500000),(260123/500000)), ((51027/250000),(46429/100000)), ((851137/1000000),1)]
def cutGroup4 : List Cut := [⟨26,11,true,(71507/500000)⟩, ⟨27,2,false,(870563/1000000)⟩, ⟨27,3,true,(242137/500000)⟩, ⟨27,11,false,(260123/500000)⟩, ⟨28,4,false,(870563/1000000)⟩, ⟨29,3,false,(107557/125000)⟩, ⟨30,5,false,(107557/125000)⟩, ⟨31,6,true,(38241/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((28717/200000),(434593/1000000)), ((117139/500000),(1428/3125)), ((22891/31250),(870563/1000000)), ((12291/25000),(107557/125000)), ((727481/1000000),(870563/1000000)), ((566191/1000000),(107557/125000)), ((38241/100000),(66761/125000)), ((226119/1000000),(404537/1000000)), ((9279/50000),(73927/200000)), ((123377/250000),(193521/250000)), ((876901/1000000),1), ((71507/500000),(51183/100000)), ((51027/250000),(46429/100000)), ((864193/1000000),1)]
def cutGroup5 : List Cut := [⟨32,7,false,(404537/1000000)⟩, ⟨0,0,true,(28717/200000)⟩, ⟨1,1,true,(117139/500000)⟩, ⟨2,0,false,(434593/1000000)⟩, ⟨2,2,true,(22891/31250)⟩, ⟨2,13,true,(864193/1000000)⟩, ⟨3,3,true,(12291/25000)⟩, ⟨3,11,false,(51183/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((28717/200000),(1314/3125)), ((117139/500000),(225953/500000)), ((22891/31250),(434901/500000)), ((12291/25000),(107557/125000)), ((733261/1000000),(870563/1000000)), ((578263/1000000),(107557/125000)), ((38241/100000),(66761/125000)), ((226119/1000000),(404537/1000000)), ((9279/50000),(73927/200000)), ((123377/250000),(193521/250000)), ((876901/1000000),1), ((1827/12500),(51183/100000)), ((213073/1000000),(114809/250000)), ((864193/1000000),1)]
def cutGroup6 : List Cut := [⟨4,0,false,(1314/3125)⟩, ⟨5,11,true,(1827/12500)⟩, ⟨6,1,false,(225953/500000)⟩, ⟨8,12,false,(114809/250000)⟩, ⟨9,4,true,(733261/1000000)⟩, ⟨9,5,true,(578263/1000000)⟩, ⟨10,12,true,(213073/1000000)⟩, ⟨11,2,false,(434901/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((28717/200000),(1314/3125)), ((117139/500000),(225953/500000)), ((22891/31250),(434901/500000)), ((493839/1000000),(107557/125000)), ((733261/1000000),(870563/1000000)), ((74293/125000),(858553/1000000)), ((38241/100000),(532399/1000000)), ((226119/1000000),(46771/125000)), ((9279/50000),(73927/200000)), ((50497/100000),(766257/1000000)), ((88603/100000),1), ((1827/12500),(51183/100000)), ((213073/1000000),(114809/250000)), ((864193/1000000),1)]
def cutGroup7 : List Cut := [⟨11,3,true,(493839/1000000)⟩, ⟨11,10,true,(88603/100000)⟩, ⟨12,5,false,(858553/1000000)⟩, ⟨13,5,true,(74293/125000)⟩, ⟨13,6,false,(532399/1000000)⟩, ⟨13,7,false,(46771/125000)⟩, ⟨14,9,true,(50497/100000)⟩, ⟨17,9,false,(766257/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((28717/200000),(1314/3125)), ((119579/500000),(225953/500000)), ((733261/1000000),(434901/500000)), ((493839/1000000),(858553/1000000)), ((733261/1000000),(870563/1000000)), ((74293/125000),(858553/1000000)), ((38241/100000),(103111/200000)), ((237569/1000000),(46771/125000)), ((95771/500000),(364523/1000000)), ((50497/100000),(766257/1000000)), ((88603/100000),1), ((1827/12500),(125841/250000)), ((213073/1000000),(114809/250000)), ((864193/1000000),1)]
def cutGroup8 : List Cut := [⟨18,7,true,(237569/1000000)⟩, ⟨18,11,false,(125841/250000)⟩, ⟨19,8,true,(95771/500000)⟩, ⟨20,1,true,(119579/500000)⟩, ⟨20,6,false,(103111/200000)⟩, ⟨21,8,false,(364523/1000000)⟩, ⟨23,3,false,(858553/1000000)⟩, ⟨24,2,true,(733261/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((36867/250000),(1314/3125)), ((119579/500000),(225953/500000)), ((733261/1000000),(434607/500000)), ((496123/1000000),(858263/1000000)), ((733261/1000000),(434607/500000)), ((74293/125000),(858263/1000000)), ((38241/100000),(103111/200000)), ((237569/1000000),(46771/125000)), ((95771/500000),(364523/1000000)), ((50497/100000),(766257/1000000)), ((88603/100000),1), ((36867/250000),(125841/250000)), ((213073/1000000),(114809/250000)), ((864193/1000000),1)]
def cutGroup9 : List Cut := [⟨24,4,false,(434901/500000)⟩, ⟨25,0,true,(36867/250000)⟩, ⟨26,11,true,(36867/250000)⟩, ⟨27,2,false,(434607/500000)⟩, ⟨27,3,true,(496123/1000000)⟩, ⟨28,4,false,(434607/500000)⟩, ⟨29,3,false,(858263/1000000)⟩, ⟨30,5,false,(858263/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((29521/200000),(51763/125000)), ((245619/1000000),(450557/1000000)), ((183663/250000),(434607/500000)), ((496123/1000000),(858263/1000000)), ((733261/1000000),(434607/500000)), ((74293/125000),(858263/1000000)), ((49357/125000),(103111/200000)), ((237569/1000000),(46771/125000)), ((95771/500000),(364523/1000000)), ((50497/100000),(766257/1000000)), ((88603/100000),1), ((29827/200000),(125841/250000)), ((213073/1000000),(114809/250000)), ((434021/500000),1)]
def cutGroup10 : List Cut := [⟨31,6,true,(49357/125000)⟩, ⟨0,0,true,(29521/200000)⟩, ⟨1,1,true,(245619/1000000)⟩, ⟨2,2,true,(183663/250000)⟩, ⟨2,13,true,(434021/500000)⟩, ⟨4,0,false,(51763/125000)⟩, ⟨5,11,true,(29827/200000)⟩, ⟨6,1,false,(450557/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((29521/200000),(51763/125000)), ((245619/1000000),(56249/125000)), ((183663/250000),(434427/500000)), ((249809/500000),(858263/1000000)), ((91787/125000),(434607/500000)), ((74293/125000),(171313/200000)), ((49357/125000),(103111/200000)), ((237569/1000000),(46771/125000)), ((95771/500000),(364523/1000000)), ((50497/100000),(766257/1000000)), ((444559/500000),1), ((29827/200000),(125841/250000)), ((220841/1000000),(457887/1000000)), ((434021/500000),1)]
def cutGroup11 : List Cut := [⟨7,1,false,(56249/125000)⟩, ⟨8,12,false,(457887/1000000)⟩, ⟨9,4,true,(91787/125000)⟩, ⟨10,12,true,(220841/1000000)⟩, ⟨11,2,false,(434427/500000)⟩, ⟨11,3,true,(249809/500000)⟩, ⟨11,10,true,(444559/500000)⟩, ⟨12,5,false,(171313/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((29521/200000),(402673/1000000)), ((245619/1000000),(56249/125000)), ((183663/250000),(434427/500000)), ((249809/500000),(858263/1000000)), ((91787/125000),(434607/500000)), ((25267/40000),(171313/200000)), ((49357/125000),(103111/200000)), ((241209/1000000),(360257/1000000)), ((39439/200000),(364523/1000000)), ((514927/1000000),(95523/125000)), ((444559/500000),1), ((29827/200000),(56329/125000)), ((220841/1000000),(457887/1000000)), ((434021/500000),1)]
def cutGroup12 : List Cut := [⟨13,5,true,(25267/40000)⟩, ⟨13,7,false,(360257/1000000)⟩, ⟨14,9,true,(514927/1000000)⟩, ⟨17,9,false,(95523/125000)⟩, ⟨18,0,false,(402673/1000000)⟩, ⟨18,7,true,(241209/1000000)⟩, ⟨18,11,false,(56329/125000)⟩, ⟨19,8,true,(39439/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((31221/200000),(402673/1000000)), ((136551/500000),(56249/125000)), ((183663/250000),(434427/500000)), ((511763/1000000),(171313/200000)), ((91787/125000),(434427/500000)), ((25267/40000),(171313/200000)), ((49357/125000),(25401/50000)), ((241209/1000000),(360257/1000000)), ((39439/200000),(181513/500000)), ((514927/1000000),(95523/125000)), ((444559/500000),1), ((31221/200000),(56329/125000)), ((220841/1000000),(457887/1000000)), ((434021/500000),1)]
def cutGroup13 : List Cut := [⟨20,1,true,(136551/500000)⟩, ⟨20,6,false,(25401/50000)⟩, ⟨21,8,false,(181513/500000)⟩, ⟨23,3,false,(171313/200000)⟩, ⟨24,4,false,(434427/500000)⟩, ⟨33,3,true,(511763/1000000)⟩, ⟨25,0,true,(31221/200000)⟩, ⟨26,11,true,(31221/200000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨27,2,false,(867231/1000000)⟩, ⟨28,4,false,(867231/1000000)⟩, ⟨29,3,false,(6849/8000)⟩, ⟨30,5,false,(6849/8000)⟩, ⟨31,6,true,(201109/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP hBQS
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
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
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
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  exact coordinate_bounds p hbox hs hstate51


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-161872727843/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((6545108219/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-96437664721/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-41198344019/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-148656610973/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-73778621419/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1335219849/31250000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((10123645803/200000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-14980853827/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-56625937127/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-11604810953/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-1315626911/6250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-128707757299/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-30264365807/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-211341083689/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-3757396283/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((69110519/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-67443840361/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((31820849679/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (7,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨169, false, (182952885921/500000000000)⟩, ⟨159, false, (952326387/4000000000)⟩, ⟨156, false, (75795699387/125000000000)⟩, ⟨369, false, (5723055361/15625000000)⟩, ⟨356, false, (465013/1000000)⟩, ⟨135, false, (867231/1000000)⟩, ⟨134, false, (6849/8000)⟩, ⟨345, false, (531305561/2000000000)⟩, ⟨129, false, (730801771/1600000000)⟩, ⟨259, false, (64639/100000)⟩, ⟨125, false, (6457605911/8000000000)⟩, ⟨249, false, (6173119589/8000000000)⟩, ⟨124, false, (6849/8000)⟩, ⟨239, false, (594129/1000000)⟩, ⟨123, false, (4069189521/8000000000)⟩, ⟨234, false, (4069189521/8000000000)⟩, ⟨89, false, (168779/200000)⟩, ⟨69, false, (102480271359/250000000000)⟩, ⟨18, false, (35001/50000)⟩, ⟨58, false, (168779/200000)⟩, ⟨39, false, (2510407359/3125000000)⟩, ⟨13, false, (30353952231/50000000000)⟩, ⟨35, false, (867231/1000000)⟩, ⟨34, false, (198980157853/250000000000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨25, false, (618002879847/1000000000000)⟩, ⟨24, false, (18960086637/31250000000)⟩, ⟨23, false, (239239706817/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (133010374163/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (103851548879/1000000000000)⟩, ⟨145, true, (1151/8000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1468694439/2000000000)⟩, ⟨349, true, (32473618177/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (65960449541/125000000000)⟩, ⟨345, true, (132769/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (470670937461/1000000000000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (1542394089/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (81191407999/500000000000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (51019842147/250000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (13879576539/100000000000)⟩, ⟨35, true, (183627162103/250000000000)⟩, ⟨34, true, (52173732627/125000000000)⟩, ⟨28, true, (13879576539/100000000000)⟩, ⟨27, true, (110061894143/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (182952885921/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((182952885921/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (952326387/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((952326387/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (75795699387/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((75795699387/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (5723055361/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((5723055361/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (465013/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((465013/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (867231/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((867231/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (6849/8000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((6849/8000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (531305561/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((531305561/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (730801771/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((730801771/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (64639/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((64639/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (6457605911/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((6457605911/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (6173119589/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((6173119589/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (6849/8000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((6849/8000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (594129/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((594129/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (4069189521/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((4069189521/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (4069189521/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((4069189521/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (168779/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((168779/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (102480271359/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((102480271359/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (35001/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((35001/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (168779/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((168779/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2510407359/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2510407359/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (30353952231/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((30353952231/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (867231/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((867231/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (198980157853/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((198980157853/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (90634220667/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((90634220667/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (618002879847/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((618002879847/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (18960086637/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((18960086637/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (239239706817/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((239239706817/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,9) false (133010374163/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 true
              [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12])] ((-133010374163/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (103851548879/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-103851548879/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (1151/8000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-1151/8000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1468694439/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1468694439/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (32473618177/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-32473618177/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (65960449541/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-65960449541/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (132769/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-132769/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (470670937461/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-470670937461/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (1542394089/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-1542394089/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (81191407999/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-81191407999/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (51019842147/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-51019842147/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (13879576539/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-13879576539/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (183627162103/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-183627162103/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (52173732627/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-52173732627/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (13879576539/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-13879576539/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (110061894143/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-110061894143/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,9⟩
def clause : Clause := [[(-1,[34, 59]), (1,[35, 49]), (-1,[39, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(-1,[245, 126]), (-1,[124, 256]), (1,[246, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [[(-1,[125, 269]), (-1,[256, 129]), (1,[259, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(1,[124, 157]), (-1,[125, 147]), (-1,[127, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(1,[29, 479]), (-1,[49, 279]), (-1,[79, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 3 1 6 7 9
def clause : Clause := [[(-1,[167, 39]), (-1,[679, 13]), (-1,[179, 36]), (1,[169, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 1 6 7 9
def clause : Clause := [[(-1,[167, 249]), (-1,[679, 124]), (-1,[179, 246]), (1,[169, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 1 6 7 9
def clause : Clause := [[(-1,[167, 259]), (-1,[679, 125]), (-1,[179, 256]), (1,[169, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 1 0 4 5 7
def clause : Clause := [[(-1,[45, 127]), (-1,[457, 12]), (-1,[57, 124]), (1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (-1,[367, 29]), (1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (-1,[167, 29]), (1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (1,[689, 13]), (-1,[89, 136]), (-1,[69, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (1,[567, 123]), (-1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 6 0 2 7 9
def clause : Clause := [[(1,[27, 169]), (-1,[279, 16]), (-1,[79, 126]), (-1,[29, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 8 0 2 3 9
def clause : Clause := [[(-1,[23, 689]), (-1,[239, 68]), (1,[39, 268]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [[(-1,[125, 267]), (-1,[256, 127]), (1,[257, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(1,[27, 579]), (-1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [[(1,[29, 379]), (-1,[39, 279]), (-1,[79, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 8 3 6 7 9
def clause : Clause := [[(-1,[367, 89]), (-1,[679, 38]), (-1,[379, 68]), (1,[369, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 5 4 1 6 9
def clause : Clause := [[(-1,[146, 259]), (-1,[169, 245]), (1,[469, 125]), (-1,[149, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 9 0 3 1 6
def clause : Clause := [[(-1,[13, 269]), (-1,[136, 29]), (1,[16, 239]), (-1,[36, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 7 0 6 8 9
def clause : Clause := [[(-1,[68, 379]), (1,[689, 37]), (-1,[89, 367]), (-1,[69, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 6 8 0 2 3 7
def clause : Clause := [[(-1,[23, 678]), (-1,[237, 68]), (1,[37, 268]), (-1,[27, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(1,[27, 379]), (-1,[37, 279]), (-1,[79, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [[(-1,[257, 167]), (1,[127, 567]), (-1,[267, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 6 0 2 7 9
def clause : Clause := [[(1,[27, 369]), (-1,[279, 36]), (-1,[79, 236]), (-1,[29, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,3,5,1)
def clause : Clause := [[(1,[235]), (1,[125]), (-1,[123]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(1,[247, 157]), (-1,[257, 147]), (-1,[127, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (-1,[167, 235]), (1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,9)]), (1,[(3,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(1,[36, 689]), (-1,[68, 369]), (-1,[69, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(1,[36]), (-1,[68]), (-1,[38]), (1,[368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    signed_clause hs C86.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 3) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C86.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [79, 69, 53], ⟨25, true, (174191/500000)⟩⟩, ⟨.polynomial 1, [79, 64, 49], ⟨29, true, (296061/1000000)⟩⟩, ⟨.polynomial 1, [26, 65, 50], ⟨27, false, (66793/250000)⟩⟩, ⟨.polynomial 2, [20, 66, 31], ⟨67, false, (111961/500000)⟩⟩, ⟨.polynomial 3, [57, 53, 36], ⟨259, true, (31901/100000)⟩⟩, ⟨.polynomial 4, [81, 72, 78, 77, 27], ⟨49, true, (148797/500000)⟩⟩, ⟨.polynomial 5, [80, 70, 79, 71, 22], ⟨36, true, (1912/15625)⟩⟩, ⟨.polynomial 6, [64, 59, 63, 60, 17], ⟨246, true, (10217/100000)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (10217/100000)⟩, ⟨36, true, (1912/15625)⟩, ⟨49, true, (148797/500000)⟩, ⟨259, true, (31901/100000)⟩, ⟨67, false, (111961/500000)⟩, ⟨27, false, (66793/250000)⟩, ⟨29, true, (296061/1000000)⟩, ⟨25, true, (174191/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [62, 57, 61, 59, 17], ⟨126, true, (139991/1000000)⟩⟩, ⟨.polynomial 8, [84, 54, 83, 56, 32], ⟨358, true, (108977/1000000)⟩⟩, ⟨.polynomial 9, [84, 54, 83, 55, 33], ⟨389, true, (137719/1000000)⟩⟩, ⟨.polynomial 10, [86, 53, 4, 54, 15], ⟨13, true, (17007/50000)⟩⟩, ⟨.polynomial 11, [55, 51, 2, 54, 16], ⟨138, true, (8433/50000)⟩⟩, ⟨.polynomial 12, [58, 48, 57, 49, 20], ⟨489, true, (146241/1000000)⟩⟩, ⟨.polynomial 13, [75, 48, 70, 55, 20], ⟨127, true, (3303/31250)⟩⟩, ⟨.polynomial 14, [69, 49, 0, 53, 27], ⟨157, true, (93151/1000000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (93151/1000000)⟩, ⟨127, true, (3303/31250)⟩, ⟨489, true, (146241/1000000)⟩, ⟨138, true, (8433/50000)⟩, ⟨13, true, (17007/50000)⟩, ⟨389, true, (137719/1000000)⟩, ⟨358, true, (108977/1000000)⟩, ⟨126, true, (139991/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [70, 47, 7, 0, 18], ⟨127, true, (63973/500000)⟩⟩, ⟨.polynomial 16, [60, 51, 58, 55, 23], ⟨157, true, (477/5000)⟩⟩, ⟨.polynomial 17, [61, 48, 60, 51, 20], ⟨139, true, (7043/20000)⟩⟩, ⟨.polynomial 18, [12, 49, 83, 61, 22], ⟨16, true, (3281/20000)⟩⟩, ⟨.polynomial 19, [14, 68, 83, 75, 44], ⟨479, true, (157663/1000000)⟩⟩, ⟨.polynomial 20, [52, 94, 49, 9, 50, 14, 21], ⟨37, true, (146971/500000)⟩⟩, ⟨.polynomial 21, [64, 84, 52, 96, 3, 87, 40], ⟨369, true, (97151/500000)⟩⟩, ⟨.polynomial 22, [54, 78, 51, 79, 52, 15, 23], ⟨247, true, (64397/200000)⟩⟩]
def state2 : List Endpoint := [⟨247, true, (64397/200000)⟩, ⟨369, true, (97151/500000)⟩, ⟨37, true, (146971/500000)⟩, ⟨479, true, (157663/1000000)⟩, ⟨16, true, (3281/20000)⟩, ⟨139, true, (7043/20000)⟩, ⟨157, true, (477/5000)⟩, ⟨127, true, (63973/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [55, 19, 52, 78, 53, 77, 24], ⟨257, true, (281107/1000000)⟩⟩, ⟨.polynomial 24, [97, 8, 62, 105, 93, 81, 35], ⟨47, true, (12427/100000)⟩⟩, ⟨.polynomial 25, [19, 74, 66, 24, 4, 75, 22], ⟨239, true, (36983/125000)⟩⟩, ⟨.polynomial 26, [7, 75, 58, 25, 93, 76, 35], ⟨67, true, (5631/50000)⟩⟩, ⟨.polynomial 27, [99, 15, 93, 74, 98, 70, 49], ⟨468, true, (29883/200000)⟩⟩, ⟨.polynomial 28, [94, 10, 91, 71, 93, 16, 50], ⟨689, true, (118887/500000)⟩⟩, ⟨.polynomial 29, [22, 71, 80, 76, 6, 72, 44], ⟨467, true, (174031/1000000)⟩⟩, ⟨.polynomial 30, [84, 72, 81, 74, 6, 73, 45], ⟨567, true, (101333/500000)⟩⟩]
def state3 : List Endpoint := [⟨567, true, (101333/500000)⟩, ⟨467, true, (174031/1000000)⟩, ⟨689, true, (118887/500000)⟩, ⟨468, true, (29883/200000)⟩, ⟨67, true, (5631/50000)⟩, ⟨239, true, (36983/125000)⟩, ⟨47, true, (12427/100000)⟩, ⟨257, true, (281107/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [85, 13, 81, 75, 27, 74, 46], ⟨569, true, (256979/1000000)⟩⟩, ⟨.polynomial 32, [81, 13, 96, 24, 31, 64, 33], ⟨27, true, (38131/250000)⟩⟩, ⟨.polynomial 33, [108, 62, 23, 6, 96, 74, 54], ⟨678, true, (57859/500000)⟩⟩, ⟨.polynomial 34, [116, 5, 8, 100, 33, 74, 55], ⟨268, true, (24013/250000)⟩⟩, ⟨.polynomial 35, [2, 99, 84], ⟨29, true, (84631/250000)⟩⟩, ⟨.polynomial 36, [108, 102, 8], ⟨48, true, (67083/200000)⟩⟩, ⟨.polynomial 37, [12, 101, 17], ⟨49, true, (374933/1000000)⟩⟩, ⟨.polynomial 38, [11, 102, 67], ⟨69, true, (14931/50000)⟩⟩]
def state4 : List Endpoint := [⟨69, true, (14931/50000)⟩, ⟨49, true, (374933/1000000)⟩, ⟨48, true, (67083/200000)⟩, ⟨29, true, (84631/250000)⟩, ⟨268, true, (24013/250000)⟩, ⟨678, true, (57859/500000)⟩, ⟨27, true, (38131/250000)⟩, ⟨569, true, (256979/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨69, true, (14931/50000)⟩, ⟨49, true, (374933/1000000)⟩, ⟨48, true, (67083/200000)⟩, ⟨29, true, (84631/250000)⟩, ⟨268, true, (24013/250000)⟩, ⟨678, true, (57859/500000)⟩, ⟨27, true, (38131/250000)⟩, ⟨569, true, (256979/1000000)⟩, ⟨567, true, (101333/500000)⟩, ⟨467, true, (174031/1000000)⟩, ⟨689, true, (118887/500000)⟩, ⟨67, true, (5631/50000)⟩, ⟨369, true, (97151/500000)⟩, ⟨16, true, (3281/20000)⟩, ⟨157, true, (477/5000)⟩, ⟨127, true, (63973/500000)⟩, ⟨489, true, (146241/1000000)⟩, ⟨138, true, (8433/50000)⟩, ⟨389, true, (137719/1000000)⟩, ⟨358, true, (108977/1000000)⟩, ⟨126, true, (139991/1000000)⟩, ⟨246, true, (10217/100000)⟩, ⟨36, true, (1912/15625)⟩, ⟨27, false, (66793/250000)⟩, ⟨25, true, (174191/500000)⟩, ⟨159, false, (952326387/4000000000)⟩, ⟨356, false, (465013/1000000)⟩, ⟨135, false, (867231/1000000)⟩, ⟨134, false, (6849/8000)⟩, ⟨129, false, (730801771/1600000000)⟩, ⟨259, false, (64639/100000)⟩, ⟨125, false, (6457605911/8000000000)⟩, ⟨249, false, (6173119589/8000000000)⟩, ⟨124, false, (6849/8000)⟩, ⟨239, false, (594129/1000000)⟩, ⟨123, false, (4069189521/8000000000)⟩, ⟨234, false, (4069189521/8000000000)⟩, ⟨89, false, (168779/200000)⟩, ⟨69, false, (102480271359/250000000000)⟩, ⟨58, false, (168779/200000)⟩, ⟨39, false, (2510407359/3125000000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨25, false, (618002879847/1000000000000)⟩, ⟨24, false, (18960086637/31250000000)⟩, ⟨23, false, (239239706817/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1151/8000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1468694439/2000000000)⟩, ⟨349, true, (32473618177/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (65960449541/125000000000)⟩, ⟨345, true, (132769/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (470670937461/1000000000000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (1542394089/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (51019842147/250000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (13879576539/100000000000)⟩, ⟨28, true, (13879576539/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 17, 20, 22, 23, 26, 27, 29, 30, 31, 32, 33, 37, 39, 41, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 105, 106, 108, 111, 112, 113, 114, 117, 120, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [72, 63, 12], ⟨239, true, (190151/500000)⟩⟩, ⟨.polynomial 40, [22, 65, 10], ⟨247, true, (369201/1000000)⟩⟩, ⟨.polynomial 41, [67, 66, 10], ⟨257, true, (194333/500000)⟩⟩, ⟨.polynomial 42, [68, 66, 10], ⟨259, true, (442979/1000000)⟩⟩, ⟨.polynomial 43, [8, 67, 14], ⟨289, true, (213413/500000)⟩⟩, ⟨.polynomial 44, [55, 14, 53], ⟨146, true, (360031/1000000)⟩⟩, ⟨.polynomial 45, [20, 14, 54], ⟨156, true, (195533/500000)⟩⟩, ⟨.polynomial 46, [9, 50], ⟨248, true, (68243/500000)⟩⟩]
def state5 : List Endpoint := [⟨248, true, (68243/500000)⟩, ⟨156, true, (195533/500000)⟩, ⟨146, true, (360031/1000000)⟩, ⟨289, true, (213413/500000)⟩, ⟨259, true, (442979/1000000)⟩, ⟨257, true, (194333/500000)⟩, ⟨247, true, (369201/1000000)⟩, ⟨239, true, (190151/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,3, true⟩, [49, 70, 82, 14, 92, 48], ⟨37, false, (227263/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [50, 71, 83, 15, 91, 46], ⟨78, false, (469043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,3, true⟩, [51, 72, 84, 16, 54, 44], ⟨237, false, (399371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,4, true⟩, [52, 73, 85, 17, 54, 43], ⟨247, false, (7243/12500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,5, true⟩, [53, 74, 86, 18, 54, 42], ⟨257, false, (63489/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [54, 75, 87, 19, 93, 12], ⟨379, true, (55117/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [55, 76, 88, 20, 93, 83, 65], ⟨457, true, (34069/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,8, true⟩, [56, 77, 89, 21, 17, 7, 31], ⟨478, true, (180593/1000000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (180593/1000000)⟩, ⟨457, true, (34069/250000)⟩, ⟨379, true, (55117/250000)⟩, ⟨257, false, (63489/125000)⟩, ⟨247, false, (7243/12500)⟩, ⟨237, false, (399371/1000000)⟩, ⟨78, false, (469043/1000000)⟩, ⟨37, false, (227263/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [57, 78, 90, 22, 17, 83], ⟨479, true, (34707/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [58, 79, 91, 23, 90, 12], ⟨789, true, (3594/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [9, 72, 29, 40, 98, 4], ⟨369, true, (201353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [10, 73, 30, 41, 21, 78, 3], ⟨468, true, (83091/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [11, 74, 31, 42, 93, 38, 2], ⟨689, true, (276387/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [59, 66, 95, 32, 23, 1, 37], ⟨478, true, (193683/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 27, 97, 33, 106, 93, 92], ⟨236, true, (129879/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [60, 2, 23, 98, 104, 103], ⟨36, true, (25119/200000)⟩⟩]
def state7 : List Endpoint := [⟨36, true, (25119/200000)⟩, ⟨236, true, (129879/1000000)⟩, ⟨478, true, (193683/1000000)⟩, ⟨689, true, (276387/1000000)⟩, ⟨468, true, (83091/500000)⟩, ⟨369, true, (201353/1000000)⟩, ⟨789, true, (3594/15625)⟩, ⟨479, true, (34707/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,9, false⟩, [13, 78, 88, 1, 91, 82, 7], ⟨469, true, (277937/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [58, 75, 40, 23, 91, 78], ⟨157, true, (9689/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,4, false⟩, [57, 19, 46, 91, 95, 94], ⟨246, true, (56697/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [58, 20, 47, 92, 97, 46, 44], ⟨368, true, (104487/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [59, 2, 43, 25, 98, 47, 45], ⟨378, true, (65981/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [16, 37, 93, 94, 95, 44], ⟨126, true, (301/2000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,7, true⟩, [17, 38, 94, 95, 17], ⟨567, false, (40239/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,2, false⟩, [61, 38, 94, 96, 55, 34], ⟨26, true, (98829/1000000)⟩⟩]
def state8 : List Endpoint := [⟨26, true, (98829/1000000)⟩, ⟨567, false, (40239/125000)⟩, ⟨126, true, (301/2000)⟩, ⟨378, true, (65981/500000)⟩, ⟨368, true, (104487/1000000)⟩, ⟨246, true, (56697/500000)⟩, ⟨157, true, (9689/100000)⟩, ⟨469, true, (277937/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨26, true, (98829/1000000)⟩, ⟨567, false, (40239/125000)⟩, ⟨126, true, (301/2000)⟩, ⟨378, true, (65981/500000)⟩, ⟨368, true, (104487/1000000)⟩, ⟨246, true, (56697/500000)⟩, ⟨157, true, (9689/100000)⟩, ⟨469, true, (277937/1000000)⟩, ⟨36, true, (25119/200000)⟩, ⟨236, true, (129879/1000000)⟩, ⟨478, true, (193683/1000000)⟩, ⟨468, true, (83091/500000)⟩, ⟨369, true, (201353/1000000)⟩, ⟨457, true, (34069/250000)⟩, ⟨379, true, (55117/250000)⟩, ⟨257, false, (63489/125000)⟩, ⟨247, false, (7243/12500)⟩, ⟨237, false, (399371/1000000)⟩, ⟨78, false, (469043/1000000)⟩, ⟨37, false, (227263/500000)⟩, ⟨146, true, (360031/1000000)⟩, ⟨259, true, (442979/1000000)⟩, ⟨257, true, (194333/500000)⟩, ⟨69, true, (14931/50000)⟩, ⟨29, true, (84631/250000)⟩, ⟨678, true, (57859/500000)⟩, ⟨569, true, (256979/1000000)⟩, ⟨567, true, (101333/500000)⟩, ⟨16, true, (3281/20000)⟩, ⟨489, true, (146241/1000000)⟩, ⟨389, true, (137719/1000000)⟩, ⟨358, true, (108977/1000000)⟩, ⟨27, false, (66793/250000)⟩, ⟨159, false, (952326387/4000000000)⟩, ⟨356, false, (465013/1000000)⟩, ⟨135, false, (867231/1000000)⟩, ⟨134, false, (6849/8000)⟩, ⟨129, false, (730801771/1600000000)⟩, ⟨259, false, (64639/100000)⟩, ⟨125, false, (6457605911/8000000000)⟩, ⟨124, false, (6849/8000)⟩, ⟨239, false, (594129/1000000)⟩, ⟨123, false, (4069189521/8000000000)⟩, ⟨234, false, (4069189521/8000000000)⟩, ⟨89, false, (168779/200000)⟩, ⟨69, false, (102480271359/250000000000)⟩, ⟨58, false, (168779/200000)⟩, ⟨39, false, (2510407359/3125000000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1151/8000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1468694439/2000000000)⟩, ⟨349, true, (32473618177/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (65960449541/125000000000)⟩, ⟨345, true, (132769/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (1542394089/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (51019842147/250000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (13879576539/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 32, 35, 37, 39, 40, 45, 48, 50, 51, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [38, 26, 66, 68, 39, 53], ⟨156, false, (561547/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 1,9, false⟩, [39, 27, 67, 69, 38, 34], ⟨169, false, (14383/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [1, 54, 29, 8, 71, 4], ⟨127, true, (140903/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [1, 52, 53, 55, 84, 3, 27], ⟨27, true, (158009/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,6, false⟩, [2, 53, 54, 56, 32, 27], ⟨67, true, (7479/62500)⟩⟩, ⟨.polynomial 47, [30, 54], ⟨89, true, (44723/62500)⟩⟩, ⟨.polynomial 1, [2, 79, 71], ⟨29, true, (344009/1000000)⟩⟩, ⟨.polynomial 48, [15, 35, 66], ⟨13, true, (76529/200000)⟩⟩]
def state9 : List Endpoint := [⟨13, true, (76529/200000)⟩, ⟨29, true, (344009/1000000)⟩, ⟨89, true, (44723/62500)⟩, ⟨67, true, (7479/62500)⟩, ⟨27, true, (158009/1000000)⟩, ⟨127, true, (140903/1000000)⟩, ⟨169, false, (14383/40000)⟩, ⟨156, false, (561547/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [16, 3, 65], ⟨37, true, (338259/1000000)⟩⟩, ⟨.polynomial 50, [86, 83, 20], ⟨48, true, (176091/500000)⟩⟩, ⟨.polynomial 2, [5, 83, 59], ⟨69, true, (4776/15625)⟩⟩, ⟨.polynomial 51, [20, 78, 68], ⟨237, true, (315879/1000000)⟩⟩, ⟨.polynomial 52, [21, 78, 24], ⟨239, true, (53029/125000)⟩⟩, ⟨.polynomial 53, [18, 79, 20], ⟨249, true, (484331/1000000)⟩⟩, ⟨.polynomial 54, [11, 79, 64], ⟨129, true, (326903/1000000)⟩⟩, ⟨.polynomial 55, [73, 29, 65], ⟨139, true, (101617/250000)⟩⟩]
def state10 : List Endpoint := [⟨139, true, (101617/250000)⟩, ⟨129, true, (326903/1000000)⟩, ⟨249, true, (484331/1000000)⟩, ⟨239, true, (53029/125000)⟩, ⟨237, true, (315879/1000000)⟩, ⟨69, true, (4776/15625)⟩, ⟨48, true, (176091/500000)⟩, ⟨37, true, (338259/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [98, 10, 9, 96, 63], ⟨28, true, (35569/250000)⟩⟩, ⟨.polynomial 5, [97, 6, 96, 91, 61], ⟨36, true, (126753/1000000)⟩⟩, ⟨.polynomial 6, [89, 20, 88, 86, 57], ⟨246, true, (1811/15625)⟩⟩, ⟨.polynomial 57, [88, 86, 87, 16, 34], ⟨126, true, (19109/125000)⟩⟩, ⟨.polynomial 11, [80, 24, 51, 79, 54], ⟨138, true, (467/2500)⟩⟩, ⟨.polynomial 14, [90, 75, 18, 77, 61], ⟨157, true, (99067/1000000)⟩⟩, ⟨.polynomial 58, [92, 75, 7, 78, 61], ⟨149, true, (8639/62500)⟩⟩, ⟨.polynomial 15, [92, 75, 3, 1, 22], ⟨127, true, (28381/200000)⟩⟩]
def state11 : List Endpoint := [⟨127, true, (28381/200000)⟩, ⟨149, true, (8639/62500)⟩, ⟨157, true, (99067/1000000)⟩, ⟨138, true, (467/2500)⟩, ⟨126, true, (19109/125000)⟩, ⟨246, true, (1811/15625)⟩, ⟨36, true, (126753/1000000)⟩, ⟨28, true, (35569/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [100, 89, 97, 46, 56], ⟨579, true, (167663/1000000)⟩⟩, ⟨.polynomial 60, [104, 90, 98, 12, 73], ⟨379, true, (57371/250000)⟩⟩, ⟨.polynomial 61, [83, 20, 75, 106, 0, 100, 44], ⟨369, true, (214901/1000000)⟩⟩, ⟨.polynomial 62, [47, 48, 78, 98, 4, 95, 66], ⟨469, true, (280143/1000000)⟩⟩, ⟨.polynomial 63, [20, 94, 87, 21, 10, 13, 69], ⟨16, true, (91743/500000)⟩⟩, ⟨.polynomial 25, [11, 94, 86, 22, 20, 95, 70], ⟨67, true, (126637/1000000)⟩⟩, ⟨.polynomial 64, [50, 95, 82, 16, 84, 96, 67], ⟨467, true, (95429/500000)⟩⟩, ⟨.polynomial 65, [109, 89, 44, 23, 107, 94, 66], ⟨47, true, (138601/1000000)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (138601/1000000)⟩, ⟨467, true, (95429/500000)⟩, ⟨67, true, (126637/1000000)⟩, ⟨16, true, (91743/500000)⟩, ⟨469, true, (280143/1000000)⟩, ⟨369, true, (214901/1000000)⟩, ⟨379, true, (57371/250000)⟩, ⟨579, true, (167663/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨47, true, (138601/1000000)⟩, ⟨467, true, (95429/500000)⟩, ⟨67, true, (126637/1000000)⟩, ⟨16, true, (91743/500000)⟩, ⟨469, true, (280143/1000000)⟩, ⟨369, true, (214901/1000000)⟩, ⟨379, true, (57371/250000)⟩, ⟨579, true, (167663/1000000)⟩, ⟨127, true, (28381/200000)⟩, ⟨157, true, (99067/1000000)⟩, ⟨138, true, (467/2500)⟩, ⟨126, true, (19109/125000)⟩, ⟨246, true, (1811/15625)⟩, ⟨36, true, (126753/1000000)⟩, ⟨28, true, (35569/250000)⟩, ⟨139, true, (101617/250000)⟩, ⟨237, true, (315879/1000000)⟩, ⟨69, true, (4776/15625)⟩, ⟨48, true, (176091/500000)⟩, ⟨29, true, (344009/1000000)⟩, ⟨89, true, (44723/62500)⟩, ⟨169, false, (14383/40000)⟩, ⟨567, false, (40239/125000)⟩, ⟨378, true, (65981/500000)⟩, ⟨368, true, (104487/1000000)⟩, ⟨236, true, (129879/1000000)⟩, ⟨478, true, (193683/1000000)⟩, ⟨457, true, (34069/250000)⟩, ⟨257, false, (63489/125000)⟩, ⟨247, false, (7243/12500)⟩, ⟨237, false, (399371/1000000)⟩, ⟨37, false, (227263/500000)⟩, ⟨259, true, (442979/1000000)⟩, ⟨257, true, (194333/500000)⟩, ⟨489, true, (146241/1000000)⟩, ⟨389, true, (137719/1000000)⟩, ⟨358, true, (108977/1000000)⟩, ⟨27, false, (66793/250000)⟩, ⟨356, false, (465013/1000000)⟩, ⟨134, false, (6849/8000)⟩, ⟨129, false, (730801771/1600000000)⟩, ⟨125, false, (6457605911/8000000000)⟩, ⟨124, false, (6849/8000)⟩, ⟨239, false, (594129/1000000)⟩, ⟨123, false, (4069189521/8000000000)⟩, ⟨234, false, (4069189521/8000000000)⟩, ⟨89, false, (168779/200000)⟩, ⟨69, false, (102480271359/250000000000)⟩, ⟨58, false, (168779/200000)⟩, ⟨39, false, (2510407359/3125000000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1151/8000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1468694439/2000000000)⟩, ⟨349, true, (32473618177/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132769/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (1542394089/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (13879576539/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 25, 26, 30, 33, 35, 36, 41, 42, 45, 47, 48, 49, 51, 53, 54, 61, 62, 63, 64, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 114] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 30, [69, 60, 68, 62, 33, 61, 44], ⟨567, true, (55583/250000)⟩⟩, ⟨.polynomial 31, [70, 16, 68, 63, 33, 62, 45], ⟨569, true, (36197/125000)⟩⟩, ⟨.polynomial 66, [77, 8, 22, 61, 19, 25, 33], ⟨689, true, (70527/250000)⟩⟩, ⟨.polynomial 32, [69, 6, 77, 14, 22, 57, 24], ⟨27, true, (175969/1000000)⟩⟩, ⟨.polynomial 33, [84, 55, 39, 6, 24, 63, 53], ⟨678, true, (60309/500000)⟩⟩, ⟨.polynomial 67, [86, 0, 21, 80, 1, 29, 36], ⟨268, true, (129763/1000000)⟩⟩, ⟨.polynomial 68, [78, 58, 64, 72, 77, 13, 47], ⟨479, true, (182939/1000000)⟩⟩, ⟨.polynomial 35, [3, 81, 73], ⟨29, true, (361969/1000000)⟩⟩]
def state13 : List Endpoint := [⟨29, true, (361969/1000000)⟩, ⟨479, true, (182939/1000000)⟩, ⟨268, true, (129763/1000000)⟩, ⟨678, true, (60309/500000)⟩, ⟨27, true, (175969/1000000)⟩, ⟨689, true, (70527/250000)⟩, ⟨569, true, (36197/125000)⟩, ⟨567, true, (55583/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [8, 82, 1], ⟨49, true, (20727/50000)⟩⟩, ⟨.polynomial 38, [11, 83, 60], ⟨69, true, (312637/1000000)⟩⟩, ⟨.polynomial 69, [85, 0, 56], ⟨689, false, (219129/500000)⟩⟩, ⟨.polynomial 39, [36, 78, 16], ⟨239, true, (21889/50000)⟩⟩, ⟨.polynomial 40, [24, 80, 13], ⟨247, true, (199881/500000)⟩⟩, ⟨.polynomial 70, [25, 80, 17], ⟨249, true, (489047/1000000)⟩⟩, ⟨.polynomial 71, [55, 83, 25], ⟨156, false, (561329/1000000)⟩⟩, ⟨.polynomial 41, [84, 83, 14], ⟨257, true, (102083/250000)⟩⟩]
def state14 : List Endpoint := [⟨257, true, (102083/250000)⟩, ⟨156, false, (561329/1000000)⟩, ⟨249, true, (489047/1000000)⟩, ⟨247, true, (199881/500000)⟩, ⟨239, true, (21889/50000)⟩, ⟨689, false, (219129/500000)⟩, ⟨69, true, (312637/1000000)⟩, ⟨49, true, (20727/50000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 42, [85, 83, 14], ⟨259, true, (59447/125000)⟩⟩, ⟨.polynomial 43, [11, 84, 14], ⟨289, true, (504871/1000000)⟩⟩, ⟨.polynomial 44, [74, 19, 72], ⟨146, true, (188429/500000)⟩⟩, ⟨.polynomial 45, [28, 18, 73], ⟨156, true, (414399/1000000)⟩⟩, ⟨.polynomial 45, [5, 19, 74], ⟨157, false, (245997/1000000)⟩⟩, ⟨.polynomial 72, [19, 10], ⟨589, true, (2069/12500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [72, 88, 96, 18, 36, 68], ⟨78, false, (58541/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [73, 89, 97, 19, 102, 11], ⟨379, true, (29033/125000)⟩⟩]
def state15 : List Endpoint := [⟨379, true, (29033/125000)⟩, ⟨78, false, (58541/125000)⟩, ⟨589, true, (2069/12500)⟩, ⟨157, false, (245997/1000000)⟩, ⟨156, true, (414399/1000000)⟩, ⟨146, true, (188429/500000)⟩, ⟨289, true, (504871/1000000)⟩, ⟨259, true, (59447/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [74, 90, 98, 20, 15, 10], ⟨479, true, (92717/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [75, 91, 99, 21, 45, 7], ⟨789, true, (250459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [57, 85, 28, 39, 44, 90, 52], ⟨468, true, (43527/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [58, 86, 29, 40, 47, 62, 1], ⟨689, true, (287391/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [75, 79, 102, 30, 46, 1, 62], ⟨478, true, (39857/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 24, 104, 31, 110, 45, 102], ⟨236, true, (137259/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [76, 2, 20, 105, 110, 109], ⟨36, true, (1279/10000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,9, false⟩, [61, 90, 99, 1, 17, 94, 6], ⟨469, true, (288573/1000000)⟩⟩]
def state16 : List Endpoint := [⟨469, true, (288573/1000000)⟩, ⟨36, true, (1279/10000)⟩, ⟨236, true, (137259/1000000)⟩, ⟨478, true, (39857/200000)⟩, ⟨689, true, (287391/1000000)⟩, ⟨468, true, (43527/250000)⟩, ⟨789, true, (250459/1000000)⟩, ⟨479, true, (92717/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨469, true, (288573/1000000)⟩, ⟨36, true, (1279/10000)⟩, ⟨236, true, (137259/1000000)⟩, ⟨478, true, (39857/200000)⟩, ⟨468, true, (43527/250000)⟩, ⟨379, true, (29033/125000)⟩, ⟨589, true, (2069/12500)⟩, ⟨157, false, (245997/1000000)⟩, ⟨156, true, (414399/1000000)⟩, ⟨146, true, (188429/500000)⟩, ⟨259, true, (59447/125000)⟩, ⟨257, true, (102083/250000)⟩, ⟨247, true, (199881/500000)⟩, ⟨69, true, (312637/1000000)⟩, ⟨29, true, (361969/1000000)⟩, ⟨678, true, (60309/500000)⟩, ⟨567, true, (55583/250000)⟩, ⟨16, true, (91743/500000)⟩, ⟨369, true, (214901/1000000)⟩, ⟨127, true, (28381/200000)⟩, ⟨138, true, (467/2500)⟩, ⟨126, true, (19109/125000)⟩, ⟨169, false, (14383/40000)⟩, ⟨567, false, (40239/125000)⟩, ⟨457, true, (34069/250000)⟩, ⟨257, false, (63489/125000)⟩, ⟨247, false, (7243/12500)⟩, ⟨237, false, (399371/1000000)⟩, ⟨37, false, (227263/500000)⟩, ⟨358, true, (108977/1000000)⟩, ⟨27, false, (66793/250000)⟩, ⟨356, false, (465013/1000000)⟩, ⟨134, false, (6849/8000)⟩, ⟨129, false, (730801771/1600000000)⟩, ⟨125, false, (6457605911/8000000000)⟩, ⟨124, false, (6849/8000)⟩, ⟨239, false, (594129/1000000)⟩, ⟨123, false, (4069189521/8000000000)⟩, ⟨234, false, (4069189521/8000000000)⟩, ⟨89, false, (168779/200000)⟩, ⟨69, false, (102480271359/250000000000)⟩, ⟨58, false, (168779/200000)⟩, ⟨39, false, (2510407359/3125000000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1151/8000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1468694439/2000000000)⟩, ⟨349, true, (32473618177/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132769/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (1542394089/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (13879576539/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 8, 10, 11, 12, 13, 15, 16, 19, 22, 24, 27, 31, 35, 37, 40, 42, 43, 53, 54, 59, 60, 61, 62, 63, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [35, 49, 19, 12, 63, 51], ⟨157, true, (24809/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,4, false⟩, [35, 9, 22, 63, 66, 65], ⟨246, true, (116471/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [36, 10, 23, 64, 68, 31, 22], ⟨368, true, (6677/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [37, 2, 22, 14, 69, 32, 23], ⟨378, true, (71629/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [29, 20, 65, 66, 67, 23], ⟨126, true, (4783/31250)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 5,1, true⟩, [30, 21, 66, 67, 39, 12], ⟨156, false, (556643/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [0, 53, 22, 5, 69, 1], ⟨127, true, (71617/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,6, false⟩, [29, 51, 52, 54, 24, 20], ⟨67, true, (32079/250000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (32079/250000)⟩, ⟨127, true, (71617/500000)⟩, ⟨156, false, (556643/1000000)⟩, ⟨126, true, (4783/31250)⟩, ⟨378, true, (71629/500000)⟩, ⟨368, true, (6677/62500)⟩, ⟨246, true, (116471/1000000)⟩, ⟨157, true, (24809/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 47, [23, 52], ⟨89, true, (180117/250000)⟩⟩, ⟨.polynomial 48, [10, 26, 63], ⟨13, true, (202193/500000)⟩⟩, ⟨.polynomial 49, [11, 2, 62], ⟨37, true, (10913/31250)⟩⟩, ⟨.polynomial 50, [82, 79, 15], ⟨48, true, (90027/250000)⟩⟩, ⟨.polynomial 2, [4, 79, 56], ⟨69, true, (78579/250000)⟩⟩, ⟨.polynomial 73, [15, 8, 67], ⟨123, true, (76663/200000)⟩⟩, ⟨.polynomial 51, [16, 75, 66], ⟨237, true, (323259/1000000)⟩⟩, ⟨.polynomial 52, [17, 75, 33], ⟨239, true, (11129/25000)⟩⟩]
def state18 : List Endpoint := [⟨239, true, (11129/25000)⟩, ⟨237, true, (323259/1000000)⟩, ⟨123, true, (76663/200000)⟩, ⟨69, true, (78579/250000)⟩, ⟨48, true, (90027/250000)⟩, ⟨37, true, (10913/31250)⟩, ⟨13, true, (202193/500000)⟩, ⟨89, true, (180117/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [14, 76, 16], ⟨249, true, (124511/250000)⟩⟩, ⟨.polynomial 54, [10, 76, 62], ⟨129, true, (164617/500000)⟩⟩, ⟨.polynomial 55, [71, 23, 63], ⟨139, true, (52283/125000)⟩⟩, ⟨.polynomial 56, [93, 10, 33, 92, 61], ⟨28, true, (72973/500000)⟩⟩, ⟨.polynomial 5, [93, 7, 92, 88, 59], ⟨36, true, (8011/62500)⟩⟩, ⟨.polynomial 6, [86, 16, 85, 83, 55], ⟨246, true, (23303/200000)⟩⟩, ⟨.polynomial 57, [85, 83, 84, 15, 47], ⟨126, true, (153299/1000000)⟩⟩, ⟨.polynomial 74, [89, 79, 7, 80, 61], ⟨389, true, (28153/200000)⟩⟩]
def state19 : List Endpoint := [⟨389, true, (28153/200000)⟩, ⟨126, true, (153299/1000000)⟩, ⟨246, true, (23303/200000)⟩, ⟨36, true, (8011/62500)⟩, ⟨28, true, (72973/500000)⟩, ⟨139, true, (52283/125000)⟩, ⟨129, true, (164617/500000)⟩, ⟨249, true, (124511/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 11, [79, 21, 53, 78, 55], ⟨138, true, (190503/1000000)⟩⟩, ⟨.polynomial 14, [88, 74, 18, 76, 60], ⟨157, true, (99459/1000000)⟩⟩, ⟨.polynomial 75, [15, 85, 93, 11, 56], ⟨379, true, (117041/500000)⟩⟩, ⟨.polynomial 76, [38, 74, 88, 1, 50], ⟨127, true, (1467/10000)⟩⟩, ⟨.polynomial 77, [16, 34, 19, 78, 69], ⟨489, true, (37507/250000)⟩⟩, ⟨.polynomial 63, [19, 89, 83, 43, 8, 11, 65], ⟨16, true, (95493/500000)⟩⟩, ⟨.polynomial 26, [0, 89, 77, 44, 99, 90, 63], ⟨67, true, (32881/250000)⟩⟩, ⟨.polynomial 64, [40, 90, 78, 14, 80, 91, 64], ⟨467, true, (49269/250000)⟩⟩]
def state20 : List Endpoint := [⟨467, true, (49269/250000)⟩, ⟨67, true, (32881/250000)⟩, ⟨16, true, (95493/500000)⟩, ⟨489, true, (37507/250000)⟩, ⟨127, true, (1467/10000)⟩, ⟨379, true, (117041/500000)⟩, ⟨157, true, (99459/1000000)⟩, ⟨138, true, (190503/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨467, true, (49269/250000)⟩, ⟨67, true, (32881/250000)⟩, ⟨16, true, (95493/500000)⟩, ⟨489, true, (37507/250000)⟩, ⟨127, true, (1467/10000)⟩, ⟨379, true, (117041/500000)⟩, ⟨157, true, (99459/1000000)⟩, ⟨138, true, (190503/1000000)⟩, ⟨389, true, (28153/200000)⟩, ⟨126, true, (153299/1000000)⟩, ⟨246, true, (23303/200000)⟩, ⟨36, true, (8011/62500)⟩, ⟨28, true, (72973/500000)⟩, ⟨139, true, (52283/125000)⟩, ⟨237, true, (323259/1000000)⟩, ⟨123, true, (76663/200000)⟩, ⟨69, true, (78579/250000)⟩, ⟨48, true, (90027/250000)⟩, ⟨89, true, (180117/250000)⟩, ⟨378, true, (71629/500000)⟩, ⟨236, true, (137259/1000000)⟩, ⟨478, true, (39857/200000)⟩, ⟨259, true, (59447/125000)⟩, ⟨257, true, (102083/250000)⟩, ⟨29, true, (361969/1000000)⟩, ⟨169, false, (14383/40000)⟩, ⟨567, false, (40239/125000)⟩, ⟨457, true, (34069/250000)⟩, ⟨257, false, (63489/125000)⟩, ⟨247, false, (7243/12500)⟩, ⟨237, false, (399371/1000000)⟩, ⟨37, false, (227263/500000)⟩, ⟨358, true, (108977/1000000)⟩, ⟨27, false, (66793/250000)⟩, ⟨356, false, (465013/1000000)⟩, ⟨134, false, (6849/8000)⟩, ⟨125, false, (6457605911/8000000000)⟩, ⟨124, false, (6849/8000)⟩, ⟨239, false, (594129/1000000)⟩, ⟨123, false, (4069189521/8000000000)⟩, ⟨234, false, (4069189521/8000000000)⟩, ⟨89, false, (168779/200000)⟩, ⟨69, false, (102480271359/250000000000)⟩, ⟨58, false, (168779/200000)⟩, ⟨39, false, (2510407359/3125000000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1151/8000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1468694439/2000000000)⟩, ⟨349, true, (32473618177/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132769/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (13879576539/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 23, 28, 34, 35, 42, 43, 46, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 102, 103, 104, 105, 106] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 30, [64, 55, 63, 57, 23, 56, 39], ⟨567, true, (28241/125000)⟩⟩, ⟨.polynomial 31, [65, 14, 63, 58, 23, 57, 40], ⟨569, true, (297693/1000000)⟩⟩, ⟨.polynomial 78, [63, 13, 69, 22, 26, 56, 35], ⟨369, true, (218393/1000000)⟩⟩, ⟨.polynomial 66, [71, 8, 21, 57, 19, 22, 34], ⟨689, true, (471/1600)⟩⟩, ⟨.polynomial 32, [65, 6, 71, 13, 28, 53, 29], ⟨27, true, (22833/125000)⟩⟩, ⟨.polynomial 33, [77, 51, 13, 6, 23, 59, 49], ⟨678, true, (122521/1000000)⟩⟩, ⟨.polynomial 35, [1, 73, 67], ⟨29, true, (46083/125000)⟩⟩, ⟨.polynomial 38, [8, 74, 53], ⟨69, true, (79381/250000)⟩⟩]
def state21 : List Endpoint := [⟨69, true, (79381/250000)⟩, ⟨29, true, (46083/125000)⟩, ⟨678, true, (122521/1000000)⟩, ⟨27, true, (22833/125000)⟩, ⟨689, true, (471/1600)⟩, ⟨369, true, (218393/1000000)⟩, ⟨569, true, (297693/1000000)⟩, ⟨567, true, (28241/125000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 69, [76, 0, 49], ⟨689, false, (433371/1000000)⟩⟩, ⟨.polynomial 79, [24, 45, 66], ⟨235, true, (310461/1000000)⟩⟩, ⟨.polynomial 39, [30, 72, 7], ⟨239, true, (112163/250000)⟩⟩, ⟨.polynomial 40, [21, 74, 11], ⟨247, true, (406591/1000000)⟩⟩, ⟨.polynomial 41, [76, 75, 11], ⟨257, true, (51491/125000)⟩⟩, ⟨.polynomial 42, [77, 75, 11], ⟨259, true, (483693/1000000)⟩⟩, ⟨.polynomial 80, [18, 75, 61], ⟨129, true, (3327/10000)⟩⟩, ⟨.polynomial 45, [21, 14, 64], ⟨156, true, (418387/1000000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (418387/1000000)⟩, ⟨129, true, (3327/10000)⟩, ⟨259, true, (483693/1000000)⟩, ⟨257, true, (51491/125000)⟩, ⟨247, true, (406591/1000000)⟩, ⟨239, true, (112163/250000)⟩, ⟨235, true, (310461/1000000)⟩, ⟨689, false, (433371/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 72, [14, 7], ⟨589, true, (85791/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [62, 78, 84, 12, 29, 58], ⟨78, false, (18703/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,9, false⟩, [63, 79, 85, 13, 89, 7], ⟨379, true, (46899/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [50, 73, 20, 30, 36, 78, 40], ⟨468, true, (22203/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [62, 66, 87, 21, 37, 0, 23], ⟨478, true, (4079/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 15, 89, 22, 94, 35, 87], ⟨236, true, (69399/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [63, 18, 14, 90, 94, 93], ⟨36, true, (2011/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [60, 74, 27, 11, 88, 76], ⟨157, true, (50021/500000)⟩⟩]
def state23 : List Endpoint := [⟨157, true, (50021/500000)⟩, ⟨36, true, (2011/15625)⟩, ⟨236, true, (69399/500000)⟩, ⟨478, true, (4079/20000)⟩, ⟨468, true, (22203/125000)⟩, ⟨379, true, (46899/200000)⟩, ⟨78, false, (18703/40000)⟩, ⟨589, true, (85791/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [60, 8, 33, 88, 90, 56, 31], ⟨368, true, (107267/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [61, 1, 29, 12, 91, 57, 32], ⟨378, true, (145661/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [54, 25, 89, 90, 91, 30], ⟨126, true, (76967/500000)⟩⟩, ⟨.polynomial 47, [21, 73], ⟨89, true, (722371/1000000)⟩⟩, ⟨.polynomial 48, [5, 30, 84], ⟨13, true, (41269/100000)⟩⟩, ⟨.polynomial 49, [6, 30, 83], ⟨37, true, (88307/250000)⟩⟩, ⟨.polynomial 50, [100, 98, 10], ⟨48, true, (45453/125000)⟩⟩, ⟨.polynomial 73, [9, 4, 87], ⟨123, true, (96433/250000)⟩⟩]
def state24 : List Endpoint := [⟨123, true, (96433/250000)⟩, ⟨48, true, (45453/125000)⟩, ⟨37, true, (88307/250000)⟩, ⟨13, true, (41269/100000)⟩, ⟨89, true, (722371/1000000)⟩, ⟨126, true, (76967/500000)⟩, ⟨378, true, (145661/1000000)⟩, ⟨368, true, (107267/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨123, true, (96433/250000)⟩, ⟨48, true, (45453/125000)⟩, ⟨37, true, (88307/250000)⟩, ⟨13, true, (41269/100000)⟩, ⟨89, true, (722371/1000000)⟩, ⟨126, true, (76967/500000)⟩, ⟨378, true, (145661/1000000)⟩, ⟨368, true, (107267/1000000)⟩, ⟨36, true, (2011/15625)⟩, ⟨236, true, (69399/500000)⟩, ⟨478, true, (4079/20000)⟩, ⟨379, true, (46899/200000)⟩, ⟨589, true, (85791/500000)⟩, ⟨129, true, (3327/10000)⟩, ⟨259, true, (483693/1000000)⟩, ⟨257, true, (51491/125000)⟩, ⟨235, true, (310461/1000000)⟩, ⟨69, true, (79381/250000)⟩, ⟨29, true, (46083/125000)⟩, ⟨369, true, (218393/1000000)⟩, ⟨127, true, (1467/10000)⟩, ⟨138, true, (190503/1000000)⟩, ⟨169, false, (14383/40000)⟩, ⟨567, false, (40239/125000)⟩, ⟨457, true, (34069/250000)⟩, ⟨257, false, (63489/125000)⟩, ⟨247, false, (7243/12500)⟩, ⟨237, false, (399371/1000000)⟩, ⟨37, false, (227263/500000)⟩, ⟨27, false, (66793/250000)⟩, ⟨356, false, (465013/1000000)⟩, ⟨134, false, (6849/8000)⟩, ⟨125, false, (6457605911/8000000000)⟩, ⟨239, false, (594129/1000000)⟩, ⟨123, false, (4069189521/8000000000)⟩, ⟨234, false, (4069189521/8000000000)⟩, ⟨89, false, (168779/200000)⟩, ⟨69, false, (102480271359/250000000000)⟩, ⟨58, false, (168779/200000)⟩, ⟨39, false, (2510407359/3125000000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1468694439/2000000000)⟩, ⟨349, true, (32473618177/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132769/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (13879576539/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 17, 18, 19, 22, 24, 25, 29, 36, 39, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 51, [9, 57, 48], ⟨237, true, (162399/500000)⟩⟩, ⟨.polynomial 52, [10, 57, 20], ⟨239, true, (450191/1000000)⟩⟩, ⟨.polynomial 55, [51, 13, 44], ⟨139, true, (84099/200000)⟩⟩, ⟨.polynomial 56, [70, 7, 21, 69, 42], ⟨28, true, (147323/1000000)⟩⟩, ⟨.polynomial 74, [64, 56, 2, 57, 39], ⟨389, true, (28337/200000)⟩⟩, ⟨.polynomial 81, [59, 26, 58, 56, 36], ⟨358, true, (54657/500000)⟩⟩, ⟨.polynomial 11, [57, 13, 0, 56, 36], ⟨138, true, (191257/1000000)⟩⟩, ⟨.polynomial 75, [9, 62, 68, 6, 36], ⟨379, true, (118007/500000)⟩⟩]
def state25 : List Endpoint := [⟨379, true, (118007/500000)⟩, ⟨138, true, (191257/1000000)⟩, ⟨358, true, (54657/500000)⟩, ⟨389, true, (28337/200000)⟩, ⟨28, true, (147323/1000000)⟩, ⟨139, true, (84099/200000)⟩, ⟨239, true, (450191/1000000)⟩, ⟨237, true, (162399/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 82, [23, 54, 28, 32, 34], ⟨157, true, (12577/125000)⟩⟩, ⟨.polynomial 76, [24, 53, 66, 0, 32], ⟨127, true, (148073/1000000)⟩⟩, ⟨.polynomial 77, [11, 22, 14, 57, 48], ⟨489, true, (7677/50000)⟩⟩, ⟨.polynomial 83, [61, 26, 55, 27, 60, 69, 43], ⟨367, true, (93943/1000000)⟩⟩, ⟨.polynomial 63, [15, 68, 62, 30, 20, 25, 45], ⟨16, true, (97189/500000)⟩⟩, ⟨.polynomial 25, [21, 68, 1, 31, 15, 69, 46], ⟨67, true, (13373/100000)⟩⟩, ⟨.polynomial 30, [72, 63, 71, 65, 29, 64, 48], ⟨567, true, (45317/200000)⟩⟩, ⟨.polynomial 31, [73, 12, 71, 66, 29, 65, 49], ⟨569, true, (59917/200000)⟩⟩]
def state26 : List Endpoint := [⟨569, true, (59917/200000)⟩, ⟨567, true, (45317/200000)⟩, ⟨67, true, (13373/100000)⟩, ⟨16, true, (97189/500000)⟩, ⟨367, true, (93943/1000000)⟩, ⟨489, true, (7677/50000)⟩, ⟨127, true, (148073/1000000)⟩, ⟨157, true, (12577/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 78, [71, 24, 77, 25, 34, 4, 45], ⟨369, true, (27843/125000)⟩⟩, ⟨.polynomial 66, [79, 9, 21, 5, 34, 23, 45], ⟨689, true, (74837/250000)⟩⟩, ⟨.polynomial 32, [73, 5, 79, 23, 36, 62, 40], ⟨27, true, (185437/1000000)⟩⟩, ⟨.polynomial 33, [85, 60, 14, 5, 23, 7, 58], ⟨678, true, (124129/1000000)⟩⟩, ⟨.polynomial 35, [1, 81, 75], ⟨29, true, (371437/1000000)⟩⟩, ⟨.polynomial 38, [7, 82, 62], ⟨69, true, (31973/100000)⟩⟩, ⟨.polynomial 69, [84, 0, 58], ⟨689, false, (86233/200000)⟩⟩, ⟨.polynomial 79, [23, 55, 74], ⟨235, true, (156439/500000)⟩⟩]
def state27 : List Endpoint := [⟨235, true, (156439/500000)⟩, ⟨689, false, (86233/200000)⟩, ⟨69, true, (31973/100000)⟩, ⟨29, true, (371437/1000000)⟩, ⟨678, true, (124129/1000000)⟩, ⟨27, true, (185437/1000000)⟩, ⟨689, true, (74837/250000)⟩, ⟨369, true, (27843/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 84, [33, 81, 12], ⟨237, true, (325741/1000000)⟩⟩, ⟨.polynomial 41, [83, 82, 10], ⟨257, true, (82517/200000)⟩⟩, ⟨.polynomial 42, [84, 82, 10], ⟨259, true, (97117/200000)⟩⟩, ⟨.polynomial 80, [17, 82, 69], ⟨129, true, (334073/1000000)⟩⟩, ⟨.polynomial 85, [77, 20, 70], ⟨139, true, (211007/500000)⟩⟩, ⟨.polynomial 45, [20, 14, 73], ⟨156, true, (420201/1000000)⟩⟩, ⟨.polynomial 72, [14, 7], ⟨589, true, (86659/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [71, 86, 92, 12, 27, 67], ⟨78, false, (467293/1000000)⟩⟩]
def state28 : List Endpoint := [⟨78, false, (467293/1000000)⟩, ⟨589, true, (86659/500000)⟩, ⟨156, true, (420201/1000000)⟩, ⟨139, true, (211007/500000)⟩, ⟨129, true, (334073/1000000)⟩, ⟨259, true, (97117/200000)⟩, ⟨257, true, (82517/200000)⟩, ⟨237, true, (325741/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [60, 20, 18, 40, 33, 85, 42], ⟨468, true, (3607/20000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [70, 74, 94, 19, 34, 0, 22], ⟨478, true, (51821/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 14, 96, 20, 101, 9, 94], ⟨236, true, (139319/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [71, 17, 13, 97, 101, 100], ⟨36, true, (129067/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [68, 6, 41, 94, 96, 30, 29], ⟨368, true, (107431/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [69, 28, 27, 11, 97, 31, 30], ⟨378, true, (73107/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [63, 23, 95, 96, 97, 28], ⟨126, true, (30837/200000)⟩⟩, ⟨.polynomial 47, [19, 80], ⟨89, true, (723979/1000000)⟩⟩]
def state29 : List Endpoint := [⟨89, true, (723979/1000000)⟩, ⟨126, true, (30837/200000)⟩, ⟨378, true, (73107/500000)⟩, ⟨368, true, (107431/1000000)⟩, ⟨36, true, (129067/1000000)⟩, ⟨236, true, (139319/1000000)⟩, ⟨478, true, (51821/250000)⟩, ⟨468, true, (3607/20000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨89, true, (723979/1000000)⟩, ⟨126, true, (30837/200000)⟩, ⟨378, true, (73107/500000)⟩, ⟨368, true, (107431/1000000)⟩, ⟨36, true, (129067/1000000)⟩, ⟨236, true, (139319/1000000)⟩, ⟨478, true, (51821/250000)⟩, ⟨468, true, (3607/20000)⟩, ⟨589, true, (86659/500000)⟩, ⟨139, true, (211007/500000)⟩, ⟨129, true, (334073/1000000)⟩, ⟨259, true, (97117/200000)⟩, ⟨257, true, (82517/200000)⟩, ⟨235, true, (156439/500000)⟩, ⟨69, true, (31973/100000)⟩, ⟨29, true, (371437/1000000)⟩, ⟨369, true, (27843/125000)⟩, ⟨67, true, (13373/100000)⟩, ⟨16, true, (97189/500000)⟩, ⟨367, true, (93943/1000000)⟩, ⟨127, true, (148073/1000000)⟩, ⟨138, true, (191257/1000000)⟩, ⟨169, false, (14383/40000)⟩, ⟨567, false, (40239/125000)⟩, ⟨457, true, (34069/250000)⟩, ⟨257, false, (63489/125000)⟩, ⟨247, false, (7243/12500)⟩, ⟨237, false, (399371/1000000)⟩, ⟨37, false, (227263/500000)⟩, ⟨27, false, (66793/250000)⟩, ⟨356, false, (465013/1000000)⟩, ⟨134, false, (6849/8000)⟩, ⟨125, false, (6457605911/8000000000)⟩, ⟨239, false, (594129/1000000)⟩, ⟨123, false, (4069189521/8000000000)⟩, ⟨234, false, (4069189521/8000000000)⟩, ⟨89, false, (168779/200000)⟩, ⟨69, false, (102480271359/250000000000)⟩, ⟨58, false, (168779/200000)⟩, ⟨39, false, (2510407359/3125000000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1468694439/2000000000)⟩, ⟨349, true, (32473618177/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132769/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (13879576539/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 16, 18, 19, 23, 26, 27, 28, 30, 33, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 48, [4, 18, 49], ⟨13, true, (83289/200000)⟩⟩, ⟨.polynomial 49, [5, 18, 20], ⟨37, true, (17837/50000)⟩⟩, ⟨.polynomial 50, [65, 63, 9], ⟨48, true, (7327/20000)⟩⟩, ⟨.polynomial 73, [8, 4, 52], ⟨123, true, (48313/125000)⟩⟩, ⟨.polynomial 51, [9, 60, 23], ⟨237, true, (163131/500000)⟩⟩, ⟨.polynomial 52, [10, 60, 21], ⟨239, true, (455063/1000000)⟩⟩, ⟨.polynomial 56, [72, 6, 21, 71, 45], ⟨28, true, (36997/250000)⟩⟩, ⟨.polynomial 74, [66, 58, 1, 59, 42], ⟨389, true, (8911/62500)⟩⟩]
def state30 : List Endpoint := [⟨389, true, (8911/62500)⟩, ⟨28, true, (36997/250000)⟩, ⟨239, true, (455063/1000000)⟩, ⟨237, true, (163131/500000)⟩, ⟨123, true, (48313/125000)⟩, ⟨48, true, (7327/20000)⟩, ⟨37, true, (17837/50000)⟩, ⟨13, true, (83289/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 81, [61, 29, 60, 58, 39], ⟨358, true, (109431/1000000)⟩⟩, ⟨.polynomial 11, [59, 12, 0, 58, 39], ⟨138, true, (9577/50000)⟩⟩, ⟨.polynomial 75, [8, 64, 70, 5, 39], ⟨379, true, (118873/500000)⟩⟩, ⟨.polynomial 82, [23, 57, 31, 35, 37], ⟨157, true, (25261/250000)⟩⟩, ⟨.polynomial 76, [24, 56, 68, 0, 35], ⟨127, true, (74193/500000)⟩⟩, ⟨.polynomial 77, [10, 21, 13, 60, 51], ⟨489, true, (6201/40000)⟩⟩, ⟨.polynomial 83, [63, 26, 58, 27, 62, 71, 46], ⟨367, true, (94297/1000000)⟩⟩, ⟨.polynomial 63, [14, 70, 64, 30, 19, 25, 48], ⟨16, true, (195901/1000000)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (195901/1000000)⟩, ⟨367, true, (94297/1000000)⟩, ⟨489, true, (6201/40000)⟩, ⟨127, true, (74193/500000)⟩, ⟨157, true, (25261/250000)⟩, ⟨379, true, (118873/500000)⟩, ⟨138, true, (9577/50000)⟩, ⟨358, true, (109431/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 25, [20, 70, 1, 31, 14, 71, 49], ⟨67, true, (33749/250000)⟩⟩, ⟨.polynomial 30, [74, 65, 73, 67, 29, 66, 51], ⟨567, true, (45341/200000)⟩⟩, ⟨.polynomial 31, [75, 27, 73, 68, 29, 67, 52], ⟨569, true, (300209/1000000)⟩⟩, ⟨.polynomial 78, [73, 23, 79, 24, 34, 4, 48], ⟨369, true, (224519/1000000)⟩⟩, ⟨.polynomial 66, [81, 9, 20, 5, 34, 22, 48], ⟨689, true, (60339/200000)⟩⟩, ⟨.polynomial 32, [75, 5, 81, 22, 36, 65, 43], ⟨27, true, (186613/1000000)⟩⟩, ⟨.polynomial 33, [87, 63, 14, 5, 22, 7, 61], ⟨678, true, (125009/1000000)⟩⟩, ⟨.polynomial 35, [1, 83, 77], ⟨29, true, (372613/1000000)⟩⟩]
def state32 : List Endpoint := [⟨29, true, (372613/1000000)⟩, ⟨678, true, (125009/1000000)⟩, ⟨27, true, (186613/1000000)⟩, ⟨689, true, (60339/200000)⟩, ⟨369, true, (224519/1000000)⟩, ⟨569, true, (300209/1000000)⟩, ⟨567, true, (45341/200000)⟩, ⟨67, true, (33749/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [7, 84, 65], ⟨69, true, (80249/250000)⟩⟩, ⟨.polynomial 69, [86, 0, 61], ⟨689, false, (429899/1000000)⟩⟩, ⟨.polynomial 79, [22, 58, 76], ⟨235, true, (6273/20000)⟩⟩, ⟨.polynomial 84, [32, 83, 12], ⟨237, true, (40827/125000)⟩⟩, ⟨.polynomial 41, [85, 84, 10], ⟨257, true, (82541/200000)⟩⟩, ⟨.polynomial 42, [86, 84, 10], ⟨259, true, (486209/1000000)⟩⟩, ⟨.polynomial 80, [17, 84, 72], ⟨129, true, (167193/500000)⟩⟩, ⟨.polynomial 85, [79, 20, 73], ⟨139, true, (211873/500000)⟩⟩]
def state33 : List Endpoint := [⟨139, true, (211873/500000)⟩, ⟨129, true, (167193/500000)⟩, ⟨259, true, (486209/1000000)⟩, ⟨257, true, (82541/200000)⟩, ⟨237, true, (40827/125000)⟩, ⟨235, true, (6273/20000)⟩, ⟨689, false, (429899/1000000)⟩, ⟨69, true, (80249/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 45, [20, 14, 76], ⟨156, true, (420749/1000000)⟩⟩, ⟨.polynomial 72, [14, 7], ⟨589, true, (174051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [74, 88, 94, 12, 27, 70], ⟨78, false, (116789/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [63, 20, 18, 39, 32, 87, 41], ⟨468, true, (182161/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [73, 77, 96, 19, 33, 0, 22], ⟨478, true, (1673/8000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 14, 98, 20, 103, 9, 96], ⟨236, true, (139507/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [74, 17, 13, 99, 103, 102], ⟨36, true, (5171/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [71, 6, 40, 96, 98, 30, 29], ⟨368, true, (107491/1000000)⟩⟩]
def state34 : List Endpoint := [⟨368, true, (107491/1000000)⟩, ⟨36, true, (5171/40000)⟩, ⟨236, true, (139507/1000000)⟩, ⟨478, true, (1673/8000)⟩, ⟨468, true, (182161/1000000)⟩, ⟨78, false, (116789/250000)⟩, ⟨589, true, (174051/1000000)⟩, ⟨156, true, (420749/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨368, true, (107491/1000000)⟩, ⟨36, true, (5171/40000)⟩, ⟨236, true, (139507/1000000)⟩, ⟨478, true, (1673/8000)⟩, ⟨468, true, (182161/1000000)⟩, ⟨589, true, (174051/1000000)⟩, ⟨139, true, (211873/500000)⟩, ⟨129, true, (167193/500000)⟩, ⟨259, true, (486209/1000000)⟩, ⟨257, true, (82541/200000)⟩, ⟨235, true, (6273/20000)⟩, ⟨69, true, (80249/250000)⟩, ⟨29, true, (372613/1000000)⟩, ⟨678, true, (125009/1000000)⟩, ⟨369, true, (224519/1000000)⟩, ⟨567, true, (45341/200000)⟩, ⟨67, true, (33749/250000)⟩, ⟨16, true, (195901/1000000)⟩, ⟨367, true, (94297/1000000)⟩, ⟨127, true, (74193/500000)⟩, ⟨157, true, (25261/250000)⟩, ⟨138, true, (9577/50000)⟩, ⟨358, true, (109431/1000000)⟩, ⟨169, false, (14383/40000)⟩, ⟨567, false, (40239/125000)⟩, ⟨457, true, (34069/250000)⟩, ⟨257, false, (63489/125000)⟩, ⟨247, false, (7243/12500)⟩, ⟨237, false, (399371/1000000)⟩, ⟨37, false, (227263/500000)⟩, ⟨27, false, (66793/250000)⟩, ⟨356, false, (465013/1000000)⟩, ⟨134, false, (6849/8000)⟩, ⟨125, false, (6457605911/8000000000)⟩, ⟨239, false, (594129/1000000)⟩, ⟨123, false, (4069189521/8000000000)⟩, ⟨234, false, (4069189521/8000000000)⟩, ⟨89, false, (168779/200000)⟩, ⟨69, false, (102480271359/250000000000)⟩, ⟨58, false, (168779/200000)⟩, ⟨39, false, (2510407359/3125000000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1468694439/2000000000)⟩, ⟨349, true, (32473618177/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132769/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (13879576539/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 15, 16, 17, 20, 22, 23, 24, 25, 27, 28, 30, 31, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [33, 20, 19, 9, 60, 22, 21], ⟨378, true, (146401/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [27, 16, 58, 59, 60, 20], ⟨126, true, (154243/1000000)⟩⟩, ⟨.polynomial 86, [20, 44], ⟨39, true, (694147/1000000)⟩⟩, ⟨.polynomial 47, [16, 45], ⟨89, true, (724859/1000000)⟩⟩, ⟨.polynomial 48, [5, 21, 54], ⟨13, true, (6534/15625)⟩⟩, ⟨.polynomial 49, [6, 21, 23], ⟨37, true, (44821/125000)⟩⟩, ⟨.polynomial 50, [70, 68, 10], ⟨48, true, (368161/1000000)⟩⟩, ⟨.polynomial 73, [9, 5, 57], ⟨123, true, (1547/4000)⟩⟩]
def state35 : List Endpoint := [⟨123, true, (1547/4000)⟩, ⟨48, true, (368161/1000000)⟩, ⟨37, true, (44821/125000)⟩, ⟨13, true, (6534/15625)⟩, ⟨89, true, (724859/1000000)⟩, ⟨39, true, (694147/1000000)⟩, ⟨126, true, (154243/1000000)⟩, ⟨378, true, (146401/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 51, [10, 65, 26], ⟨237, true, (81701/250000)⟩⟩, ⟨.polynomial 52, [11, 65, 23], ⟨239, true, (228513/500000)⟩⟩, ⟨.polynomial 56, [76, 6, 22, 75, 50], ⟨28, true, (148293/1000000)⟩⟩, ⟨.polynomial 5, [76, 22, 8, 73, 48], ⟨36, true, (129291/1000000)⟩⟩, ⟨.polynomial 74, [72, 64, 2, 65, 48], ⟨389, true, (28587/200000)⟩⟩, ⟨.polynomial 81, [67, 34, 66, 64, 45], ⟨358, true, (4379/40000)⟩⟩, ⟨.polynomial 11, [65, 14, 0, 64, 45], ⟨138, true, (191643/1000000)⟩⟩, ⟨.polynomial 75, [9, 70, 76, 6, 45], ⟨379, true, (238571/1000000)⟩⟩]
def state36 : List Endpoint := [⟨379, true, (238571/1000000)⟩, ⟨138, true, (191643/1000000)⟩, ⟨358, true, (4379/40000)⟩, ⟨389, true, (28587/200000)⟩, ⟨36, true, (129291/1000000)⟩, ⟨28, true, (148293/1000000)⟩, ⟨239, true, (228513/500000)⟩, ⟨237, true, (81701/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 82, [25, 63, 35, 41, 43], ⟨157, true, (101137/1000000)⟩⟩, ⟨.polynomial 76, [26, 62, 74, 0, 41], ⟨127, true, (4639/31250)⟩⟩, ⟨.polynomial 77, [11, 23, 14, 66, 57], ⟨489, true, (77907/500000)⟩⟩, ⟨.polynomial 83, [69, 28, 64, 29, 68, 77, 52], ⟨367, true, (59/625)⟩⟩, ⟨.polynomial 63, [15, 76, 70, 32, 8, 27, 54], ⟨16, true, (3931/20000)⟩⟩, ⟨.polynomial 25, [9, 76, 1, 33, 15, 77, 55], ⟨67, true, (135569/1000000)⟩⟩, ⟨.polynomial 30, [80, 71, 79, 73, 31, 72, 57], ⟨567, true, (226727/1000000)⟩⟩, ⟨.polynomial 31, [81, 29, 79, 74, 31, 73, 58], ⟨569, true, (300639/1000000)⟩⟩]
def state37 : List Endpoint := [⟨569, true, (300639/1000000)⟩, ⟨567, true, (226727/1000000)⟩, ⟨67, true, (135569/1000000)⟩, ⟨16, true, (3931/20000)⟩, ⟨367, true, (59/625)⟩, ⟨489, true, (77907/500000)⟩, ⟨127, true, (4639/31250)⟩, ⟨157, true, (101137/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 78, [79, 12, 85, 26, 36, 4, 54], ⟨369, true, (225221/1000000)⟩⟩, ⟨.polynomial 66, [87, 9, 21, 5, 36, 24, 54], ⟨689, true, (1211/4000)⟩⟩, ⟨.polynomial 32, [81, 5, 87, 24, 38, 71, 49], ⟨27, true, (1871/10000)⟩⟩, ⟨.polynomial 33, [92, 69, 14, 5, 23, 7, 67], ⟨678, true, (15671/125000)⟩⟩, ⟨.polynomial 35, [1, 89, 83], ⟨29, true, (3731/10000)⟩⟩, ⟨.polynomial 38, [7, 90, 71], ⟨69, true, (321569/1000000)⟩⟩, ⟨.polynomial 69, [92, 0, 67], ⟨689, false, (214663/500000)⟩⟩, ⟨.polynomial 79, [23, 64, 82], ⟨235, true, (39237/125000)⟩⟩]
def state38 : List Endpoint := [⟨235, true, (39237/125000)⟩, ⟨689, false, (214663/500000)⟩, ⟨69, true, (321569/1000000)⟩, ⟨29, true, (3731/10000)⟩, ⟨678, true, (15671/125000)⟩, ⟨27, true, (1871/10000)⟩, ⟨689, true, (1211/4000)⟩, ⟨369, true, (225221/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 84, [34, 89, 12], ⟨237, true, (326907/1000000)⟩⟩, ⟨.polynomial 41, [91, 90, 10], ⟨257, true, (412727/1000000)⟩⟩, ⟨.polynomial 42, [92, 90, 10], ⟨259, true, (486639/1000000)⟩⟩, ⟨.polynomial 80, [17, 90, 78], ⟨129, true, (20903/62500)⟩⟩, ⟨.polynomial 85, [85, 20, 79], ⟨139, true, (424571/1000000)⟩⟩, ⟨.polynomial 45, [20, 14, 82], ⟨156, true, (6576/15625)⟩⟩, ⟨.polynomial 72, [14, 7], ⟨589, true, (43617/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [80, 94, 100, 12, 28, 76], ⟨78, false, (233547/500000)⟩⟩]
def state39 : List Endpoint := [⟨78, false, (233547/500000)⟩, ⟨589, true, (43617/250000)⟩, ⟨156, true, (6576/15625)⟩, ⟨139, true, (424571/1000000)⟩, ⟨129, true, (20903/62500)⟩, ⟨259, true, (486639/1000000)⟩, ⟨257, true, (412727/1000000)⟩, ⟨237, true, (326907/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨78, false, (233547/500000)⟩, ⟨589, true, (43617/250000)⟩, ⟨156, true, (6576/15625)⟩, ⟨139, true, (424571/1000000)⟩, ⟨129, true, (20903/62500)⟩, ⟨259, true, (486639/1000000)⟩, ⟨257, true, (412727/1000000)⟩, ⟨237, true, (326907/1000000)⟩, ⟨235, true, (39237/125000)⟩, ⟨69, true, (321569/1000000)⟩, ⟨29, true, (3731/10000)⟩, ⟨678, true, (15671/125000)⟩, ⟨689, true, (1211/4000)⟩, ⟨369, true, (225221/1000000)⟩, ⟨567, true, (226727/1000000)⟩, ⟨67, true, (135569/1000000)⟩, ⟨16, true, (3931/20000)⟩, ⟨367, true, (59/625)⟩, ⟨489, true, (77907/500000)⟩, ⟨127, true, (4639/31250)⟩, ⟨157, true, (101137/1000000)⟩, ⟨138, true, (191643/1000000)⟩, ⟨358, true, (4379/40000)⟩, ⟨36, true, (129291/1000000)⟩, ⟨48, true, (368161/1000000)⟩, ⟨39, true, (694147/1000000)⟩, ⟨126, true, (154243/1000000)⟩, ⟨478, true, (1673/8000)⟩, ⟨169, false, (14383/40000)⟩, ⟨567, false, (40239/125000)⟩, ⟨457, true, (34069/250000)⟩, ⟨257, false, (63489/125000)⟩, ⟨247, false, (7243/12500)⟩, ⟨237, false, (399371/1000000)⟩, ⟨37, false, (227263/500000)⟩, ⟨27, false, (66793/250000)⟩, ⟨356, false, (465013/1000000)⟩, ⟨134, false, (6849/8000)⟩, ⟨125, false, (6457605911/8000000000)⟩, ⟨239, false, (594129/1000000)⟩, ⟨123, false, (4069189521/8000000000)⟩, ⟨234, false, (4069189521/8000000000)⟩, ⟨89, false, (168779/200000)⟩, ⟨69, false, (102480271359/250000000000)⟩, ⟨58, false, (168779/200000)⟩, ⟨39, false, (2510407359/3125000000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1468694439/2000000000)⟩, ⟨349, true, (32473618177/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132769/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (13879576539/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 33, 37, 38, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [34, 17, 15, 23, 24, 58, 27], ⟨468, true, (183179/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [44, 48, 67, 16, 25, 0, 19], ⟨478, true, (105099/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 13, 69, 17, 73, 9, 67], ⟨236, true, (139571/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [45, 15, 12, 70, 73, 28], ⟨36, true, (25877/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [42, 6, 30, 67, 69, 26, 25], ⟨368, true, (107513/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [43, 25, 24, 11, 70, 27, 26], ⟨378, true, (73233/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [37, 20, 68, 69, 70, 25], ⟨126, true, (77127/500000)⟩⟩, ⟨.polynomial 86, [24, 54], ⟨39, true, (2777/4000)⟩⟩]
def state40 : List Endpoint := [⟨39, true, (2777/4000)⟩, ⟨126, true, (77127/500000)⟩, ⟨378, true, (73233/500000)⟩, ⟨368, true, (107513/1000000)⟩, ⟨36, true, (25877/200000)⟩, ⟨236, true, (139571/1000000)⟩, ⟨478, true, (105099/500000)⟩, ⟨468, true, (183179/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 47, [19, 55], ⟨89, true, (362609/500000)⟩⟩, ⟨.polynomial 48, [5, 25, 64], ⟨13, true, (83787/200000)⟩⟩, ⟨.polynomial 49, [6, 25, 27], ⟨37, true, (179677/500000)⟩⟩, ⟨.polynomial 50, [80, 78, 10], ⟨48, true, (369179/1000000)⟩⟩, ⟨.polynomial 73, [9, 5, 67], ⟨123, true, (15473/40000)⟩⟩, ⟨.polynomial 51, [10, 75, 30], ⟨237, true, (326971/1000000)⟩⟩, ⟨.polynomial 52, [11, 75, 27], ⟨239, true, (7153/15625)⟩⟩, ⟨.polynomial 56, [86, 6, 25, 85, 60], ⟨28, true, (148419/1000000)⟩⟩]
def state41 : List Endpoint := [⟨28, true, (148419/1000000)⟩, ⟨239, true, (7153/15625)⟩, ⟨237, true, (326971/1000000)⟩, ⟨123, true, (15473/40000)⟩, ⟨48, true, (369179/1000000)⟩, ⟨37, true, (179677/500000)⟩, ⟨13, true, (83787/200000)⟩, ⟨89, true, (362609/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 5, [86, 25, 8, 83, 58], ⟨36, true, (129397/1000000)⟩⟩, ⟨.polynomial 74, [82, 74, 2, 75, 58], ⟨389, true, (5723/40000)⟩⟩, ⟨.polynomial 81, [77, 39, 76, 74, 55], ⟨358, true, (109491/1000000)⟩⟩, ⟨.polynomial 11, [75, 14, 0, 74, 55], ⟨138, true, (191681/1000000)⟩⟩, ⟨.polynomial 75, [9, 80, 86, 6, 55], ⟨379, true, (238903/1000000)⟩⟩, ⟨.polynomial 82, [27, 73, 40, 51, 53], ⟨157, true, (20231/200000)⟩⟩, ⟨.polynomial 76, [28, 72, 84, 0, 51], ⟨127, true, (148459/1000000)⟩⟩, ⟨.polynomial 77, [11, 24, 14, 76, 67], ⟨489, true, (31249/200000)⟩⟩]
def state42 : List Endpoint := [⟨489, true, (31249/200000)⟩, ⟨127, true, (148459/1000000)⟩, ⟨157, true, (20231/200000)⟩, ⟨379, true, (238903/1000000)⟩, ⟨138, true, (191681/1000000)⟩, ⟨358, true, (109491/1000000)⟩, ⟨389, true, (5723/40000)⟩, ⟨36, true, (129397/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 83, [79, 30, 74, 32, 78, 87, 62], ⟨367, true, (94431/1000000)⟩⟩, ⟨.polynomial 63, [15, 86, 80, 35, 8, 29, 64], ⟨16, true, (98409/500000)⟩⟩, ⟨.polynomial 25, [9, 86, 1, 36, 15, 87, 65], ⟨67, true, (27161/200000)⟩⟩, ⟨.polynomial 30, [90, 81, 89, 83, 33, 82, 67], ⟨567, true, (226731/1000000)⟩⟩, ⟨.polynomial 31, [91, 31, 89, 84, 33, 83, 68], ⟨569, true, (300869/1000000)⟩⟩, ⟨.polynomial 78, [89, 12, 95, 26, 39, 4, 64], ⟨369, true, (28187/125000)⟩⟩, ⟨.polynomial 66, [97, 9, 21, 5, 39, 24, 64], ⟨689, true, (75793/250000)⟩⟩, ⟨.polynomial 32, [91, 5, 97, 24, 41, 81, 59], ⟨27, true, (93649/500000)⟩⟩]
def state43 : List Endpoint := [⟨27, true, (93649/500000)⟩, ⟨689, true, (75793/250000)⟩, ⟨369, true, (28187/125000)⟩, ⟨569, true, (300869/1000000)⟩, ⟨567, true, (226731/1000000)⟩, ⟨67, true, (27161/200000)⟩, ⟨16, true, (98409/500000)⟩, ⟨367, true, (94431/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨27, true, (93649/500000)⟩, ⟨689, true, (75793/250000)⟩, ⟨369, true, (28187/125000)⟩, ⟨569, true, (300869/1000000)⟩, ⟨567, true, (226731/1000000)⟩, ⟨67, true, (27161/200000)⟩, ⟨16, true, (98409/500000)⟩, ⟨367, true, (94431/1000000)⟩, ⟨489, true, (31249/200000)⟩, ⟨127, true, (148459/1000000)⟩, ⟨157, true, (20231/200000)⟩, ⟨379, true, (238903/1000000)⟩, ⟨138, true, (191681/1000000)⟩, ⟨358, true, (109491/1000000)⟩, ⟨389, true, (5723/40000)⟩, ⟨36, true, (129397/1000000)⟩, ⟨28, true, (148419/1000000)⟩, ⟨123, true, (15473/40000)⟩, ⟨48, true, (369179/1000000)⟩, ⟨89, true, (362609/500000)⟩, ⟨39, true, (2777/4000)⟩, ⟨126, true, (77127/500000)⟩, ⟨236, true, (139571/1000000)⟩, ⟨478, true, (105099/500000)⟩, ⟨169, false, (14383/40000)⟩, ⟨567, false, (40239/125000)⟩, ⟨457, true, (34069/250000)⟩, ⟨257, false, (63489/125000)⟩, ⟨247, false, (7243/12500)⟩, ⟨237, false, (399371/1000000)⟩, ⟨37, false, (227263/500000)⟩, ⟨27, false, (66793/250000)⟩, ⟨356, false, (465013/1000000)⟩, ⟨134, false, (6849/8000)⟩, ⟨125, false, (6457605911/8000000000)⟩, ⟨239, false, (594129/1000000)⟩, ⟨123, false, (4069189521/8000000000)⟩, ⟨234, false, (4069189521/8000000000)⟩, ⟨89, false, (168779/200000)⟩, ⟨69, false, (102480271359/250000000000)⟩, ⟨58, false, (168779/200000)⟩, ⟨39, false, (2510407359/3125000000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1468694439/2000000000)⟩, ⟨349, true, (32473618177/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132769/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (13879576539/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 23, 24, 25, 29, 30, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 33, [66, 43, 14, 5, 19, 7, 41], ⟨678, true, (1961/15625)⟩⟩, ⟨.polynomial 35, [1, 63, 57], ⟨29, true, (186649/500000)⟩⟩, ⟨.polynomial 38, [7, 64, 45], ⟨69, true, (64361/200000)⟩⟩, ⟨.polynomial 69, [66, 0, 41], ⟨689, false, (42909/100000)⟩⟩, ⟨.polynomial 79, [21, 38, 56], ⟨235, true, (313971/1000000)⟩⟩, ⟨.polynomial 84, [27, 63, 12], ⟨237, true, (163501/500000)⟩⟩, ⟨.polynomial 41, [65, 64, 10], ⟨257, true, (412731/1000000)⟩⟩, ⟨.polynomial 42, [66, 64, 10], ⟨259, true, (486869/1000000)⟩⟩]
def state44 : List Endpoint := [⟨259, true, (486869/1000000)⟩, ⟨257, true, (412731/1000000)⟩, ⟨237, true, (163501/500000)⟩, ⟨235, true, (313971/1000000)⟩, ⟨689, false, (42909/100000)⟩, ⟨69, true, (64361/200000)⟩, ⟨29, true, (186649/500000)⟩, ⟨678, true, (1961/15625)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 80, [17, 64, 52], ⟨129, true, (334459/1000000)⟩⟩, ⟨.polynomial 85, [59, 20, 53], ⟨139, true, (424903/1000000)⟩⟩, ⟨.polynomial 45, [20, 14, 56], ⟨156, true, (210443/500000)⟩⟩, ⟨.polynomial 72, [14, 7], ⟨589, true, (174671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [54, 68, 74, 12, 28, 50], ⟨78, false, (116767/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [43, 20, 18, 28, 31, 67, 36], ⟨468, true, (91871/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [53, 57, 76, 19, 32, 0, 22], ⟨478, true, (26349/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 14, 78, 20, 82, 9, 76], ⟨236, true, (139593/1000000)⟩⟩]
def state45 : List Endpoint := [⟨236, true, (139593/1000000)⟩, ⟨478, true, (26349/125000)⟩, ⟨468, true, (91871/500000)⟩, ⟨78, false, (116767/250000)⟩, ⟨589, true, (174671/1000000)⟩, ⟨156, true, (210443/500000)⟩, ⟨139, true, (424903/1000000)⟩, ⟨129, true, (334459/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [54, 17, 13, 79, 82, 36], ⟨36, true, (32359/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [51, 6, 38, 76, 78, 30, 29], ⟨368, true, (336/3125)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [45, 22, 76, 77, 78, 27], ⟨126, true, (9641/62500)⟩⟩, ⟨.polynomial 47, [18, 62], ⟨89, true, (362677/500000)⟩⟩, ⟨.polynomial 48, [3, 26, 71], ⟨13, true, (209627/500000)⟩⟩, ⟨.polynomial 49, [4, 26, 28], ⟨37, true, (44959/125000)⟩⟩, ⟨.polynomial 50, [87, 85, 8], ⟨48, true, (184871/500000)⟩⟩, ⟨.polynomial 73, [7, 4, 74], ⟨123, true, (386849/1000000)⟩⟩]
def state46 : List Endpoint := [⟨123, true, (386849/1000000)⟩, ⟨48, true, (184871/500000)⟩, ⟨37, true, (44959/125000)⟩, ⟨13, true, (209627/500000)⟩, ⟨89, true, (362677/500000)⟩, ⟨126, true, (9641/62500)⟩, ⟨368, true, (336/3125)⟩, ⟨36, true, (32359/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 51, [8, 82, 31], ⟨237, true, (20439/62500)⟩⟩, ⟨.polynomial 52, [9, 82, 27], ⟨239, true, (458089/1000000)⟩⟩, ⟨.polynomial 56, [93, 6, 24, 92, 67], ⟨28, true, (148469/1000000)⟩⟩, ⟨.polynomial 74, [88, 80, 1, 81, 64], ⟨389, true, (143129/1000000)⟩⟩, ⟨.polynomial 81, [83, 40, 82, 80, 61], ⟨358, true, (109497/1000000)⟩⟩, ⟨.polynomial 11, [81, 11, 0, 80, 61], ⟨138, true, (95847/500000)⟩⟩, ⟨.polynomial 87, [93, 32, 27, 12, 26], ⟨36, true, (12951/100000)⟩⟩, ⟨.polynomial 75, [9, 87, 93, 6, 62], ⟨379, true, (29879/125000)⟩⟩]
def state47 : List Endpoint := [⟨379, true, (29879/125000)⟩, ⟨36, true, (12951/100000)⟩, ⟨138, true, (95847/500000)⟩, ⟨358, true, (109497/1000000)⟩, ⟨389, true, (143129/1000000)⟩, ⟨28, true, (148469/1000000)⟩, ⟨239, true, (458089/1000000)⟩, ⟨237, true, (20439/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨379, true, (29879/125000)⟩, ⟨36, true, (12951/100000)⟩, ⟨138, true, (95847/500000)⟩, ⟨358, true, (109497/1000000)⟩, ⟨389, true, (143129/1000000)⟩, ⟨28, true, (148469/1000000)⟩, ⟨123, true, (386849/1000000)⟩, ⟨48, true, (184871/500000)⟩, ⟨37, true, (44959/125000)⟩, ⟨13, true, (209627/500000)⟩, ⟨89, true, (362677/500000)⟩, ⟨126, true, (9641/62500)⟩, ⟨236, true, (139593/1000000)⟩, ⟨478, true, (26349/125000)⟩, ⟨589, true, (174671/1000000)⟩, ⟨139, true, (424903/1000000)⟩, ⟨129, true, (334459/1000000)⟩, ⟨259, true, (486869/1000000)⟩, ⟨257, true, (412731/1000000)⟩, ⟨235, true, (313971/1000000)⟩, ⟨29, true, (186649/500000)⟩, ⟨127, true, (148459/1000000)⟩, ⟨169, false, (14383/40000)⟩, ⟨567, false, (40239/125000)⟩, ⟨457, true, (34069/250000)⟩, ⟨247, false, (7243/12500)⟩, ⟨237, false, (399371/1000000)⟩, ⟨37, false, (227263/500000)⟩, ⟨27, false, (66793/250000)⟩, ⟨356, false, (465013/1000000)⟩, ⟨134, false, (6849/8000)⟩, ⟨125, false, (6457605911/8000000000)⟩, ⟨239, false, (594129/1000000)⟩, ⟨123, false, (4069189521/8000000000)⟩, ⟨234, false, (4069189521/8000000000)⟩, ⟨89, false, (168779/200000)⟩, ⟨69, false, (102480271359/250000000000)⟩, ⟨58, false, (168779/200000)⟩, ⟨39, false, (2510407359/3125000000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1468694439/2000000000)⟩, ⟨349, true, (32473618177/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132769/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (13879576539/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 16, 17, 20, 22, 23, 24, 25, 27, 30, 41, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 59, [61, 53, 59, 18, 28], ⟨579, true, (4401/25000)⟩⟩, ⟨.polynomial 82, [19, 46, 22, 25, 26], ⟨157, true, (50579/500000)⟩⟩, ⟨.polynomial 76, [20, 45, 57, 0, 25], ⟨127, true, (148461/1000000)⟩⟩, ⟨.polynomial 77, [10, 17, 13, 49, 40], ⟨489, true, (78233/500000)⟩⟩, ⟨.polynomial 83, [52, 22, 47, 23, 51, 60, 35], ⟨367, true, (2361/25000)⟩⟩, ⟨.polynomial 63, [14, 59, 53, 25, 6, 21, 37], ⟨16, true, (39393/200000)⟩⟩, ⟨.polynomial 25, [7, 59, 1, 26, 14, 60, 38], ⟨67, true, (13591/100000)⟩⟩, ⟨.polynomial 30, [63, 54, 62, 56, 25, 55, 40], ⟨567, true, (56683/250000)⟩⟩]
def state48 : List Endpoint := [⟨567, true, (56683/250000)⟩, ⟨67, true, (13591/100000)⟩, ⟨16, true, (39393/200000)⟩, ⟨367, true, (2361/25000)⟩, ⟨489, true, (78233/500000)⟩, ⟨127, true, (148461/1000000)⟩, ⟨157, true, (50579/500000)⟩, ⟨579, true, (4401/25000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 31, [64, 23, 62, 57, 25, 56, 41], ⟨569, true, (75243/250000)⟩⟩, ⟨.polynomial 78, [62, 10, 68, 21, 29, 4, 37], ⟨369, true, (361/1600)⟩⟩, ⟨.polynomial 32, [63, 4, 69, 21, 30, 53, 32], ⟨27, true, (46847/250000)⟩⟩, ⟨.polynomial 33, [74, 51, 15, 4, 21, 6, 49], ⟨678, true, (31389/250000)⟩⟩, ⟨.polynomial 35, [1, 71, 65], ⟨29, true, (93347/250000)⟩⟩, ⟨.polynomial 88, [14, 7, 61], ⟨13, true, (16779/40000)⟩⟩, ⟨.polynomial 89, [15, 7, 9], ⟨37, true, (17993/50000)⟩⟩, ⟨.polynomial 90, [76, 74, 14], ⟨59, true, (9051/25000)⟩⟩]
def state49 : List Endpoint := [⟨59, true, (9051/25000)⟩, ⟨37, true, (17993/50000)⟩, ⟨13, true, (16779/40000)⟩, ⟨29, true, (93347/250000)⟩, ⟨678, true, (31389/250000)⟩, ⟨27, true, (46847/250000)⟩, ⟨369, true, (361/1600)⟩, ⟨569, true, (75243/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 38, [9, 75, 56], ⟨69, true, (32191/100000)⟩⟩, ⟨.polynomial 69, [77, 0, 52], ⟨689, false, (85797/200000)⟩⟩, ⟨.polynomial 79, [24, 49, 67], ⟨235, true, (62799/200000)⟩⟩, ⟨.polynomial 84, [31, 74, 14], ⟨237, true, (327033/1000000)⟩⟩, ⟨.polynomial 41, [76, 75, 12], ⟨257, true, (103183/250000)⟩⟩, ⟨.polynomial 42, [77, 75, 12], ⟨259, true, (121743/250000)⟩⟩, ⟨.polynomial 80, [19, 75, 63], ⟨129, true, (334461/1000000)⟩⟩, ⟨.polynomial 85, [70, 23, 64], ⟨139, true, (53129/125000)⟩⟩]
def state50 : List Endpoint := [⟨139, true, (53129/125000)⟩, ⟨129, true, (334461/1000000)⟩, ⟨259, true, (121743/250000)⟩, ⟨257, true, (103183/250000)⟩, ⟨237, true, (327033/1000000)⟩, ⟨235, true, (62799/200000)⟩, ⟨689, false, (85797/200000)⟩, ⟨69, true, (32191/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 45, [22, 16, 67], ⟨156, true, (42089/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [64, 78, 84, 14, 30, 60], ⟨78, false, (233529/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [53, 21, 19, 27, 33, 77, 39], ⟨468, true, (184063/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [63, 67, 86, 20, 34, 0, 23], ⟨478, true, (211113/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 16, 88, 21, 92, 8, 86], ⟨236, true, (349/2500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [60, 4, 40, 85, 87, 32, 31], ⟨368, true, (107523/1000000)⟩⟩, ⟨.polynomial 47, [18, 70], ⟨89, true, (362703/500000)⟩⟩, ⟨.polynomial 50, [93, 91, 4], ⟨48, true, (370063/1000000)⟩⟩]
def state51 : List Endpoint := [⟨48, true, (370063/1000000)⟩, ⟨89, true, (362703/500000)⟩, ⟨368, true, (107523/1000000)⟩, ⟨236, true, (349/2500)⟩, ⟨478, true, (211113/1000000)⟩, ⟨468, true, (184063/1000000)⟩, ⟨78, false, (233529/500000)⟩, ⟨156, true, (42089/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨48, true, (370063/1000000)⟩, ⟨89, true, (362703/500000)⟩, ⟨368, true, (107523/1000000)⟩, ⟨236, true, (349/2500)⟩, ⟨478, true, (211113/1000000)⟩, ⟨139, true, (53129/125000)⟩, ⟨129, true, (334461/1000000)⟩, ⟨259, true, (121743/250000)⟩, ⟨257, true, (103183/250000)⟩, ⟨235, true, (62799/200000)⟩, ⟨689, false, (85797/200000)⟩, ⟨69, true, (32191/100000)⟩, ⟨59, true, (9051/25000)⟩, ⟨37, true, (17993/50000)⟩, ⟨13, true, (16779/40000)⟩, ⟨29, true, (93347/250000)⟩, ⟨369, true, (361/1600)⟩, ⟨567, true, (56683/250000)⟩, ⟨367, true, (2361/25000)⟩, ⟨127, true, (148461/1000000)⟩, ⟨579, true, (4401/25000)⟩, ⟨138, true, (95847/500000)⟩, ⟨126, true, (9641/62500)⟩, ⟨169, false, (14383/40000)⟩, ⟨567, false, (40239/125000)⟩, ⟨457, true, (34069/250000)⟩, ⟨247, false, (7243/12500)⟩, ⟨237, false, (399371/1000000)⟩, ⟨37, false, (227263/500000)⟩, ⟨27, false, (66793/250000)⟩, ⟨356, false, (465013/1000000)⟩, ⟨134, false, (6849/8000)⟩, ⟨125, false, (6457605911/8000000000)⟩, ⟨239, false, (594129/1000000)⟩, ⟨123, false, (4069189521/8000000000)⟩, ⟨234, false, (4069189521/8000000000)⟩, ⟨89, false, (168779/200000)⟩, ⟨39, false, (2510407359/3125000000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1468694439/2000000000)⟩, ⟨349, true, (32473618177/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132769/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (13879576539/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 24, 27, 29, 31, 34, 43, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 51, [3, 54, 18], ⟨237, true, (1022/3125)⟩⟩, ⟨.polynomial 52, [4, 54, 17], ⟨239, true, (18329/40000)⟩⟩, ⟨.polynomial 56, [64, 3, 17, 63, 39], ⟨28, true, (148491/1000000)⟩⟩, ⟨.polynomial 74, [60, 52, 1, 53, 38], ⟨389, true, (71577/500000)⟩⟩, ⟨.polynomial 81, [55, 25, 54, 52, 35], ⟨358, true, (109499/1000000)⟩⟩, ⟨.polynomial 11, [53, 7, 0, 52, 35], ⟨138, true, (191699/1000000)⟩⟩, ⟨.polynomial 87, [65, 22, 17, 8, 16], ⟨36, true, (64799/500000)⟩⟩, ⟨.polynomial 75, [20, 59, 65, 6, 36], ⟨379, true, (239103/1000000)⟩⟩]
def state52 : List Endpoint := [⟨379, true, (239103/1000000)⟩, ⟨36, true, (64799/500000)⟩, ⟨138, true, (191699/1000000)⟩, ⟨358, true, (109499/1000000)⟩, ⟨389, true, (71577/500000)⟩, ⟨28, true, (148491/1000000)⟩, ⟨239, true, (18329/40000)⟩, ⟨237, true, (1022/3125)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 82, [16, 52, 27, 33, 34], ⟨157, true, (101159/1000000)⟩⟩, ⟨.polynomial 76, [17, 51, 63, 0, 33], ⟨127, true, (74231/500000)⟩⟩, ⟨.polynomial 83, [57, 18, 52, 19, 56, 65, 42], ⟨367, true, (94443/1000000)⟩⟩, ⟨.polynomial 63, [25, 64, 58, 26, 4, 17, 44], ⟨16, true, (24633/125000)⟩⟩, ⟨.polynomial 25, [5, 64, 1, 27, 25, 65, 45], ⟨67, true, (135969/1000000)⟩⟩, ⟨.polynomial 31, [68, 18, 66, 61, 20, 60, 47], ⟨569, true, (150507/500000)⟩⟩, ⟨.polynomial 78, [66, 7, 72, 17, 29, 3, 43], ⟨369, true, (112847/500000)⟩⟩, ⟨.polynomial 32, [67, 3, 73, 37, 30, 57, 38], ⟨27, true, (187437/1000000)⟩⟩]
def state53 : List Endpoint := [⟨27, true, (187437/1000000)⟩, ⟨369, true, (112847/500000)⟩, ⟨569, true, (150507/500000)⟩, ⟨67, true, (135969/1000000)⟩, ⟨16, true, (24633/125000)⟩, ⟨367, true, (94443/1000000)⟩, ⟨127, true, (74231/500000)⟩, ⟨157, true, (101159/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 33, [77, 55, 12, 3, 17, 5, 53], ⟨678, true, (125579/1000000)⟩⟩, ⟨.polynomial 35, [1, 75, 69], ⟨29, true, (373437/1000000)⟩⟩, ⟨.polynomial 88, [11, 6, 65], ⟨13, true, (209831/500000)⟩⟩, ⟨.polynomial 89, [12, 6, 8], ⟨37, true, (36001/100000)⟩⟩, ⟨.polynomial 38, [7, 78, 59], ⟨69, true, (321969/1000000)⟩⟩, ⟨.polynomial 69, [80, 0, 57], ⟨689, false, (214463/500000)⟩⟩, ⟨.polynomial 84, [25, 76, 11], ⟨237, true, (327043/1000000)⟩⟩, ⟨.polynomial 42, [78, 76, 9], ⟨259, true, (243507/500000)⟩⟩]
def state54 : List Endpoint := [⟨259, true, (243507/500000)⟩, ⟨237, true, (327043/1000000)⟩, ⟨689, false, (214463/500000)⟩, ⟨69, true, (321969/1000000)⟩, ⟨37, true, (36001/100000)⟩, ⟨13, true, (209831/500000)⟩, ⟨29, true, (373437/1000000)⟩, ⟨678, true, (125579/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 80, [14, 76, 64], ⟨129, true, (167231/500000)⟩⟩, ⟨.polynomial 85, [71, 17, 65], ⟨139, true, (425103/1000000)⟩⟩, ⟨.polynomial 45, [17, 43, 68], ⟨156, true, (420891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [65, 79, 85, 11, 24, 63], ⟨78, false, (467053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [56, 17, 15, 21, 28, 78, 32], ⟨468, true, (92123/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 12, 88, 16, 91, 6, 86], ⟨236, true, (69801/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,3, true⟩, [57, 19, 84, 0, 92, 58], ⟨36, false, (54801/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [63, 4, 53, 86, 88, 26, 25], ⟨368, true, (26881/250000)⟩⟩]
def state55 : List Endpoint := [⟨368, true, (26881/250000)⟩, ⟨36, false, (54801/250000)⟩, ⟨236, true, (69801/500000)⟩, ⟨468, true, (92123/500000)⟩, ⟨78, false, (467053/1000000)⟩, ⟨156, true, (420891/1000000)⟩, ⟨139, true, (425103/1000000)⟩, ⟨129, true, (167231/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨368, true, (26881/250000)⟩, ⟨36, false, (54801/250000)⟩, ⟨236, true, (69801/500000)⟩, ⟨468, true, (92123/500000)⟩, ⟨139, true, (425103/1000000)⟩, ⟨129, true, (167231/500000)⟩, ⟨259, true, (243507/500000)⟩, ⟨689, false, (214463/500000)⟩, ⟨69, true, (321969/1000000)⟩, ⟨37, true, (36001/100000)⟩, ⟨13, true, (209831/500000)⟩, ⟨29, true, (373437/1000000)⟩, ⟨678, true, (125579/1000000)⟩, ⟨369, true, (112847/500000)⟩, ⟨367, true, (94443/1000000)⟩, ⟨127, true, (74231/500000)⟩, ⟨257, true, (103183/250000)⟩, ⟨59, true, (9051/25000)⟩, ⟨579, true, (4401/25000)⟩, ⟨126, true, (9641/62500)⟩, ⟨169, false, (14383/40000)⟩, ⟨27, false, (66793/250000)⟩, ⟨239, false, (594129/1000000)⟩, ⟨123, false, (4069189521/8000000000)⟩, ⟨234, false, (4069189521/8000000000)⟩, ⟨89, false, (168779/200000)⟩, ⟨39, false, (2510407359/3125000000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1468694439/2000000000)⟩, ⟨349, true, (32473618177/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (13879576539/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 21, 22, 40, 44, 52, 54, 55, 61, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 86, [14, 28], ⟨39, true, (694293/1000000)⟩⟩, ⟨.polynomial 47, [13, 29], ⟨89, true, (725429/1000000)⟩⟩, ⟨.polynomial 50, [49, 48, 5], ⟨48, true, (185123/500000)⟩⟩, ⟨.polynomial 73, [5, 22, 38], ⟨123, true, (193429/500000)⟩⟩, ⟨.polynomial 51, [6, 45, 18], ⟨237, true, (65409/200000)⟩⟩, ⟨.polynomial 52, [7, 45, 18], ⟨239, true, (57287/125000)⟩⟩, ⟨.polynomial 56, [55, 4, 17, 54, 32], ⟨28, true, (74251/500000)⟩⟩, ⟨.polynomial 74, [51, 44, 1, 45, 31], ⟨389, true, (143167/1000000)⟩⟩]
def state56 : List Endpoint := [⟨389, true, (143167/1000000)⟩, ⟨28, true, (74251/500000)⟩, ⟨239, true, (57287/125000)⟩, ⟨237, true, (65409/200000)⟩, ⟨123, true, (193429/500000)⟩, ⟨48, true, (185123/500000)⟩, ⟨89, true, (725429/1000000)⟩, ⟨39, true, (694293/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 87, [54, 21, 16, 8, 15], ⟨36, true, (64823/500000)⟩⟩, ⟨.polynomial 87, [10, 16, 55, 22, 17], ⟨368, false, (14177/62500)⟩⟩, ⟨.polynomial 75, [19, 49, 55, 5, 31], ⟨379, true, (239157/1000000)⟩⟩, ⟨.polynomial 63, [21, 51, 46, 22, 2, 16, 33], ⟨16, true, (24641/125000)⟩⟩, ⟨.polynomial 25, [3, 51, 26, 23, 21, 52, 34], ⟨67, true, (17001/125000)⟩⟩, ⟨.polynomial 31, [55, 17, 53, 49, 19, 48, 36], ⟨569, true, (60207/200000)⟩⟩, ⟨.polynomial 78, [53, 5, 59, 16, 25, 28, 35], ⟨369, true, (225729/1000000)⟩⟩, ⟨.polynomial 32, [54, 3, 60, 34, 26, 46, 35], ⟨27, true, (93733/500000)⟩⟩]
def state57 : List Endpoint := [⟨27, true, (93733/500000)⟩, ⟨369, true, (225729/1000000)⟩, ⟨569, true, (60207/200000)⟩, ⟨67, true, (17001/125000)⟩, ⟨16, true, (24641/125000)⟩, ⟨379, true, (239157/1000000)⟩, ⟨368, false, (14177/62500)⟩, ⟨36, true, (64823/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 33, [64, 44, 8, 3, 14, 30, 42], ⟨678, true, (125591/1000000)⟩⟩, ⟨.polynomial 35, [1, 62, 56], ⟨29, true, (186733/500000)⟩⟩, ⟨.polynomial 88, [9, 6, 53], ⟨13, true, (209887/500000)⟩⟩, ⟨.polynomial 91, [20, 65, 9], ⟨38, false, (88259/250000)⟩⟩, ⟨.polynomial 38, [7, 65, 48], ⟨69, true, (40251/125000)⟩⟩, ⟨.polynomial 39, [23, 61, 6], ⟨239, true, (458331/1000000)⟩⟩, ⟨.polynomial 42, [64, 62, 8], ⟨259, true, (97407/200000)⟩⟩, ⟨.polynomial 85, [57, 12, 52], ⟨139, true, (425157/1000000)⟩⟩]
def state58 : List Endpoint := [⟨139, true, (425157/1000000)⟩, ⟨259, true, (97407/200000)⟩, ⟨239, true, (458331/1000000)⟩, ⟨69, true, (40251/125000)⟩, ⟨38, false, (88259/250000)⟩, ⟨13, true, (209887/500000)⟩, ⟨29, true, (186733/500000)⟩, ⟨678, true, (125591/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨139, true, (425157/1000000)⟩, ⟨259, true, (97407/200000)⟩, ⟨239, true, (458331/1000000)⟩, ⟨69, true, (40251/125000)⟩, ⟨38, false, (88259/250000)⟩, ⟨13, true, (209887/500000)⟩, ⟨29, true, (186733/500000)⟩, ⟨678, true, (125591/1000000)⟩, ⟨27, true, (93733/500000)⟩, ⟨67, true, (17001/125000)⟩, ⟨379, true, (239157/1000000)⟩, ⟨28, true, (74251/500000)⟩, ⟨237, true, (65409/200000)⟩, ⟨123, true, (193429/500000)⟩, ⟨48, true, (185123/500000)⟩, ⟨89, true, (725429/1000000)⟩, ⟨39, true, (694293/1000000)⟩, ⟨129, true, (167231/500000)⟩, ⟨127, true, (74231/500000)⟩, ⟨257, true, (103183/250000)⟩, ⟨59, true, (9051/25000)⟩, ⟨579, true, (4401/25000)⟩, ⟨89, false, (168779/200000)⟩, ⟨29, false, (90634220667/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 17, 19, 20, 21, 22, 23, 29, 39, 40, 41, 42, 49, 51, 52, 54, 55, 56, 57, 59, 62, 63, 65, 66, 67, 68, 69, 70, 73] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [23, 31, 36, 8, 11, 22], ⟨78, false, (467051/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 8, 38, 10, 39, 13, 36], ⟨236, true, (139603/1000000)⟩⟩]
def state59 : List Endpoint := [⟨236, true, (139603/1000000)⟩, ⟨78, false, (467051/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-186733/500000),[])]
def factor2 : Polynomial := [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10]), ((88259/250000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-694293/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-209887/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-185123/500000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-725429/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-9051/25000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-458331/1000000),[])]
def factor10 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-193429/500000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-97407/200000),[])]
def factor12 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor13 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-167231/500000),[])]
def factor14 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-425157/1000000),[])]
def factor16 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-139603/1000000),[])]
def factor18 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-65409/200000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-4401/25000),[])]
def factor22 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-239157/1000000),[])]
def factor23 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-74231/500000),[])]
def factor24 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-40251/125000),[])]
def factor32 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-103183/250000),[])]
def factor33 : Polynomial := [(1,[5]),(-1,[3])]
def factor34 : Polynomial := [(1,[2]),(-1,[4])]
def factor35 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation41
def factor41 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
def factor42 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (186733/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((186733/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, false, (88259/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,8)) ≤ (((88259/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (694293/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((694293/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (209887/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((209887/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (185123/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((185123/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (725429/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((725429/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (9051/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((9051/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (458331/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((458331/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (193429/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((193429/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (97407/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((97407/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (167231/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((167231/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (425157/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((425157/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (139603/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((139603/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (65409/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((65409/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (4401/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((4401/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (239157/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((239157/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (74231/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((74231/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (40251/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((40251/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (103183/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((103183/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((21381/125000),(320251/1000000)), ((74059/200000),(379257/1000000)), ((845627/1000000),(854589/1000000)), ((23733/31250),(829373/1000000)), ((3209/4000),(858261/1000000)), ((406033/500000),(827657/1000000)), ((54589/125000),(55573/125000)), ((14413/50000),(73971/250000)), ((130001/500000),(149387/500000)), ((337651/500000),(344017/500000)), ((986237/1000000),1), ((189809/1000000),(129863/500000)), ((358691/1000000),(186613/500000)), ((984541/1000000),1)]

def box0 : Box := [((156531/1000000),(186043/500000)), ((63311/200000),(56249/125000)), ((147633/200000),(867231/1000000)), ((526351/1000000),(6849/8000)), ((91787/125000),(867231/1000000)), ((64057/100000),(6849/8000)), ((201109/500000),(25401/50000)), ((241209/1000000),(360257/1000000)), ((39439/200000),(181513/500000)), ((514927/1000000),(95523/125000)), ((444559/500000),1), ((31221/200000),(447637/1000000)), ((220841/1000000),(457887/1000000)), ((87447/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(156531/1000000)⟩, ⟨1,1,true,(63311/200000)⟩, ⟨2,11,false,(447637/1000000)⟩, ⟨3,2,true,(147633/200000)⟩, ⟨3,13,true,(87447/100000)⟩, ⟨4,0,false,(186043/500000)⟩, ⟨4,5,true,(64057/100000)⟩, ⟨5,3,true,(526351/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((156531/1000000),(186043/500000)), ((63311/200000),(4089/10000)), ((387443/500000),(867231/1000000)), ((526351/1000000),(6849/8000)), ((92739/125000),(867231/1000000)), ((351257/500000),(6849/8000)), ((201109/500000),(25401/50000)), ((241209/1000000),(360257/1000000)), ((39439/200000),(181513/500000)), ((514927/1000000),(95523/125000)), ((444559/500000),1), ((168883/1000000),(447637/1000000)), ((220841/1000000),(95049/250000)), ((220441/250000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(220441/250000)⟩, ⟨7,12,false,(109501/250000)⟩, ⟨8,11,true,(168883/1000000)⟩, ⟨9,1,false,(4089/10000)⟩, ⟨9,2,true,(387443/500000)⟩, ⟨10,5,true,(351257/500000)⟩, ⟨11,12,false,(95049/250000)⟩, ⟨12,4,true,(92739/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((156531/1000000),(186043/500000)), ((63311/200000),(4089/10000)), ((387443/500000),(864677/1000000)), ((582007/1000000),(6849/8000)), ((92739/125000),(867231/1000000)), ((351257/500000),(104399/125000)), ((201109/500000),(25401/50000)), ((241209/1000000),(360257/1000000)), ((39439/200000),(181513/500000)), ((514927/1000000),(95523/125000)), ((927921/1000000),1), ((168883/1000000),(443001/1000000)), ((15147/50000),(95049/250000)), ((913669/1000000),1)]
def cutGroup2 : List Cut := [⟨13,12,true,(15147/50000)⟩, ⟨14,2,false,(864677/1000000)⟩, ⟨14,3,true,(582007/1000000)⟩, ⟨14,10,true,(927921/1000000)⟩, ⟨14,11,false,(443001/1000000)⟩, ⟨15,13,true,(177063/200000)⟩, ⟨16,5,false,(104399/125000)⟩, ⟨16,13,true,(913669/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((156531/1000000),(186043/500000)), ((63311/200000),(4089/10000)), ((387443/500000),(864677/1000000)), ((582007/1000000),(6849/8000)), ((92739/125000),(867231/1000000)), ((351257/500000),(104399/125000)), ((201109/500000),(489641/1000000)), ((254693/1000000),(67827/200000)), ((108927/500000),(5257/15625)), ((74583/125000),(344017/500000)), ((927921/1000000),1), ((168883/1000000),(443001/1000000)), ((15147/50000),(95049/250000)), ((916561/1000000),1)]
def cutGroup3 : List Cut := [⟨17,7,true,(254693/1000000)⟩, ⟨18,13,true,(916561/1000000)⟩, ⟨19,6,false,(489641/1000000)⟩, ⟨19,7,false,(67827/200000)⟩, ⟨20,9,true,(74583/125000)⟩, ⟨21,9,false,(344017/500000)⟩, ⟨22,8,false,(5257/15625)⟩, ⟨23,8,true,(108927/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((156531/1000000),(320251/1000000)), ((63311/200000),(4089/10000)), ((387443/500000),(864677/1000000)), ((582007/1000000),(6849/8000)), ((92739/125000),(867231/1000000)), ((351257/500000),(104399/125000)), ((6298/15625),(471337/1000000)), ((254693/1000000),(67827/200000)), ((130001/500000),(149387/500000)), ((74583/125000),(344017/500000)), ((927921/1000000),1), ((168883/1000000),(189417/500000)), ((15147/50000),(95049/250000)), ((916561/1000000),1)]
def cutGroup4 : List Cut := [⟨24,6,true,(6298/15625)⟩, ⟨25,8,false,(78661/250000)⟩, ⟨26,8,true,(44141/200000)⟩, ⟨27,0,false,(320251/1000000)⟩, ⟨27,11,false,(189417/500000)⟩, ⟨28,8,true,(130001/500000)⟩, ⟨29,6,false,(471337/1000000)⟩, ⟨30,8,false,(149387/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((16967/100000),(320251/1000000)), ((63311/200000),(4089/10000)), ((19809/25000),(864677/1000000)), ((582007/1000000),(104399/125000)), ((19809/25000),(864677/1000000)), ((351257/500000),(104399/125000)), ((8369/20000),(471337/1000000)), ((254693/1000000),(67827/200000)), ((130001/500000),(149387/500000)), ((74583/125000),(344017/500000)), ((927921/1000000),1), ((16967/100000),(189417/500000)), ((63043/200000),(95049/250000)), ((916561/1000000),1)]
def cutGroup5 : List Cut := [⟨30,12,true,(63043/200000)⟩, ⟨31,6,true,(8369/20000)⟩, ⟨32,4,true,(19809/25000)⟩, ⟨33,3,false,(104399/125000)⟩, ⟨34,2,true,(19809/25000)⟩, ⟨34,4,false,(864677/1000000)⟩, ⟨35,0,true,(16967/100000)⟩, ⟨36,11,true,(16967/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((21381/125000),(320251/1000000)), ((63311/200000),(4089/10000)), ((19809/25000),(860261/1000000)), ((15439/25000),(829373/1000000)), ((19809/25000),(860261/1000000)), ((351257/500000),(829373/1000000)), ((433123/1000000),(471337/1000000)), ((254693/1000000),(67827/200000)), ((130001/500000),(149387/500000)), ((74583/125000),(344017/500000)), ((927921/1000000),1), ((16967/100000),(189417/500000)), ((63043/200000),(95049/250000)), ((36757/40000),1)]
def cutGroup6 : List Cut := [⟨37,2,false,(860261/1000000)⟩, ⟨37,3,true,(15439/25000)⟩, ⟨38,4,false,(860261/1000000)⟩, ⟨39,3,false,(829373/1000000)⟩, ⟨40,5,false,(829373/1000000)⟩, ⟨41,6,true,(433123/1000000)⟩, ⟨41,13,true,(36757/40000)⟩, ⟨0,0,true,(21381/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((21381/125000),(320251/1000000)), ((74059/200000),(78763/200000)), ((836741/1000000),(860261/1000000)), ((15439/25000),(829373/1000000)), ((19809/25000),(860261/1000000)), ((351257/500000),(829373/1000000)), ((433123/1000000),(471337/1000000)), ((254693/1000000),(67827/200000)), ((130001/500000),(149387/500000)), ((74583/125000),(344017/500000)), ((927921/1000000),1), ((189809/1000000),(189417/500000)), ((63043/200000),(95049/250000)), ((467717/500000),1)]
def cutGroup7 : List Cut := [⟨1,1,true,(74059/200000)⟩, ⟨1,13,true,(18507/20000)⟩, ⟨8,11,true,(189809/1000000)⟩, ⟨9,1,false,(40193/100000)⟩, ⟨9,2,true,(414313/500000)⟩, ⟨9,13,true,(467717/500000)⟩, ⟨10,1,false,(78763/200000)⟩, ⟨10,2,true,(836741/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((21381/125000),(320251/1000000)), ((74059/200000),(78763/200000)), ((836741/1000000),(854589/1000000)), ((23733/31250),(829373/1000000)), ((3209/4000),(860261/1000000)), ((19739/25000),(829373/1000000)), ((433123/1000000),(471337/1000000)), ((254693/1000000),(67827/200000)), ((130001/500000),(149387/500000)), ((74583/125000),(344017/500000)), ((986237/1000000),1), ((189809/1000000),(129863/500000)), ((159321/500000),(186613/500000)), ((467717/500000),1)]
def cutGroup8 : List Cut := [⟨10,5,true,(19739/25000)⟩, ⟨11,4,true,(3209/4000)⟩, ⟨11,12,false,(186613/500000)⟩, ⟨13,12,true,(159321/500000)⟩, ⟨14,2,false,(854589/1000000)⟩, ⟨14,3,true,(23733/31250)⟩, ⟨14,10,true,(986237/1000000)⟩, ⟨14,11,false,(129863/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((21381/125000),(320251/1000000)), ((74059/200000),(78763/200000)), ((836741/1000000),(854589/1000000)), ((23733/31250),(829373/1000000)), ((3209/4000),(858261/1000000)), ((19739/25000),(827657/1000000)), ((54589/125000),(471337/1000000)), ((14413/50000),(307783/1000000)), ((130001/500000),(149387/500000)), ((74583/125000),(344017/500000)), ((986237/1000000),1), ((189809/1000000),(129863/500000)), ((358691/1000000),(186613/500000)), ((976047/1000000),1)]
def cutGroup9 : List Cut := [⟨15,13,true,(942233/1000000)⟩, ⟨42,4,false,(858261/1000000)⟩, ⟨16,5,false,(827657/1000000)⟩, ⟨16,13,true,(976047/1000000)⟩, ⟨17,7,true,(14413/50000)⟩, ⟨18,6,true,(54589/125000)⟩, ⟨18,7,false,(307783/1000000)⟩, ⟨18,12,true,(358691/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨18,13,true,(984541/1000000)⟩, ⟨19,2,true,(84251/100000)⟩, ⟨19,5,true,(406033/500000)⟩, ⟨19,6,false,(55573/125000)⟩, ⟨19,7,false,(73971/250000)⟩, ⟨20,1,false,(379257/1000000)⟩, ⟨20,2,true,(845627/1000000)⟩, ⟨20,9,true,(337651/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor21.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor21 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP hBQS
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  exact coordinate_false p hbox hs hstate59


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRpmppmmppp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP hBQS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmmpppm
