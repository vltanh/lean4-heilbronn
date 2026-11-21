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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmppmpmmp

/-! The scalar contradiction of the RE/HA route Rmmmppmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmpmmpm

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

def facts : List SFact := [Bracket.fact (1,8,7) false, Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) true, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) true :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-218551480473/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((9315651243/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-170735215621/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((47696812267/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((14015865799/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-283180420497/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((11618558113/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((11779893863/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-12012825083/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-13452453251/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-587/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-16047142563/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((41971129851/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-2937202367/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-3850187919/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht15 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((626508604327/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,8,7) false) := by
    apply Bracket.fact_intro (1,8,7) false
    change sarea (W 1) (W 8) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (1,8,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (4,1,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 4 1 8 true
          [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((823048141/1250000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (1,8,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨578, false, (314775631309/500000000000)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨139, false, (535822009229/1000000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨358, false, (437029/1000000)⟩, ⟨135, false, (790127/1000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨128, false, (2514430709/3125000000)⟩, ⟨258, false, (809601392101/1000000000000)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨245, false, (626508604327/1000000000000)⟩, ⟨239, false, (660719/1000000)⟩, ⟨89, false, (859327/1000000)⟩, ⟨18, false, (359327/500000)⟩, ⟨58, false, (859327/1000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨14, false, (359327/500000)⟩, ⟨45, false, (310792736321/500000000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨38, false, (458517025873/1000000000000)⟩, ⟨35, false, (790127/1000000)⟩, ⟨34, false, (22702082583/31250000000)⟩, ⟨12, false, (83909681713/250000000000)⟩, ⟨25, false, (624317402111/1000000000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (102801292251/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (56460244333/500000000000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (192817/1000000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨349, true, (413794613099/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (52277751243/500000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (61204430859/500000000000)⟩, ⟨36, true, (218551480473/1000000000000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨26, true, (120931302519/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,8) true (314775631309/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((314775631309/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (313153065203/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((313153065203/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (535822009229/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((535822009229/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (124264513037/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((124264513037/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (437029/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((437029/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (790127/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((790127/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (779598832501/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((779598832501/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (2050923517/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((2050923517/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (437029/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((437029/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (13603/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((13603/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2514430709/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2514430709/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (809601392101/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((809601392101/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (744677101103/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((744677101103/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (13603/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((13603/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (531482479/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((531482479/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (626508604327/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((626508604327/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (660719/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((660719/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (859327/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((859327/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (359327/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((359327/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (859327/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((859327/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (12573097819/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((12573097819/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (359327/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((359327/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (310792736321/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((310792736321/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (731048138171/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((731048138171/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (458517025873/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((458517025873/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (790127/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((790127/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (22702082583/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((22702082583/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (83909681713/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((83909681713/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (624317402111/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((624317402111/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (613735061/976562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((613735061/976562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (102801292251/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-102801292251/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (56460244333/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-56460244333/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (449076483/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-449076483/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (192817/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-192817/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (562971/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-562971/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (413794613099/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-413794613099/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (52277751243/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-52277751243/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (61204430859/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-61204430859/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (218551480473/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-218551480473/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (562971/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-562971/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (120931302519/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmmp.Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-120931302519/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,7,8⟩
def clause : Clause := [[(1,[45, 78]), (-1,[47, 58]), (-1,[48, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,5,1,7,9⟩
def clause : Clause := [[(-1,[135, 379]), (1,[357, 139]), (-1,[359, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (-1,[137, 158]), (1,[138, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (1,[68, 578]), (-1,[78, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 2 3 7 9
def clause : Clause := [[(1,[237, 49]), (-1,[379, 24]), (-1,[279, 34]), (-1,[239, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 3 1 7 8
def clause : Clause := [[(-1,[137, 48]), (-1,[178, 34]), (1,[378, 14]), (-1,[138, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(-1,[45, 178]), (1,[457, 18]), (-1,[57, 148]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (-1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (5,7,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨2,3,4,7,9⟩
def clause : Clause := [[(-1,[234, 279]), (1,[237, 249]), (-1,[239, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 7 0 2 4 1
def clause : Clause := [[(-1,[24, 137]), (1,[124, 37]), (-1,[14, 237]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (3,5,1,8)
def clause : Clause := [[(1,[135]), (-1,[138]), (1,[358]), (-1,[158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,7,2,3,8) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.1
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.2
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [86, 81, 66], ⟨24, true, (306931/1000000)⟩⟩, ⟨.polynomial 1, [85, 82, 58], ⟨34, true, (404551/1000000)⟩⟩, ⟨.polynomial 2, [82, 79, 46], ⟨45, true, (7473/25000)⟩⟩, ⟨.polynomial 3, [40, 38, 35], ⟨158, true, (195801/500000)⟩⟩, ⟨.polynomial 4, [93, 80, 92, 87, 29], ⟨28, true, (124909/1000000)⟩⟩, ⟨.polynomial 5, [3, 82, 90, 85, 27], ⟨37, true, (72379/500000)⟩⟩, ⟨.polynomial 6, [86, 82, 85, 83, 28], ⟨78, true, (145577/1000000)⟩⟩, ⟨.polynomial 7, [96, 74, 94, 77, 36], ⟨123, true, (5823/50000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (5823/50000)⟩, ⟨78, true, (145577/1000000)⟩, ⟨37, true, (72379/500000)⟩, ⟨28, true, (124909/1000000)⟩, ⟨158, true, (195801/500000)⟩, ⟨45, true, (7473/25000)⟩, ⟨34, true, (404551/1000000)⟩, ⟨24, true, (306931/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [7, 69, 95, 72, 22], ⟨29, true, (28409/250000)⟩⟩, ⟨.polynomial 9, [76, 69, 74, 70, 22], ⟨127, true, (53821/500000)⟩⟩, ⟨.polynomial 10, [99, 62, 95, 79, 34], ⟨235, true, (6831/40000)⟩⟩, ⟨.polynomial 11, [3, 67, 80, 69, 14], ⟨234, true, (12131/100000)⟩⟩, ⟨.polynomial 12, [66, 59, 63, 62, 14], ⟨357, true, (65589/500000)⟩⟩, ⟨.polynomial 13, [95, 79, 94, 80, 42], ⟨146, true, (8999/62500)⟩⟩, ⟨.polynomial 14, [2, 0, 80, 72, 28], ⟨346, true, (48219/500000)⟩⟩, ⟨.polynomial 15, [73, 51, 63, 61, 20], ⟨149, true, (72557/500000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (72557/500000)⟩, ⟨346, true, (48219/500000)⟩, ⟨146, true, (8999/62500)⟩, ⟨357, true, (65589/500000)⟩, ⟨234, true, (12131/100000)⟩, ⟨235, true, (6831/40000)⟩, ⟨127, true, (53821/500000)⟩, ⟨29, true, (28409/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [74, 47, 66, 57, 19], ⟨147, true, (145639/1000000)⟩⟩, ⟨.polynomial 17, [71, 48, 67, 13, 20], ⟨157, true, (142881/1000000)⟩⟩, ⟨.polynomial 18, [67, 54, 66, 14, 23], ⟨189, true, (42779/250000)⟩⟩, ⟨.polynomial 19, [14, 71, 95, 88, 30], ⟨38, true, (61383/500000)⟩⟩, ⟨.polynomial 20, [96, 50, 13, 55, 20], ⟨68, true, (4961/40000)⟩⟩, ⟨.polynomial 21, [68, 20, 81, 19, 89, 101, 41], ⟨237, true, (57237/500000)⟩⟩, ⟨.polynomial 22, [72, 101, 53, 20, 71, 102, 43], ⟨378, true, (62281/500000)⟩⟩, ⟨.polynomial 23, [22, 76, 89, 108, 104, 12, 31], ⟨26, true, (13841/62500)⟩⟩]
def state2 : List Endpoint := [⟨26, true, (13841/62500)⟩, ⟨378, true, (62281/500000)⟩, ⟨237, true, (57237/500000)⟩, ⟨68, true, (4961/40000)⟩, ⟨38, true, (61383/500000)⟩, ⟨189, true, (42779/250000)⟩, ⟨157, true, (142881/1000000)⟩, ⟨147, true, (145639/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [90, 11, 64, 13, 89, 77, 32], ⟨267, true, (123627/1000000)⟩⟩, ⟨.polynomial 25, [13, 59, 89, 78, 93, 70, 31], ⟨256, true, (65271/500000)⟩⟩, ⟨.polynomial 26, [23, 57, 103, 67, 106, 22, 44], ⟨457, true, (15683/125000)⟩⟩, ⟨.polynomial 27, [105, 58, 99, 23, 104, 59, 45], ⟨567, true, (1544/15625)⟩⟩, ⟨.polynomial 28, [93, 9, 88, 69, 92, 59, 38], ⟨479, true, (42949/250000)⟩⟩, ⟨.polynomial 29, [92, 10, 89, 25, 91, 60, 39], ⟨579, true, (12161/125000)⟩⟩, ⟨.polynomial 30, [115, 60, 82, 102, 10, 2, 49], ⟨367, true, (52619/500000)⟩⟩, ⟨.polynomial 31, [15, 6, 92, 71, 95, 64, 45], ⟨679, true, (108429/1000000)⟩⟩]
def state3 : List Endpoint := [⟨679, true, (108429/1000000)⟩, ⟨367, true, (52619/500000)⟩, ⟨579, true, (12161/125000)⟩, ⟨479, true, (42949/250000)⟩, ⟨567, true, (1544/15625)⟩, ⟨457, true, (15683/125000)⟩, ⟨256, true, (65271/500000)⟩, ⟨267, true, (123627/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨679, true, (108429/1000000)⟩, ⟨367, true, (52619/500000)⟩, ⟨579, true, (12161/125000)⟩, ⟨479, true, (42949/250000)⟩, ⟨457, true, (15683/125000)⟩, ⟨256, true, (65271/500000)⟩, ⟨267, true, (123627/1000000)⟩, ⟨26, true, (13841/62500)⟩, ⟨378, true, (62281/500000)⟩, ⟨237, true, (57237/500000)⟩, ⟨68, true, (4961/40000)⟩, ⟨157, true, (142881/1000000)⟩, ⟨147, true, (145639/1000000)⟩, ⟨149, true, (72557/500000)⟩, ⟨346, true, (48219/500000)⟩, ⟨146, true, (8999/62500)⟩, ⟨234, true, (12131/100000)⟩, ⟨235, true, (6831/40000)⟩, ⟨127, true, (53821/500000)⟩, ⟨29, true, (28409/250000)⟩, ⟨37, true, (72379/500000)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨139, false, (535822009229/1000000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨358, false, (437029/1000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨245, false, (626508604327/1000000000000)⟩, ⟨239, false, (660719/1000000)⟩, ⟨89, false, (859327/1000000)⟩, ⟨58, false, (859327/1000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨14, false, (359327/500000)⟩, ⟨45, false, (310792736321/500000000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨35, false, (790127/1000000)⟩, ⟨34, false, (22702082583/31250000000)⟩, ⟨12, false, (83909681713/250000000000)⟩, ⟨25, false, (624317402111/1000000000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (192817/1000000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨349, true, (413794613099/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (52277751243/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (218551480473/1000000000000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 33, 34, 35, 36, 38, 39, 40, 41, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 98, 99, 101, 103, 104, 105, 106, 107, 108, 109, 112, 113, 116, 117, 119, 121] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [68, 48, 57, 1, 64, 53, 26], ⟨567, true, (29623/250000)⟩⟩, ⟨.polynomial 33, [14, 9, 60, 52, 66, 47, 27], ⟨789, true, (40957/250000)⟩⟩, ⟨.polynomial 34, [9, 86, 75], ⟨24, true, (12733/31250)⟩⟩, ⟨.polynomial 35, [86, 85, 7], ⟨45, true, (38933/125000)⟩⟩, ⟨.polynomial 36, [87, 83, 16], ⟨14, true, (331639/1000000)⟩⟩, ⟨.polynomial 37, [89, 15, 57], ⟨48, true, (12401/40000)⟩⟩, ⟨.polynomial 38, [89, 82, 9], ⟨49, true, (89449/250000)⟩⟩, ⟨.polynomial 39, [89, 84, 6], ⟨56, true, (76123/250000)⟩⟩]
def state4 : List Endpoint := [⟨56, true, (76123/250000)⟩, ⟨49, true, (89449/250000)⟩, ⟨48, true, (12401/40000)⟩, ⟨14, true, (331639/1000000)⟩, ⟨45, true, (38933/125000)⟩, ⟨24, true, (12733/31250)⟩, ⟨789, true, (40957/250000)⟩, ⟨567, true, (29623/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [17, 77, 66], ⟨239, true, (150237/500000)⟩⟩, ⟨.polynomial 41, [82, 14, 65], ⟨245, true, (158271/500000)⟩⟩, ⟨.polynomial 42, [83, 16, 63], ⟨247, true, (309627/1000000)⟩⟩, ⟨.polynomial 43, [82, 80, 13], ⟨259, true, (35411/125000)⟩⟩, ⟨.polynomial 44, [30, 18, 60], ⟨126, true, (324269/1000000)⟩⟩, ⟨.polynomial 45, [27, 76, 69], ⟨345, true, (141219/500000)⟩⟩, ⟨.polynomial 46, [74, 15, 62], ⟨136, true, (145619/500000)⟩⟩, ⟨.polynomial 47, [75, 23, 61], ⟨138, true, (155281/500000)⟩⟩]
def state5 : List Endpoint := [⟨138, true, (155281/500000)⟩, ⟨136, true, (145619/500000)⟩, ⟨345, true, (141219/500000)⟩, ⟨126, true, (324269/1000000)⟩, ⟨259, true, (35411/125000)⟩, ⟨247, true, (309627/1000000)⟩, ⟨245, true, (158271/500000)⟩, ⟨239, true, (150237/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [31, 68, 63], ⟨148, true, (5156/15625)⟩⟩, ⟨.polynomial 49, [16, 66, 62], ⟨578, true, (76123/250000)⟩⟩, ⟨.polynomial 50, [9, 40], ⟨123, true, (143093/1000000)⟩⟩, ⟨.polynomial 51, [7, 62], ⟨59, true, (55201/500000)⟩⟩, ⟨.polynomial 52, [15, 58], ⟨15, true, (130131/1000000)⟩⟩, ⟨.polynomial 53, [3, 45], ⟨357, true, (43603/250000)⟩⟩, ⟨.polynomial 54, [89], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 55, [9], ⟨135, false, (358781/500000)⟩⟩]
def state6 : List Endpoint := [⟨135, false, (358781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨357, true, (43603/250000)⟩, ⟨15, true, (130131/1000000)⟩, ⟨59, true, (55201/500000)⟩, ⟨123, true, (143093/1000000)⟩, ⟨578, true, (76123/250000)⟩, ⟨148, true, (5156/15625)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [68, 97, 108, 31, 66, 61], ⟨16, false, (55563/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [69, 98, 109, 32, 112, 56], ⟨126, false, (116987/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [70, 99, 110, 33, 45, 56], ⟨269, false, (596117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [71, 100, 111, 34, 22, 101], ⟨146, true, (151773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [72, 101, 112, 35, 21, 100], ⟨469, true, (38911/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [73, 102, 113, 36, 9, 17, 83], ⟨569, true, (123733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 8, 112, 50, 108, 89, 80], ⟨179, true, (28723/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [70, 89, 107, 51, 27, 17, 85], ⟨457, true, (144891/1000000)⟩⟩]
def state7 : List Endpoint := [⟨457, true, (144891/1000000)⟩, ⟨179, true, (28723/250000)⟩, ⟨569, true, (123733/1000000)⟩, ⟨469, true, (38911/250000)⟩, ⟨146, true, (151773/1000000)⟩, ⟨269, false, (596117/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨16, false, (55563/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [71, 90, 108, 52, 24, 95, 2], ⟨567, true, (12599/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [71, 1, 115, 116, 27, 114], ⟨78, true, (150219/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [72, 2, 116, 117, 78, 66], ⟨247, false, (534143/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, true⟩, [73, 3, 117, 118, 76, 62], ⟨347, false, (57447/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [74, 4, 118, 119, 71, 91], ⟨578, false, (588273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [72, 86, 47, 29, 125, 54, 112], ⟨236, true, (4169/40000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [13, 86, 115, 117, 31, 51, 9], ⟨479, true, (91237/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [73, 37, 115, 5, 127, 114, 30], ⟨237, true, (32317/250000)⟩⟩]
def state8 : List Endpoint := [⟨237, true, (32317/250000)⟩, ⟨479, true, (91237/500000)⟩, ⟨236, true, (4169/40000)⟩, ⟨578, false, (588273/1000000)⟩, ⟨347, false, (57447/100000)⟩, ⟨247, false, (534143/1000000)⟩, ⟨78, true, (150219/1000000)⟩, ⟨567, true, (12599/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨237, true, (32317/250000)⟩, ⟨479, true, (91237/500000)⟩, ⟨236, true, (4169/40000)⟩, ⟨578, false, (588273/1000000)⟩, ⟨347, false, (57447/100000)⟩, ⟨247, false, (534143/1000000)⟩, ⟨567, true, (12599/100000)⟩, ⟨179, true, (28723/250000)⟩, ⟨469, true, (38911/250000)⟩, ⟨146, true, (151773/1000000)⟩, ⟨269, false, (596117/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨135, false, (358781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨357, true, (43603/250000)⟩, ⟨15, true, (130131/1000000)⟩, ⟨123, true, (143093/1000000)⟩, ⟨148, true, (5156/15625)⟩, ⟨138, true, (155281/500000)⟩, ⟨136, true, (145619/500000)⟩, ⟨345, true, (141219/500000)⟩, ⟨126, true, (324269/1000000)⟩, ⟨259, true, (35411/125000)⟩, ⟨247, true, (309627/1000000)⟩, ⟨245, true, (158271/500000)⟩, ⟨24, true, (12733/31250)⟩, ⟨679, true, (108429/1000000)⟩, ⟨256, true, (65271/500000)⟩, ⟨267, true, (123627/1000000)⟩, ⟨157, true, (142881/1000000)⟩, ⟨147, true, (145639/1000000)⟩, ⟨149, true, (72557/500000)⟩, ⟨234, true, (12131/100000)⟩, ⟨235, true, (6831/40000)⟩, ⟨127, true, (53821/500000)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨358, false, (437029/1000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨245, false, (626508604327/1000000000000)⟩, ⟨239, false, (660719/1000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨45, false, (310792736321/500000000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨35, false, (790127/1000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (192817/1000000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (52277751243/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (218551480473/1000000000000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 37, 40, 45, 46, 51, 52, 53, 56, 57, 58, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 78, 79, 80, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 104, 106, 107, 109, 110, 111, 112, 113, 114, 115, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [46, 64, 72, 0, 24, 20, 61], ⟨457, true, (151129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [46, 63, 28, 77, 79, 71, 68], ⟨368, true, (12061/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [46, 11, 23, 78, 34, 73], ⟨346, true, (97549/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [47, 33, 37, 26, 81, 73, 21], ⟨378, true, (21527/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [48, 34, 38, 27, 26, 65, 61], ⟨579, true, (125589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [10, 65, 33, 81, 27, 66, 0], ⟨569, true, (26361/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [49, 7, 78, 29, 83, 79], ⟨127, true, (111321/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [49, 36, 0, 81, 9, 75, 26], ⟨367, true, (11991/100000)⟩⟩]
def state9 : List Endpoint := [⟨367, true, (11991/100000)⟩, ⟨127, true, (111321/1000000)⟩, ⟨569, true, (26361/200000)⟩, ⟨579, true, (125589/1000000)⟩, ⟨378, true, (21527/125000)⟩, ⟨346, true, (97549/1000000)⟩, ⟨368, true, (12061/100000)⟩, ⟨457, true, (151129/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [19, 63, 36, 1, 83, 39, 16], ⟨479, true, (117193/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [20, 64, 37, 2, 31, 66, 3], ⟨579, true, (130639/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [20, 36, 82, 38, 98, 91, 90], ⟨17, true, (122017/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [51, 73, 79, 8, 11, 34, 85], ⟨267, true, (2294/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [52, 74, 80, 9, 76, 3, 2], ⟨679, true, (4109/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [17, 73, 5, 10, 82, 76, 42], ⟨156, true, (218559/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,4, true⟩, [50, 67, 10, 79, 53, 84], ⟨347, false, (560863/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [51, 68, 11, 80, 86, 32], ⟨147, true, (15327/100000)⟩⟩]
def state10 : List Endpoint := [⟨147, true, (15327/100000)⟩, ⟨347, false, (560863/1000000)⟩, ⟨156, true, (218559/1000000)⟩, ⟨679, true, (4109/31250)⟩, ⟨267, true, (2294/15625)⟩, ⟨17, true, (122017/1000000)⟩, ⟨579, true, (130639/1000000)⟩, ⟨479, true, (117193/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [19, 68, 72, 22, 49, 16, 94], ⟨236, true, (111029/1000000)⟩⟩, ⟨.polynomial 56, [77, 4], ⟨249, true, (365669/500000)⟩⟩, ⟨.polynomial 1, [104, 103, 15], ⟨34, true, (4091/10000)⟩⟩, ⟨.polynomial 2, [103, 102, 18], ⟨45, true, (337129/1000000)⟩⟩, ⟨.polynomial 57, [104, 9, 4], ⟨14, true, (368287/1000000)⟩⟩, ⟨.polynomial 58, [104, 100, 27], ⟨56, true, (31199/100000)⟩⟩, ⟨.polynomial 59, [11, 101, 77], ⟨16, true, (308017/1000000)⟩⟩, ⟨.polynomial 60, [23, 95, 87], ⟨239, true, (78817/250000)⟩⟩]
def state11 : List Endpoint := [⟨239, true, (78817/250000)⟩, ⟨16, true, (308017/1000000)⟩, ⟨56, true, (31199/100000)⟩, ⟨14, true, (368287/1000000)⟩, ⟨45, true, (337129/1000000)⟩, ⟨34, true, (4091/10000)⟩, ⟨249, true, (365669/500000)⟩, ⟨236, true, (111029/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [100, 12, 84], ⟨247, true, (20801/62500)⟩⟩, ⟨.polynomial 62, [68, 0, 97], ⟨479, false, (55597/125000)⟩⟩, ⟨.polynomial 63, [100, 98, 16], ⟨259, true, (316639/1000000)⟩⟩, ⟨.polynomial 64, [24, 95, 89], ⟨345, true, (283549/1000000)⟩⟩, ⟨.polynomial 65, [25, 20, 88], ⟨347, true, (310459/1000000)⟩⟩, ⟨.polynomial 66, [97, 27, 85], ⟨358, true, (30661/100000)⟩⟩, ⟨.polynomial 67, [95, 22, 85], ⟨136, true, (30591/100000)⟩⟩, ⟨.polynomial 68, [96, 27, 84], ⟨138, true, (44777/125000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (44777/125000)⟩, ⟨136, true, (30591/100000)⟩, ⟨358, true, (30661/100000)⟩, ⟨347, true, (310459/1000000)⟩, ⟨345, true, (283549/1000000)⟩, ⟨259, true, (316639/1000000)⟩, ⟨479, false, (55597/125000)⟩, ⟨247, true, (20801/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨138, true, (44777/125000)⟩, ⟨136, true, (30591/100000)⟩, ⟨358, true, (30661/100000)⟩, ⟨347, true, (310459/1000000)⟩, ⟨345, true, (283549/1000000)⟩, ⟨259, true, (316639/1000000)⟩, ⟨479, false, (55597/125000)⟩, ⟨247, true, (20801/62500)⟩, ⟨239, true, (78817/250000)⟩, ⟨16, true, (308017/1000000)⟩, ⟨56, true, (31199/100000)⟩, ⟨14, true, (368287/1000000)⟩, ⟨45, true, (337129/1000000)⟩, ⟨34, true, (4091/10000)⟩, ⟨249, true, (365669/500000)⟩, ⟨236, true, (111029/1000000)⟩, ⟨347, false, (560863/1000000)⟩, ⟨156, true, (218559/1000000)⟩, ⟨679, true, (4109/31250)⟩, ⟨17, true, (122017/1000000)⟩, ⟨479, true, (117193/500000)⟩, ⟨569, true, (26361/200000)⟩, ⟨578, false, (588273/1000000)⟩, ⟨247, false, (534143/1000000)⟩, ⟨567, true, (12599/100000)⟩, ⟨179, true, (28723/250000)⟩, ⟨146, true, (151773/1000000)⟩, ⟨269, false, (596117/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨135, false, (358781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨357, true, (43603/250000)⟩, ⟨15, true, (130131/1000000)⟩, ⟨123, true, (143093/1000000)⟩, ⟨245, true, (158271/500000)⟩, ⟨24, true, (12733/31250)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨358, false, (437029/1000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨245, false, (626508604327/1000000000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨45, false, (310792736321/500000000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨35, false, (790127/1000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (192817/1000000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (52277751243/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (218551480473/1000000000000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 26, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 56, 57, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [64, 63, 25], ⟨139, true, (75223/250000)⟩⟩, ⟨.polynomial 70, [27, 60, 55], ⟨148, true, (337773/1000000)⟩⟩, ⟨.polynomial 3, [19, 58, 56], ⟨158, true, (404559/1000000)⟩⟩, ⟨.polynomial 71, [27, 59, 55], ⟨578, true, (31199/100000)⟩⟩, ⟨.polynomial 5, [17, 83, 87, 84, 52], ⟨37, true, (72719/500000)⟩⟩, ⟨.polynomial 8, [40, 76, 89, 19, 50], ⟨29, true, (130079/1000000)⟩⟩, ⟨.polynomial 11, [39, 74, 81, 75, 43], ⟨234, true, (7831/62500)⟩⟩, ⟨.polynomial 72, [82, 72, 15, 9, 43], ⟨235, true, (182971/1000000)⟩⟩]
def state13 : List Endpoint := [⟨235, true, (182971/1000000)⟩, ⟨234, true, (7831/62500)⟩, ⟨29, true, (130079/1000000)⟩, ⟨37, true, (72719/500000)⟩, ⟨578, true, (31199/100000)⟩, ⟨158, true, (404559/1000000)⟩, ⟨148, true, (337773/1000000)⟩, ⟨139, true, (75223/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [20, 81, 89, 42, 59], ⟨456, true, (9673/100000)⟩⟩, ⟨.polynomial 13, [20, 82, 90, 83, 60], ⟨146, true, (39299/250000)⟩⟩, ⟨.polynomial 14, [3, 0, 83, 79, 55], ⟨346, true, (4953/50000)⟩⟩, ⟨.polynomial 74, [23, 68, 43, 72, 41], ⟨59, true, (14201/100000)⟩⟩, ⟨.polynomial 75, [16, 69, 79, 73, 42], ⟨359, true, (10291/40000)⟩⟩, ⟨.polynomial 15, [82, 70, 12, 75, 42], ⟨149, true, (165269/1000000)⟩⟩, ⟨.polynomial 16, [83, 67, 78, 12, 51], ⟨147, true, (38609/250000)⟩⟩, ⟨.polynomial 17, [82, 68, 79, 12, 52], ⟨157, true, (7241/50000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (7241/50000)⟩, ⟨147, true, (38609/250000)⟩, ⟨149, true, (165269/1000000)⟩, ⟨359, true, (10291/40000)⟩, ⟨59, true, (14201/100000)⟩, ⟨346, true, (4953/50000)⟩, ⟨146, true, (39299/250000)⟩, ⟨456, true, (9673/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [23, 79, 86, 19, 22], ⟨237, true, (16813/125000)⟩⟩, ⟨.polynomial 77, [24, 42, 87, 2, 23], ⟨127, true, (59131/500000)⟩⟩, ⟨.polynomial 78, [12, 4, 95, 32, 65], ⟨129, true, (2781/25000)⟩⟩, ⟨.polynomial 79, [9, 89, 74, 33, 79, 0, 46], ⟨147, true, (77987/500000)⟩⟩, ⟨.polynomial 23, [55, 86, 93, 103, 101, 12, 61], ⟨26, true, (245443/1000000)⟩⟩, ⟨.polynomial 24, [94, 52, 81, 13, 28, 87, 62], ⟨267, true, (73437/500000)⟩⟩, ⟨.polynomial 25, [15, 43, 36, 88, 30, 13, 61], ⟨256, true, (147543/1000000)⟩⟩, ⟨.polynomial 80, [58, 48, 34, 93, 107, 43, 68], ⟨79, true, (120961/1000000)⟩⟩]
def state15 : List Endpoint := [⟨79, true, (120961/1000000)⟩, ⟨256, true, (147543/1000000)⟩, ⟨267, true, (73437/500000)⟩, ⟨26, true, (245443/1000000)⟩, ⟨147, true, (77987/500000)⟩, ⟨129, true, (2781/25000)⟩, ⟨127, true, (59131/500000)⟩, ⟨237, true, (16813/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 34, [3, 105, 97], ⟨24, true, (431443/1000000)⟩⟩, ⟨.polynomial 36, [105, 44, 5], ⟨14, true, (370991/1000000)⟩⟩, ⟨.polynomial 38, [106, 2, 46], ⟨49, true, (448347/1000000)⟩⟩, ⟨.polynomial 40, [10, 97, 90], ⟨239, true, (40063/125000)⟩⟩, ⟨.polynomial 41, [101, 5, 19], ⟨245, true, (337273/1000000)⟩⟩, ⟨.polynomial 42, [102, 7, 89], ⟨247, true, (166437/500000)⟩⟩, ⟨.polynomial 44, [12, 8, 85], ⟨126, true, (44767/125000)⟩⟩, ⟨.polynomial 45, [20, 97, 22], ⟨345, true, (28879/100000)⟩⟩]
def state16 : List Endpoint := [⟨345, true, (28879/100000)⟩, ⟨126, true, (44767/125000)⟩, ⟨247, true, (166437/500000)⟩, ⟨245, true, (337273/1000000)⟩, ⟨239, true, (40063/125000)⟩, ⟨49, true, (448347/1000000)⟩, ⟨14, true, (370991/1000000)⟩, ⟨24, true, (431443/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 81, [90, 55], ⟨248, true, (33331/250000)⟩⟩, ⟨.polynomial 53, [29, 71], ⟨357, true, (89353/500000)⟩⟩, ⟨.polynomial 55, [2], ⟨135, false, (71121/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [86, 108, 116, 14, 29, 79], ⟨269, false, (148421/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [87, 109, 117, 15, 48, 7], ⟨456, true, (99797/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [88, 110, 118, 16, 11, 111], ⟨146, true, (157597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [89, 111, 119, 17, 11, 52], ⟨469, true, (174569/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [90, 112, 120, 18, 27, 44, 100], ⟨569, true, (66673/500000)⟩⟩]
def state17 : List Endpoint := [⟨569, true, (66673/500000)⟩, ⟨469, true, (174569/1000000)⟩, ⟨146, true, (157597/1000000)⟩, ⟨456, true, (99797/1000000)⟩, ⟨269, false, (148421/250000)⟩, ⟨135, false, (71121/100000)⟩, ⟨357, true, (89353/500000)⟩, ⟨248, true, (33331/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨569, true, (66673/500000)⟩, ⟨469, true, (174569/1000000)⟩, ⟨146, true, (157597/1000000)⟩, ⟨456, true, (99797/1000000)⟩, ⟨269, false, (148421/250000)⟩, ⟨135, false, (71121/100000)⟩, ⟨357, true, (89353/500000)⟩, ⟨248, true, (33331/250000)⟩, ⟨126, true, (44767/125000)⟩, ⟨247, true, (166437/500000)⟩, ⟨245, true, (337273/1000000)⟩, ⟨239, true, (40063/125000)⟩, ⟨24, true, (431443/1000000)⟩, ⟨79, true, (120961/1000000)⟩, ⟨256, true, (147543/1000000)⟩, ⟨267, true, (73437/500000)⟩, ⟨147, true, (77987/500000)⟩, ⟨129, true, (2781/25000)⟩, ⟨127, true, (59131/500000)⟩, ⟨157, true, (7241/50000)⟩, ⟨149, true, (165269/1000000)⟩, ⟨359, true, (10291/40000)⟩, ⟨235, true, (182971/1000000)⟩, ⟨234, true, (7831/62500)⟩, ⟨37, true, (72719/500000)⟩, ⟨139, true, (75223/250000)⟩, ⟨138, true, (44777/125000)⟩, ⟨136, true, (30591/100000)⟩, ⟨358, true, (30661/100000)⟩, ⟨259, true, (316639/1000000)⟩, ⟨16, true, (308017/1000000)⟩, ⟨56, true, (31199/100000)⟩, ⟨249, true, (365669/500000)⟩, ⟨236, true, (111029/1000000)⟩, ⟨347, false, (560863/1000000)⟩, ⟨679, true, (4109/31250)⟩, ⟨479, true, (117193/500000)⟩, ⟨578, false, (588273/1000000)⟩, ⟨247, false, (534143/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨358, false, (437029/1000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨245, false, (626508604327/1000000000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨45, false, (310792736321/500000000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨35, false, (790127/1000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (218551480473/1000000000000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 22, 24, 26, 27, 32, 33, 35, 39, 40, 41, 42, 45, 49, 50, 54, 55, 56, 58, 60, 62, 63, 68, 70, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 6, 82, 24, 80, 25, 62], ⟨179, true, (117469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [55, 69, 14, 25, 32, 71, 1], ⟨567, true, (25777/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [53, 5, 16, 78, 80, 74, 30], ⟨368, true, (31177/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [53, 5, 11, 79, 26, 76], ⟨346, true, (99119/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [54, 20, 22, 13, 82, 76, 30], ⟨378, true, (196817/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [55, 21, 23, 14, 34, 71, 67], ⟨579, true, (134019/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [44, 71, 21, 82, 35, 72, 0], ⟨569, true, (139079/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [56, 43, 81, 16, 30, 18], ⟨237, true, (13593/100000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (13593/100000)⟩, ⟨569, true, (139079/1000000)⟩, ⟨579, true, (134019/1000000)⟩, ⟨378, true, (196817/1000000)⟩, ⟨346, true, (99119/1000000)⟩, ⟨368, true, (31177/250000)⟩, ⟨567, true, (25777/200000)⟩, ⟨179, true, (117469/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [56, 27, 26, 83, 41, 78, 35], ⟨367, true, (24619/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [48, 69, 24, 27, 19, 76, 12], ⟨457, true, (157599/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [49, 70, 25, 28, 42, 30, 11], ⟨479, true, (257149/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [50, 71, 26, 29, 40, 73, 4], ⟨579, true, (137873/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [16, 47, 86, 27, 99, 42, 92], ⟨17, true, (63341/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [59, 16, 83, 9, 5, 22, 88], ⟨267, true, (19231/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [60, 17, 84, 10, 82, 3, 2], ⟨679, true, (34527/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [49, 80, 6, 11, 86, 82, 34], ⟨156, true, (55449/250000)⟩⟩]
def state19 : List Endpoint := [⟨156, true, (55449/250000)⟩, ⟨679, true, (34527/250000)⟩, ⟨267, true, (19231/125000)⟩, ⟨17, true, (63341/500000)⟩, ⟨579, true, (137873/1000000)⟩, ⟨479, true, (257149/1000000)⟩, ⟨457, true, (157599/1000000)⟩, ⟨367, true, (24619/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [53, 73, 77, 14, 38, 8, 94], ⟨236, true, (11401/100000)⟩⟩, ⟨.polynomial 56, [82, 2], ⟨249, true, (368979/500000)⟩⟩, ⟨.polynomial 1, [103, 102, 14], ⟨34, true, (41067/100000)⟩⟩, ⟨.polynomial 2, [102, 101, 9], ⟨45, true, (343599/1000000)⟩⟩, ⟨.polynomial 57, [103, 7, 36], ⟨14, true, (46957/125000)⟩⟩, ⟨.polynomial 58, [103, 100, 19], ⟨56, true, (62977/200000)⟩⟩, ⟨.polynomial 59, [9, 101, 82], ⟨16, true, (156341/500000)⟩⟩, ⟨.polynomial 60, [15, 97, 91], ⟨239, true, (32193/100000)⟩⟩]
def state20 : List Endpoint := [⟨239, true, (32193/100000)⟩, ⟨16, true, (156341/500000)⟩, ⟨56, true, (62977/200000)⟩, ⟨14, true, (46957/125000)⟩, ⟨45, true, (343599/1000000)⟩, ⟨34, true, (41067/100000)⟩, ⟨249, true, (368979/500000)⟩, ⟨236, true, (11401/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨239, true, (32193/100000)⟩, ⟨16, true, (156341/500000)⟩, ⟨56, true, (62977/200000)⟩, ⟨14, true, (46957/125000)⟩, ⟨45, true, (343599/1000000)⟩, ⟨34, true, (41067/100000)⟩, ⟨249, true, (368979/500000)⟩, ⟨236, true, (11401/100000)⟩, ⟨156, true, (55449/250000)⟩, ⟨679, true, (34527/250000)⟩, ⟨267, true, (19231/125000)⟩, ⟨17, true, (63341/500000)⟩, ⟨579, true, (137873/1000000)⟩, ⟨479, true, (257149/1000000)⟩, ⟨367, true, (24619/200000)⟩, ⟨569, true, (139079/1000000)⟩, ⟨378, true, (196817/1000000)⟩, ⟨346, true, (99119/1000000)⟩, ⟨368, true, (31177/250000)⟩, ⟨179, true, (117469/1000000)⟩, ⟨456, true, (99797/1000000)⟩, ⟨269, false, (148421/250000)⟩, ⟨135, false, (71121/100000)⟩, ⟨248, true, (33331/250000)⟩, ⟨24, true, (431443/1000000)⟩, ⟨256, true, (147543/1000000)⟩, ⟨147, true, (77987/500000)⟩, ⟨129, true, (2781/25000)⟩, ⟨359, true, (10291/40000)⟩, ⟨347, false, (560863/1000000)⟩, ⟨578, false, (588273/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨358, false, (437029/1000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨245, false, (626508604327/1000000000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨45, false, (310792736321/500000000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨35, false, (790127/1000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21, 23, 27, 28, 29, 31, 36, 38, 40, 41, 45, 58, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 82, [68, 25, 20], ⟨245, true, (17017/50000)⟩⟩, ⟨.polynomial 61, [69, 11, 58], ⟨247, true, (42481/125000)⟩⟩, ⟨.polynomial 62, [43, 68, 15], ⟨247, false, (520443/1000000)⟩⟩, ⟨.polynomial 62, [44, 1, 69], ⟨479, false, (27359/62500)⟩⟩, ⟨.polynomial 63, [71, 70, 16], ⟨259, true, (323873/1000000)⟩⟩, ⟨.polynomial 64, [22, 67, 25], ⟨345, true, (72979/250000)⟩⟩, ⟨.polynomial 65, [23, 20, 63], ⟨347, true, (157607/500000)⟩⟩, ⟨.polynomial 66, [69, 25, 60], ⟨358, true, (77677/250000)⟩⟩]
def state21 : List Endpoint := [⟨358, true, (77677/250000)⟩, ⟨347, true, (157607/500000)⟩, ⟨345, true, (72979/250000)⟩, ⟨259, true, (323873/1000000)⟩, ⟨479, false, (27359/62500)⟩, ⟨247, false, (520443/1000000)⟩, ⟨247, true, (42481/125000)⟩, ⟨245, true, (17017/50000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 67, [69, 22, 60], ⟨136, true, (61819/200000)⟩⟩, ⟨.polynomial 68, [70, 25, 59], ⟨138, true, (382817/1000000)⟩⟩, ⟨.polynomial 69, [71, 70, 29], ⟨139, true, (303469/1000000)⟩⟩, ⟨.polynomial 3, [19, 64, 62], ⟨158, true, (101949/250000)⟩⟩, ⟨.polynomial 5, [17, 86, 89, 87, 57], ⟨37, true, (145673/1000000)⟩⟩, ⟨.polynomial 8, [37, 40, 91, 19, 55], ⟨29, true, (17143/125000)⟩⟩, ⟨.polynomial 83, [84, 20, 14, 37, 53], ⟨234, true, (32033/250000)⟩⟩, ⟨.polynomial 72, [85, 43, 15, 7, 48], ⟨235, true, (19791/100000)⟩⟩]
def state22 : List Endpoint := [⟨235, true, (19791/100000)⟩, ⟨234, true, (32033/250000)⟩, ⟨29, true, (17143/125000)⟩, ⟨37, true, (145673/1000000)⟩, ⟨158, true, (101949/250000)⟩, ⟨139, true, (303469/1000000)⟩, ⟨138, true, (382817/1000000)⟩, ⟨136, true, (61819/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 73, [20, 84, 92, 15, 64], ⟨456, true, (101209/1000000)⟩⟩, ⟨.polynomial 13, [20, 85, 93, 86, 65], ⟨146, true, (158287/1000000)⟩⟩, ⟨.polynomial 14, [3, 0, 86, 83, 60], ⟨346, true, (24937/250000)⟩⟩, ⟨.polynomial 75, [13, 73, 82, 77, 51], ⟨359, true, (129909/500000)⟩⟩, ⟨.polynomial 15, [85, 74, 9, 79, 42], ⟨149, true, (41849/250000)⟩⟩, ⟨.polynomial 17, [84, 71, 82, 9, 55], ⟨157, true, (29061/200000)⟩⟩, ⟨.polynomial 76, [20, 82, 88, 15, 18], ⟨237, true, (139169/1000000)⟩⟩, ⟨.polynomial 77, [21, 42, 89, 49, 19], ⟨127, true, (24867/200000)⟩⟩]
def state23 : List Endpoint := [⟨127, true, (24867/200000)⟩, ⟨237, true, (139169/1000000)⟩, ⟨157, true, (29061/200000)⟩, ⟨149, true, (41849/250000)⟩, ⟨359, true, (129909/500000)⟩, ⟨346, true, (24937/250000)⟩, ⟨146, true, (158287/1000000)⟩, ⟨456, true, (101209/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 78, [10, 3, 96, 30, 68], ⟨129, true, (56909/500000)⟩⟩, ⟨.polynomial 79, [7, 91, 77, 31, 82, 0, 46], ⟨147, true, (6329/40000)⟩⟩, ⟨.polynomial 23, [50, 88, 94, 103, 102, 10, 64], ⟨26, true, (253727/1000000)⟩⟩, ⟨.polynomial 25, [12, 42, 33, 89, 27, 10, 63], ⟨256, true, (38171/250000)⟩⟩, ⟨.polynomial 80, [52, 47, 31, 94, 106, 41, 70], ⟨79, true, (32201/250000)⟩⟩, ⟨.polynomial 34, [2, 105, 97], ⟨24, true, (439727/1000000)⟩⟩, ⟨.polynomial 36, [105, 41, 4], ⟨14, true, (377907/1000000)⟩⟩, ⟨.polynomial 38, [106, 2, 44], ⟨49, true, (478953/1000000)⟩⟩]
def state24 : List Endpoint := [⟨49, true, (478953/1000000)⟩, ⟨14, true, (377907/1000000)⟩, ⟨24, true, (439727/1000000)⟩, ⟨79, true, (32201/250000)⟩, ⟨256, true, (38171/250000)⟩, ⟨26, true, (253727/1000000)⟩, ⟨147, true, (6329/40000)⟩, ⟨129, true, (56909/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 40, [9, 98, 92], ⟨239, true, (325169/1000000)⟩⟩, ⟨.polynomial 41, [101, 5, 16], ⟨245, true, (346893/1000000)⟩⟩, ⟨.polynomial 44, [10, 44, 86], ⟨126, true, (371183/1000000)⟩⟩, ⟨.polynomial 45, [16, 97, 18], ⟨345, true, (293957/1000000)⟩⟩, ⟨.polynomial 84, [17, 50, 93], ⟨347, true, (315843/1000000)⟩⟩, ⟨.polynomial 81, [92, 34], ⟨248, true, (137061/1000000)⟩⟩, ⟨.polynomial 85, [1, 76], ⟨357, true, (180913/1000000)⟩⟩, ⟨.polynomial 55, [3], ⟨135, false, (706043/1000000)⟩⟩]
def state25 : List Endpoint := [⟨135, false, (706043/1000000)⟩, ⟨357, true, (180913/1000000)⟩, ⟨248, true, (137061/1000000)⟩, ⟨347, true, (315843/1000000)⟩, ⟨345, true, (293957/1000000)⟩, ⟨126, true, (371183/1000000)⟩, ⟨245, true, (346893/1000000)⟩, ⟨239, true, (325169/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [88, 108, 116, 13, 26, 81], ⟨269, false, (296319/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [89, 109, 117, 14, 45, 7], ⟨456, true, (51089/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [90, 110, 118, 15, 11, 111], ⟨146, true, (7931/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [91, 111, 119, 16, 11, 49], ⟨469, true, (90039/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [91, 5, 118, 31, 116, 33, 98], ⟨179, true, (29443/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [91, 105, 16, 32, 47, 107, 60], ⟨567, true, (16301/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [89, 4, 18, 114, 116, 110, 38], ⟨368, true, (31329/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [89, 4, 12, 115, 32, 112], ⟨346, true, (99799/1000000)⟩⟩]
def state26 : List Endpoint := [⟨346, true, (99799/1000000)⟩, ⟨368, true, (31329/250000)⟩, ⟨567, true, (16301/125000)⟩, ⟨179, true, (29443/250000)⟩, ⟨469, true, (90039/500000)⟩, ⟨146, true, (7931/50000)⟩, ⟨456, true, (51089/500000)⟩, ⟨269, false, (296319/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨346, true, (99799/1000000)⟩, ⟨368, true, (31329/250000)⟩, ⟨567, true, (16301/125000)⟩, ⟨179, true, (29443/250000)⟩, ⟨469, true, (90039/500000)⟩, ⟨456, true, (51089/500000)⟩, ⟨269, false, (296319/500000)⟩, ⟨135, false, (706043/1000000)⟩, ⟨248, true, (137061/1000000)⟩, ⟨245, true, (346893/1000000)⟩, ⟨239, true, (325169/1000000)⟩, ⟨24, true, (439727/1000000)⟩, ⟨256, true, (38171/250000)⟩, ⟨147, true, (6329/40000)⟩, ⟨129, true, (56909/500000)⟩, ⟨127, true, (24867/200000)⟩, ⟨157, true, (29061/200000)⟩, ⟨149, true, (41849/250000)⟩, ⟨359, true, (129909/500000)⟩, ⟨235, true, (19791/100000)⟩, ⟨234, true, (32033/250000)⟩, ⟨138, true, (382817/1000000)⟩, ⟨136, true, (61819/200000)⟩, ⟨259, true, (323873/1000000)⟩, ⟨247, false, (520443/1000000)⟩, ⟨247, true, (42481/125000)⟩, ⟨16, true, (156341/500000)⟩, ⟨249, true, (368979/500000)⟩, ⟨236, true, (11401/100000)⟩, ⟨679, true, (34527/250000)⟩, ⟨267, true, (19231/125000)⟩, ⟨579, true, (137873/1000000)⟩, ⟨479, true, (257149/1000000)⟩, ⟨347, false, (560863/1000000)⟩, ⟨578, false, (588273/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨358, false, (437029/1000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨35, false, (790127/1000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 6, 7, 8, 10, 14, 15, 18, 20, 22, 23, 24, 26, 27, 28, 32, 33, 38, 39, 43, 45, 46, 49, 54, 55, 57, 58, 60, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [46, 13, 15, 25, 72, 66, 21], ⟨378, true, (26103/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [25, 60, 31, 71, 24, 61, 32], ⟨569, true, (71137/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [47, 34, 70, 27, 22, 12], ⟨237, true, (140621/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [47, 19, 18, 72, 31, 67, 25], ⟨367, true, (62043/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [39, 58, 34, 19, 13, 65, 9], ⟨457, true, (161457/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [40, 59, 35, 20, 32, 22, 9], ⟨479, true, (130403/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [41, 60, 36, 21, 29, 62, 4], ⟨579, true, (7009/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [13, 36, 75, 37, 87, 33, 81], ⟨17, true, (127473/1000000)⟩⟩]
def state27 : List Endpoint := [⟨17, true, (127473/1000000)⟩, ⟨579, true, (7009/50000)⟩, ⟨479, true, (130403/500000)⟩, ⟨457, true, (161457/1000000)⟩, ⟨367, true, (62043/500000)⟩, ⟨237, true, (140621/1000000)⟩, ⟨569, true, (71137/500000)⟩, ⟨378, true, (26103/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [50, 13, 72, 8, 5, 33, 77], ⟨267, true, (156663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [51, 14, 73, 9, 71, 3, 2], ⟨679, true, (139483/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [43, 69, 6, 10, 75, 71, 26], ⟨156, true, (111077/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [45, 62, 66, 13, 30, 8, 83], ⟨236, true, (117113/1000000)⟩⟩, ⟨.polynomial 56, [71, 2], ⟨249, true, (739333/1000000)⟩⟩, ⟨.polynomial 2, [90, 89, 8], ⟨45, true, (347457/1000000)⟩⟩, ⟨.polynomial 57, [91, 6, 27], ⟨14, true, (189349/500000)⟩⟩, ⟨.polynomial 58, [91, 88, 17], ⟨56, true, (39551/125000)⟩⟩]
def state28 : List Endpoint := [⟨56, true, (39551/125000)⟩, ⟨14, true, (189349/500000)⟩, ⟨45, true, (347457/1000000)⟩, ⟨249, true, (739333/1000000)⟩, ⟨236, true, (117113/1000000)⟩, ⟨156, true, (111077/500000)⟩, ⟨679, true, (139483/1000000)⟩, ⟨267, true, (156663/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 59, [8, 89, 70], ⟨16, true, (313473/1000000)⟩⟩, ⟨.polynomial 60, [14, 85, 79], ⟨239, true, (326621/1000000)⟩⟩, ⟨.polynomial 82, [88, 30, 23], ⟨245, true, (173931/500000)⟩⟩, ⟨.polynomial 61, [89, 10, 78], ⟨247, true, (342663/1000000)⟩⟩, ⟨.polynomial 62, [65, 88, 14], ⟨247, false, (258393/500000)⟩⟩, ⟨.polynomial 62, [66, 1, 89], ⟨479, false, (434929/1000000)⟩⟩, ⟨.polynomial 63, [91, 90, 15], ⟨259, true, (16309/50000)⟩⟩, ⟨.polynomial 64, [23, 87, 28], ⟨345, true, (294977/1000000)⟩⟩]
def state29 : List Endpoint := [⟨345, true, (294977/1000000)⟩, ⟨259, true, (16309/50000)⟩, ⟨479, false, (434929/1000000)⟩, ⟨247, false, (258393/500000)⟩, ⟨247, true, (342663/1000000)⟩, ⟨245, true, (173931/500000)⟩, ⟨239, true, (326621/1000000)⟩, ⟨16, true, (313473/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 65, [24, 20, 83], ⟨347, true, (63377/200000)⟩⟩, ⟨.polynomial 66, [89, 26, 80], ⟨358, true, (77829/250000)⟩⟩, ⟨.polynomial 67, [89, 22, 80], ⟨136, true, (155043/500000)⟩⟩, ⟨.polynomial 68, [90, 26, 79], ⟨138, true, (49353/125000)⟩⟩, ⟨.polynomial 69, [91, 90, 31], ⟨139, true, (75943/250000)⟩⟩, ⟨.polynomial 3, [18, 84, 82], ⟨158, true, (204077/500000)⟩⟩, ⟨.polynomial 8, [41, 44, 110, 17, 76], ⟨29, true, (139711/1000000)⟩⟩, ⟨.polynomial 86, [51, 99, 13, 11, 76], ⟨237, true, (35561/250000)⟩⟩]
def state30 : List Endpoint := [⟨237, true, (35561/250000)⟩, ⟨29, true, (139711/1000000)⟩, ⟨158, true, (204077/500000)⟩, ⟨139, true, (75943/250000)⟩, ⟨138, true, (49353/125000)⟩, ⟨136, true, (155043/500000)⟩, ⟨358, true, (77829/250000)⟩, ⟨347, true, (63377/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 83, [104, 19, 14, 40, 75], ⟨234, true, (130399/1000000)⟩⟩, ⟨.polynomial 72, [105, 51, 15, 7, 70], ⟨235, true, (50233/250000)⟩⟩, ⟨.polynomial 73, [20, 104, 112, 15, 84], ⟨456, true, (102893/1000000)⟩⟩, ⟨.polynomial 13, [20, 105, 113, 106, 85], ⟨146, true, (158737/1000000)⟩⟩, ⟨.polynomial 14, [3, 0, 106, 103, 82], ⟨346, true, (100239/1000000)⟩⟩, ⟨.polynomial 75, [13, 93, 102, 97, 73], ⟨359, true, (65187/250000)⟩⟩, ⟨.polynomial 15, [105, 94, 9, 99, 45], ⟨149, true, (84349/500000)⟩⟩, ⟨.polynomial 17, [104, 91, 102, 9, 77], ⟨157, true, (72679/500000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (72679/500000)⟩, ⟨149, true, (84349/500000)⟩, ⟨359, true, (65187/250000)⟩, ⟨346, true, (100239/1000000)⟩, ⟨146, true, (158737/1000000)⟩, ⟨456, true, (102893/1000000)⟩, ⟨235, true, (50233/250000)⟩, ⟨234, true, (130399/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨157, true, (72679/500000)⟩, ⟨149, true, (84349/500000)⟩, ⟨359, true, (65187/250000)⟩, ⟨346, true, (100239/1000000)⟩, ⟨146, true, (158737/1000000)⟩, ⟨456, true, (102893/1000000)⟩, ⟨235, true, (50233/250000)⟩, ⟨234, true, (130399/1000000)⟩, ⟨237, true, (35561/250000)⟩, ⟨29, true, (139711/1000000)⟩, ⟨139, true, (75943/250000)⟩, ⟨138, true, (49353/125000)⟩, ⟨136, true, (155043/500000)⟩, ⟨347, true, (63377/200000)⟩, ⟨259, true, (16309/50000)⟩, ⟨479, false, (434929/1000000)⟩, ⟨247, false, (258393/500000)⟩, ⟨247, true, (342663/1000000)⟩, ⟨239, true, (326621/1000000)⟩, ⟨16, true, (313473/1000000)⟩, ⟨56, true, (39551/125000)⟩, ⟨14, true, (189349/500000)⟩, ⟨45, true, (347457/1000000)⟩, ⟨249, true, (739333/1000000)⟩, ⟨236, true, (117113/1000000)⟩, ⟨679, true, (139483/1000000)⟩, ⟨267, true, (156663/1000000)⟩, ⟨17, true, (127473/1000000)⟩, ⟨579, true, (7009/50000)⟩, ⟨479, true, (130403/500000)⟩, ⟨367, true, (62043/500000)⟩, ⟨569, true, (71137/500000)⟩, ⟨179, true, (29443/250000)⟩, ⟨269, false, (296319/500000)⟩, ⟨135, false, (706043/1000000)⟩, ⟨24, true, (439727/1000000)⟩, ⟨147, true, (6329/40000)⟩, ⟨347, false, (560863/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨358, false, (437029/1000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨35, false, (790127/1000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 38, 43, 46, 47, 51, 53, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 77, [17, 32, 71, 36, 15], ⟨127, true, (6331/50000)⟩⟩, ⟨.polynomial 78, [10, 2, 78, 24, 51], ⟨129, true, (114737/1000000)⟩⟩, ⟨.polynomial 79, [6, 73, 59, 25, 64, 0, 35], ⟨147, true, (31787/200000)⟩⟩, ⟨.polynomial 23, [38, 70, 76, 85, 84, 9, 48], ⟨26, true, (256133/1000000)⟩⟩, ⟨.polynomial 87, [39, 70, 25, 12, 87, 17, 53], ⟨37, true, (146091/1000000)⟩⟩, ⟨.polynomial 25, [12, 36, 28, 72, 23, 10, 48], ⟨256, true, (77551/500000)⟩⟩, ⟨.polynomial 80, [41, 38, 27, 77, 89, 35, 55], ⟨79, true, (65419/500000)⟩⟩, ⟨.polynomial 34, [3, 88, 80], ⟨24, true, (442133/1000000)⟩⟩]
def state32 : List Endpoint := [⟨24, true, (442133/1000000)⟩, ⟨79, true, (65419/500000)⟩, ⟨256, true, (77551/500000)⟩, ⟨37, true, (146091/1000000)⟩, ⟨26, true, (256133/1000000)⟩, ⟨147, true, (31787/200000)⟩, ⟨129, true, (114737/1000000)⟩, ⟨127, true, (6331/50000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 36, [88, 35, 5], ⟨14, true, (23713/62500)⟩⟩, ⟨.polynomial 38, [89, 2, 38], ⟨49, true, (121161/250000)⟩⟩, ⟨.polynomial 40, [18, 81, 75], ⟨239, true, (82061/250000)⟩⟩, ⟨.polynomial 41, [84, 5, 16], ⟨245, true, (70199/200000)⟩⟩, ⟨.polynomial 44, [11, 38, 69], ⟨126, true, (376283/1000000)⟩⟩, ⟨.polynomial 45, [16, 80, 18], ⟨345, true, (74033/250000)⟩⟩, ⟨.polynomial 84, [17, 44, 76], ⟨347, true, (12693/40000)⟩⟩, ⟨.polynomial 88, [49, 57, 26], ⟨158, false, (93531/125000)⟩⟩]
def state33 : List Endpoint := [⟨158, false, (93531/125000)⟩, ⟨347, true, (12693/40000)⟩, ⟨345, true, (74033/250000)⟩, ⟨126, true, (376283/1000000)⟩, ⟨245, true, (70199/200000)⟩, ⟨239, true, (82061/250000)⟩, ⟨49, true, (121161/250000)⟩, ⟨14, true, (23713/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 81, [76, 32], ⟨248, true, (69029/500000)⟩⟩, ⟨.polynomial 85, [2, 62], ⟨357, true, (90881/500000)⟩⟩, ⟨.polynomial 55, [4], ⟨135, false, (175967/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [72, 92, 100, 15, 28, 67], ⟨269, false, (296129/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [73, 93, 101, 16, 42, 8], ⟨456, true, (25839/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [74, 94, 102, 17, 12, 95], ⟨146, true, (79421/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [75, 95, 103, 18, 12, 45], ⟨469, true, (181123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 5, 102, 18, 100, 33, 82], ⟨179, true, (7363/62500)⟩⟩]
def state34 : List Endpoint := [⟨179, true, (7363/62500)⟩, ⟨469, true, (181123/1000000)⟩, ⟨146, true, (79421/500000)⟩, ⟨456, true, (25839/250000)⟩, ⟨269, false, (296129/500000)⟩, ⟨135, false, (175967/250000)⟩, ⟨357, true, (90881/500000)⟩, ⟨248, true, (69029/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [75, 89, 17, 19, 44, 91, 55], ⟨567, true, (131267/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [74, 3, 12, 98, 32, 95], ⟨346, true, (20051/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 4, 13, 99, 101, 95, 37], ⟨368, true, (15751/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [76, 24, 26, 44, 102, 96, 38], ⟨378, true, (214621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [44, 90, 54, 101, 42, 91, 56], ⟨569, true, (143453/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [77, 58, 100, 46, 36, 18], ⟨237, true, (229/1600)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [77, 30, 29, 102, 54, 97, 42], ⟨367, true, (124817/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [69, 88, 57, 30, 19, 95, 10], ⟨457, true, (163157/1000000)⟩⟩]
def state35 : List Endpoint := [⟨457, true, (163157/1000000)⟩, ⟨367, true, (124817/1000000)⟩, ⟨237, true, (229/1600)⟩, ⟨569, true, (143453/1000000)⟩, ⟨378, true, (214621/1000000)⟩, ⟨368, true, (15751/125000)⟩, ⟨346, true, (20051/200000)⟩, ⟨567, true, (131267/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨457, true, (163157/1000000)⟩, ⟨367, true, (124817/1000000)⟩, ⟨237, true, (229/1600)⟩, ⟨569, true, (143453/1000000)⟩, ⟨378, true, (214621/1000000)⟩, ⟨368, true, (15751/125000)⟩, ⟨346, true, (20051/200000)⟩, ⟨567, true, (131267/1000000)⟩, ⟨179, true, (7363/62500)⟩, ⟨469, true, (181123/1000000)⟩, ⟨456, true, (25839/250000)⟩, ⟨269, false, (296129/500000)⟩, ⟨135, false, (175967/250000)⟩, ⟨357, true, (90881/500000)⟩, ⟨248, true, (69029/500000)⟩, ⟨158, false, (93531/125000)⟩, ⟨24, true, (442133/1000000)⟩, ⟨256, true, (77551/500000)⟩, ⟨147, true, (31787/200000)⟩, ⟨129, true, (114737/1000000)⟩, ⟨127, true, (6331/50000)⟩, ⟨157, true, (72679/500000)⟩, ⟨149, true, (84349/500000)⟩, ⟨359, true, (65187/250000)⟩, ⟨235, true, (50233/250000)⟩, ⟨234, true, (130399/1000000)⟩, ⟨259, true, (16309/50000)⟩, ⟨247, true, (342663/1000000)⟩, ⟨16, true, (313473/1000000)⟩, ⟨249, true, (739333/1000000)⟩, ⟨679, true, (139483/1000000)⟩, ⟨267, true, (156663/1000000)⟩, ⟨347, false, (560863/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨358, false, (437029/1000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨35, false, (790127/1000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 24, 26, 29, 30, 31, 32, 33, 34, 38, 39, 46, 49, 51, 55, 57, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [33, 52, 31, 20, 29, 22, 9], ⟨479, true, (131057/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [34, 53, 32, 21, 27, 55, 4], ⟨579, true, (28199/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [13, 32, 68, 33, 80, 30, 74], ⟨17, true, (6381/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [43, 13, 65, 9, 5, 30, 70], ⟨267, true, (78991/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [44, 14, 66, 10, 64, 3, 2], ⟨679, true, (139997/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [37, 62, 6, 11, 68, 64, 26], ⟨156, true, (27779/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [18, 27, 67, 19, 43, 21], ⟨578, false, (292557/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [0, 56, 60, 14, 31, 9, 77], ⟨236, true, (59061/500000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (59061/500000)⟩, ⟨578, false, (292557/500000)⟩, ⟨156, true, (27779/125000)⟩, ⟨679, true, (139997/1000000)⟩, ⟨267, true, (78991/500000)⟩, ⟨17, true, (6381/50000)⟩, ⟨579, true, (28199/200000)⟩, ⟨479, true, (131057/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 56, [65, 3], ⟨249, true, (739847/1000000)⟩⟩, ⟨.polynomial 2, [84, 83, 9], ⟨45, true, (349157/1000000)⟩⟩, ⟨.polynomial 57, [85, 7, 28], ⟨14, true, (75911/200000)⟩⟩, ⟨.polynomial 58, [85, 82, 18], ⟨56, true, (317267/1000000)⟩⟩, ⟨.polynomial 59, [9, 83, 64], ⟨16, true, (15681/50000)⟩⟩, ⟨.polynomial 60, [15, 79, 73], ⟨239, true, (2633/8000)⟩⟩, ⟨.polynomial 82, [82, 31, 24], ⟨245, true, (175729/500000)⟩⟩, ⟨.polynomial 61, [83, 11, 72], ⟨247, true, (171991/500000)⟩⟩]
def state37 : List Endpoint := [⟨247, true, (171991/500000)⟩, ⟨245, true, (175729/500000)⟩, ⟨239, true, (2633/8000)⟩, ⟨16, true, (15681/50000)⟩, ⟨56, true, (317267/1000000)⟩, ⟨14, true, (75911/200000)⟩, ⟨45, true, (349157/1000000)⟩, ⟨249, true, (739847/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 62, [59, 82, 15], ⟨247, false, (257739/500000)⟩⟩, ⟨.polynomial 62, [60, 1, 83], ⟨479, false, (43361/100000)⟩⟩, ⟨.polynomial 63, [85, 84, 16], ⟨259, true, (65399/200000)⟩⟩, ⟨.polynomial 64, [25, 81, 29], ⟨345, true, (296611/1000000)⟩⟩, ⟨.polynomial 65, [26, 21, 77], ⟨347, true, (39759/125000)⟩⟩, ⟨.polynomial 66, [83, 26, 74], ⟨358, true, (39001/125000)⟩⟩, ⟨.polynomial 67, [83, 23, 74], ⟨136, true, (310817/1000000)⟩⟩, ⟨.polynomial 68, [84, 27, 73], ⟨138, true, (400621/1000000)⟩⟩]
def state38 : List Endpoint := [⟨138, true, (400621/1000000)⟩, ⟨136, true, (310817/1000000)⟩, ⟨358, true, (39001/125000)⟩, ⟨347, true, (39759/125000)⟩, ⟨345, true, (296611/1000000)⟩, ⟨259, true, (65399/200000)⟩, ⟨479, false, (43361/100000)⟩, ⟨247, false, (257739/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 69, [85, 84, 32], ⟨139, true, (4747/15625)⟩⟩, ⟨.polynomial 3, [19, 78, 76], ⟨158, true, (51029/125000)⟩⟩, ⟨.polynomial 8, [42, 45, 104, 17, 70], ⟨29, true, (140567/1000000)⟩⟩, ⟨.polynomial 86, [52, 93, 13, 11, 70], ⟨237, true, (143971/1000000)⟩⟩, ⟨.polynomial 83, [98, 19, 14, 42, 69], ⟨234, true, (5249/40000)⟩⟩, ⟨.polynomial 72, [99, 52, 15, 7, 64], ⟨235, true, (202679/1000000)⟩⟩, ⟨.polynomial 73, [20, 98, 106, 15, 78], ⟨456, true, (25919/250000)⟩⟩, ⟨.polynomial 13, [20, 99, 107, 100, 79], ⟨146, true, (9929/62500)⟩⟩]
def state39 : List Endpoint := [⟨146, true, (9929/62500)⟩, ⟨456, true, (25919/250000)⟩, ⟨235, true, (202679/1000000)⟩, ⟨234, true, (5249/40000)⟩, ⟨237, true, (143971/1000000)⟩, ⟨29, true, (140567/1000000)⟩, ⟨158, true, (51029/125000)⟩, ⟨139, true, (4747/15625)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 14, [3, 0, 100, 97, 76], ⟨346, true, (100413/1000000)⟩⟩, ⟨.polynomial 75, [13, 87, 96, 91, 67], ⟨359, true, (52249/200000)⟩⟩, ⟨.polynomial 15, [99, 88, 9, 93, 46], ⟨149, true, (169229/1000000)⟩⟩, ⟨.polynomial 17, [98, 85, 96, 9, 71], ⟨157, true, (14537/100000)⟩⟩, ⟨.polynomial 77, [20, 44, 102, 54, 18], ⟨127, true, (15943/125000)⟩⟩, ⟨.polynomial 78, [10, 2, 109, 28, 82], ⟨129, true, (115069/1000000)⟩⟩, ⟨.polynomial 79, [6, 104, 90, 29, 95, 0, 49], ⟨147, true, (159189/1000000)⟩⟩, ⟨.polynomial 23, [55, 101, 107, 116, 115, 9, 79], ⟨26, true, (32127/125000)⟩⟩]
def state40 : List Endpoint := [⟨26, true, (32127/125000)⟩, ⟨147, true, (159189/1000000)⟩, ⟨129, true, (115069/1000000)⟩, ⟨127, true, (15943/125000)⟩, ⟨157, true, (14537/100000)⟩, ⟨149, true, (169229/1000000)⟩, ⟨359, true, (52249/200000)⟩, ⟨346, true, (100413/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨26, true, (32127/125000)⟩, ⟨147, true, (159189/1000000)⟩, ⟨129, true, (115069/1000000)⟩, ⟨127, true, (15943/125000)⟩, ⟨157, true, (14537/100000)⟩, ⟨149, true, (169229/1000000)⟩, ⟨359, true, (52249/200000)⟩, ⟨346, true, (100413/1000000)⟩, ⟨456, true, (25919/250000)⟩, ⟨235, true, (202679/1000000)⟩, ⟨234, true, (5249/40000)⟩, ⟨237, true, (143971/1000000)⟩, ⟨29, true, (140567/1000000)⟩, ⟨139, true, (4747/15625)⟩, ⟨138, true, (400621/1000000)⟩, ⟨136, true, (310817/1000000)⟩, ⟨347, true, (39759/125000)⟩, ⟨259, true, (65399/200000)⟩, ⟨247, false, (257739/500000)⟩, ⟨247, true, (171991/500000)⟩, ⟨239, true, (2633/8000)⟩, ⟨16, true, (15681/50000)⟩, ⟨56, true, (317267/1000000)⟩, ⟨14, true, (75911/200000)⟩, ⟨45, true, (349157/1000000)⟩, ⟨249, true, (739847/1000000)⟩, ⟨236, true, (59061/500000)⟩, ⟨679, true, (139997/1000000)⟩, ⟨267, true, (78991/500000)⟩, ⟨17, true, (6381/50000)⟩, ⟨579, true, (28199/200000)⟩, ⟨479, true, (131057/500000)⟩, ⟨367, true, (124817/1000000)⟩, ⟨569, true, (143453/1000000)⟩, ⟨179, true, (7363/62500)⟩, ⟨135, false, (175967/250000)⟩, ⟨24, true, (442133/1000000)⟩, ⟨347, false, (560863/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨358, false, (437029/1000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨35, false, (790127/1000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 23, 24, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 41, 43, 48, 52, 56, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 87, [36, 66, 23, 11, 83, 16, 49], ⟨37, true, (147399/1000000)⟩⟩, ⟨.polynomial 25, [11, 34, 26, 68, 21, 9, 44], ⟨256, true, (156173/1000000)⟩⟩, ⟨.polynomial 80, [38, 36, 25, 73, 85, 33, 51], ⟨79, true, (131427/1000000)⟩⟩, ⟨.polynomial 34, [3, 84, 76], ⟨24, true, (55377/125000)⟩⟩, ⟨.polynomial 36, [84, 33, 5], ⟨14, true, (379809/1000000)⟩⟩, ⟨.polynomial 38, [85, 2, 36], ⟨49, true, (486541/1000000)⟩⟩, ⟨.polynomial 40, [17, 77, 71], ⟨239, true, (329971/1000000)⟩⟩, ⟨.polynomial 41, [80, 5, 15], ⟨245, true, (352849/1000000)⟩⟩]
def state41 : List Endpoint := [⟨245, true, (352849/1000000)⟩, ⟨239, true, (329971/1000000)⟩, ⟨49, true, (486541/1000000)⟩, ⟨14, true, (379809/1000000)⟩, ⟨24, true, (55377/125000)⟩, ⟨79, true, (131427/1000000)⟩, ⟨256, true, (156173/1000000)⟩, ⟨37, true, (147399/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 44, [11, 36, 65], ⟨126, true, (189263/500000)⟩⟩, ⟨.polynomial 45, [16, 76, 17], ⟨345, true, (297089/1000000)⟩⟩, ⟨.polynomial 84, [17, 42, 72], ⟨347, true, (31823/100000)⟩⟩, ⟨.polynomial 88, [46, 53, 25], ⟨158, false, (185069/250000)⟩⟩, ⟨.polynomial 81, [72, 30], ⟨248, true, (27683/200000)⟩⟩, ⟨.polynomial 85, [2, 58], ⟨357, true, (182281/1000000)⟩⟩, ⟨.polynomial 55, [4], ⟨135, false, (702911/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [68, 88, 96, 15, 27, 63], ⟨269, false, (148033/250000)⟩⟩]
def state42 : List Endpoint := [⟨269, false, (148033/250000)⟩, ⟨135, false, (702911/1000000)⟩, ⟨357, true, (182281/1000000)⟩, ⟨248, true, (27683/200000)⟩, ⟨158, false, (185069/250000)⟩, ⟨347, true, (31823/100000)⟩, ⟨345, true, (297089/1000000)⟩, ⟨126, true, (189263/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [69, 89, 97, 16, 40, 8], ⟨456, true, (51941/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [70, 90, 98, 17, 12, 91], ⟨146, true, (158901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [71, 91, 99, 18, 12, 43], ⟨469, true, (4537/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 5, 98, 18, 96, 32, 78], ⟨179, true, (29453/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [71, 85, 17, 19, 42, 87, 53], ⟨567, true, (65851/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [70, 3, 12, 94, 31, 91], ⟨346, true, (100419/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 4, 13, 95, 97, 91, 36], ⟨368, true, (63321/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [72, 24, 26, 42, 98, 92, 37], ⟨378, true, (43487/200000)⟩⟩]
def state43 : List Endpoint := [⟨378, true, (43487/200000)⟩, ⟨368, true, (63321/500000)⟩, ⟨346, true, (100419/1000000)⟩, ⟨567, true, (65851/500000)⟩, ⟨179, true, (29453/250000)⟩, ⟨469, true, (4537/25000)⟩, ⟨146, true, (158901/1000000)⟩, ⟨456, true, (51941/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [42, 86, 52, 97, 41, 87, 54], ⟨569, true, (1151/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [73, 56, 96, 44, 35, 18], ⟨237, true, (144393/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [73, 30, 29, 98, 52, 93, 41], ⟨367, true, (62553/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [65, 84, 55, 30, 19, 91, 10], ⟨457, true, (40981/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [66, 85, 56, 31, 53, 33, 9], ⟨479, true, (8207/31250)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [67, 86, 57, 32, 46, 88, 4], ⟨579, true, (8831/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [14, 57, 101, 58, 113, 51, 107], ⟨17, true, (2553/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [76, 14, 98, 9, 5, 50, 103], ⟨267, true, (1269/8000)⟩⟩]
def state44 : List Endpoint := [⟨267, true, (1269/8000)⟩, ⟨17, true, (2553/20000)⟩, ⟨579, true, (8831/62500)⟩, ⟨479, true, (8207/31250)⟩, ⟨457, true, (40981/250000)⟩, ⟨367, true, (62553/500000)⟩, ⟨237, true, (144393/1000000)⟩, ⟨569, true, (1151/8000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨267, true, (1269/8000)⟩, ⟨17, true, (2553/20000)⟩, ⟨579, true, (8831/62500)⟩, ⟨479, true, (8207/31250)⟩, ⟨457, true, (40981/250000)⟩, ⟨367, true, (62553/500000)⟩, ⟨237, true, (144393/1000000)⟩, ⟨569, true, (1151/8000)⟩, ⟨378, true, (43487/200000)⟩, ⟨368, true, (63321/500000)⟩, ⟨346, true, (100419/1000000)⟩, ⟨567, true, (65851/500000)⟩, ⟨179, true, (29453/250000)⟩, ⟨456, true, (51941/500000)⟩, ⟨269, false, (148033/250000)⟩, ⟨135, false, (702911/1000000)⟩, ⟨357, true, (182281/1000000)⟩, ⟨248, true, (27683/200000)⟩, ⟨158, false, (185069/250000)⟩, ⟨24, true, (55377/125000)⟩, ⟨256, true, (156173/1000000)⟩, ⟨147, true, (159189/1000000)⟩, ⟨129, true, (115069/1000000)⟩, ⟨157, true, (14537/100000)⟩, ⟨359, true, (52249/200000)⟩, ⟨235, true, (202679/1000000)⟩, ⟨234, true, (5249/40000)⟩, ⟨347, false, (560863/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨358, false, (437029/1000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨35, false, (790127/1000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 28, 30, 33, 34, 36, 38, 41, 42, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [35, 13, 57, 10, 55, 3, 2], ⟨679, true, (140193/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [28, 53, 6, 11, 59, 55, 24], ⟨156, true, (222257/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [17, 25, 58, 18, 34, 20], ⟨578, false, (289809/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [0, 47, 51, 14, 28, 9, 68], ⟨236, true, (29711/250000)⟩⟩, ⟨.polynomial 56, [56, 3], ⟨249, true, (740043/1000000)⟩⟩, ⟨.polynomial 2, [75, 74, 9], ⟨45, true, (87481/250000)⟩⟩, ⟨.polynomial 57, [76, 7, 27], ⟨14, true, (379839/1000000)⟩⟩, ⟨.polynomial 58, [76, 73, 18], ⟨56, true, (158851/500000)⟩⟩]
def state45 : List Endpoint := [⟨56, true, (158851/500000)⟩, ⟨14, true, (379839/1000000)⟩, ⟨45, true, (87481/250000)⟩, ⟨249, true, (740043/1000000)⟩, ⟨236, true, (29711/250000)⟩, ⟨578, false, (289809/500000)⟩, ⟨156, true, (222257/1000000)⟩, ⟨679, true, (140193/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 59, [9, 74, 55], ⟨16, true, (6273/20000)⟩⟩, ⟨.polynomial 60, [15, 70, 64], ⟨239, true, (330393/1000000)⟩⟩, ⟨.polynomial 82, [73, 30, 23], ⟨245, true, (70611/200000)⟩⟩, ⟨.polynomial 61, [74, 11, 63], ⟨247, true, (2757/8000)⟩⟩, ⟨.polynomial 62, [50, 73, 15], ⟨247, false, (64371/125000)⟩⟩, ⟨.polynomial 62, [51, 1, 74], ⟨479, false, (432967/1000000)⟩⟩, ⟨.polynomial 63, [76, 75, 16], ⟨259, true, (5114/15625)⟩⟩, ⟨.polynomial 64, [25, 72, 28], ⟨345, true, (297301/1000000)⟩⟩]
def state46 : List Endpoint := [⟨345, true, (297301/1000000)⟩, ⟨259, true, (5114/15625)⟩, ⟨479, false, (432967/1000000)⟩, ⟨247, false, (64371/125000)⟩, ⟨247, true, (2757/8000)⟩, ⟨245, true, (70611/200000)⟩, ⟨239, true, (330393/1000000)⟩, ⟨16, true, (6273/20000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 65, [26, 21, 68], ⟨347, true, (12741/40000)⟩⟩, ⟨.polynomial 66, [74, 26, 65], ⟨358, true, (156321/500000)⟩⟩, ⟨.polynomial 67, [74, 23, 65], ⟨136, true, (155553/500000)⟩⟩, ⟨.polynomial 68, [75, 27, 64], ⟨138, true, (80687/200000)⟩⟩, ⟨.polynomial 69, [76, 75, 32], ⟨139, true, (75953/250000)⟩⟩, ⟨.polynomial 3, [19, 69, 67], ⟨158, true, (408257/1000000)⟩⟩, ⟨.polynomial 8, [41, 44, 95, 17, 61], ⟨29, true, (140881/1000000)⟩⟩, ⟨.polynomial 86, [49, 84, 13, 11, 61], ⟨237, true, (36201/250000)⟩⟩]
def state47 : List Endpoint := [⟨237, true, (36201/250000)⟩, ⟨29, true, (140881/1000000)⟩, ⟨158, true, (408257/1000000)⟩, ⟨139, true, (75953/250000)⟩, ⟨138, true, (80687/200000)⟩, ⟨136, true, (155553/500000)⟩, ⟨358, true, (156321/500000)⟩, ⟨347, true, (12741/40000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 83, [89, 19, 14, 41, 60], ⟨234, true, (131583/1000000)⟩⟩, ⟨.polynomial 72, [90, 49, 15, 7, 55], ⟨235, true, (203719/1000000)⟩⟩, ⟨.polynomial 73, [20, 89, 97, 15, 69], ⟨456, true, (52013/500000)⟩⟩, ⟨.polynomial 13, [20, 90, 98, 91, 70], ⟨146, true, (79453/500000)⟩⟩, ⟨.polynomial 14, [3, 0, 91, 88, 67], ⟨346, true, (100487/1000000)⟩⟩, ⟨.polynomial 75, [13, 78, 87, 82, 58], ⟨359, true, (52291/200000)⟩⟩, ⟨.polynomial 15, [90, 79, 9, 84, 45], ⟨149, true, (8473/50000)⟩⟩, ⟨.polynomial 17, [89, 76, 87, 9, 62], ⟨157, true, (72687/500000)⟩⟩]
def state48 : List Endpoint := [⟨157, true, (72687/500000)⟩, ⟨149, true, (8473/50000)⟩, ⟨359, true, (52291/200000)⟩, ⟨346, true, (100487/1000000)⟩, ⟨146, true, (79453/500000)⟩, ⟨456, true, (52013/500000)⟩, ⟨235, true, (203719/1000000)⟩, ⟨234, true, (131583/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 77, [20, 44, 93, 53, 18], ⟨127, true, (127967/1000000)⟩⟩, ⟨.polynomial 78, [10, 2, 100, 28, 73], ⟨129, true, (57599/500000)⟩⟩, ⟨.polynomial 79, [6, 95, 81, 29, 86, 0, 48], ⟨147, true, (159281/1000000)⟩⟩, ⟨.polynomial 23, [54, 92, 98, 107, 106, 9, 70], ⟨26, true, (128713/500000)⟩⟩, ⟨.polynomial 87, [55, 92, 29, 12, 109, 19, 75], ⟨37, true, (29593/200000)⟩⟩, ⟨.polynomial 25, [12, 44, 32, 94, 27, 10, 70], ⟨256, true, (156651/1000000)⟩⟩, ⟨.polynomial 80, [57, 50, 31, 99, 111, 41, 77], ⟨79, true, (65819/500000)⟩⟩, ⟨.polynomial 34, [3, 110, 102], ⟨24, true, (221713/500000)⟩⟩]
def state49 : List Endpoint := [⟨24, true, (221713/500000)⟩, ⟨79, true, (65819/500000)⟩, ⟨256, true, (156651/1000000)⟩, ⟨37, true, (29593/200000)⟩, ⟨26, true, (128713/500000)⟩, ⟨147, true, (159281/1000000)⟩, ⟨129, true, (57599/500000)⟩, ⟨127, true, (127967/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 36, [110, 41, 5], ⟨14, true, (379931/1000000)⟩⟩, ⟨.polynomial 38, [111, 2, 44], ⟨49, true, (243631/500000)⟩⟩, ⟨.polynomial 40, [18, 103, 97], ⟨239, true, (82701/250000)⟩⟩, ⟨.polynomial 41, [106, 5, 16], ⟨245, true, (353677/1000000)⟩⟩, ⟨.polynomial 44, [11, 44, 91], ⟨126, true, (47449/125000)⟩⟩, ⟨.polynomial 45, [16, 102, 18], ⟨345, true, (297513/1000000)⟩⟩, ⟨.polynomial 84, [17, 51, 98], ⟨347, true, (318593/1000000)⟩⟩, ⟨.polynomial 88, [62, 79, 27], ⟨158, false, (147301/200000)⟩⟩]
def state50 : List Endpoint := [⟨158, false, (147301/200000)⟩, ⟨347, true, (318593/1000000)⟩, ⟨345, true, (297513/1000000)⟩, ⟨126, true, (47449/125000)⟩, ⟨245, true, (353677/1000000)⟩, ⟨239, true, (82701/250000)⟩, ⟨49, true, (243631/500000)⟩, ⟨14, true, (379931/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨158, false, (147301/200000)⟩, ⟨347, true, (318593/1000000)⟩, ⟨345, true, (297513/1000000)⟩, ⟨126, true, (47449/125000)⟩, ⟨245, true, (353677/1000000)⟩, ⟨239, true, (82701/250000)⟩, ⟨49, true, (243631/500000)⟩, ⟨14, true, (379931/1000000)⟩, ⟨24, true, (221713/500000)⟩, ⟨79, true, (65819/500000)⟩, ⟨256, true, (156651/1000000)⟩, ⟨37, true, (29593/200000)⟩, ⟨26, true, (128713/500000)⟩, ⟨147, true, (159281/1000000)⟩, ⟨129, true, (57599/500000)⟩, ⟨127, true, (127967/1000000)⟩, ⟨157, true, (72687/500000)⟩, ⟨149, true, (8473/50000)⟩, ⟨359, true, (52291/200000)⟩, ⟨235, true, (203719/1000000)⟩, ⟨234, true, (131583/1000000)⟩, ⟨29, true, (140881/1000000)⟩, ⟨139, true, (75953/250000)⟩, ⟨138, true, (80687/200000)⟩, ⟨136, true, (155553/500000)⟩, ⟨259, true, (5114/15625)⟩, ⟨247, false, (64371/125000)⟩, ⟨247, true, (2757/8000)⟩, ⟨16, true, (6273/20000)⟩, ⟨56, true, (158851/500000)⟩, ⟨45, true, (87481/250000)⟩, ⟨249, true, (740043/1000000)⟩, ⟨236, true, (29711/250000)⟩, ⟨679, true, (140193/1000000)⟩, ⟨267, true, (1269/8000)⟩, ⟨579, true, (8831/62500)⟩, ⟨479, true, (8207/31250)⟩, ⟨569, true, (1151/8000)⟩, ⟨347, false, (560863/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨358, false, (437029/1000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨35, false, (790127/1000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 25, 27, 28, 29, 33, 35, 36, 39, 40, 42, 43, 44, 47, 48, 50, 51, 55, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 81, [61, 26], ⟨248, true, (69277/500000)⟩⟩, ⟨.polynomial 85, [2, 47], ⟨357, true, (182489/1000000)⟩⟩, ⟨.polynomial 55, [4], ⟨135, false, (702487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [57, 77, 85, 15, 24, 52], ⟨269, false, (118417/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [58, 78, 86, 16, 34, 8], ⟨456, true, (52059/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [59, 79, 87, 17, 12, 80], ⟨146, true, (158919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [60, 80, 88, 18, 12, 37], ⟨469, true, (11351/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 5, 87, 18, 85, 29, 67], ⟨179, true, (117813/1000000)⟩⟩]
def state51 : List Endpoint := [⟨179, true, (117813/1000000)⟩, ⟨469, true, (11351/62500)⟩, ⟨146, true, (158919/1000000)⟩, ⟨456, true, (52059/500000)⟩, ⟨269, false, (118417/200000)⟩, ⟨135, false, (702487/1000000)⟩, ⟨357, true, (182489/1000000)⟩, ⟨248, true, (69277/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [60, 74, 17, 19, 37, 76, 45], ⟨567, true, (65941/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [59, 3, 12, 83, 29, 80], ⟨346, true, (100489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 4, 13, 84, 86, 80, 33], ⟨368, true, (2539/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [61, 24, 26, 38, 87, 81, 34], ⟨378, true, (27351/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [38, 75, 46, 86, 37, 76, 47], ⟨569, true, (72017/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [62, 49, 85, 40, 33, 18], ⟨237, true, (29001/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [62, 30, 29, 87, 46, 82, 38], ⟨367, true, (125283/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [54, 73, 49, 30, 19, 80, 10], ⟨457, true, (164273/1000000)⟩⟩]
def state52 : List Endpoint := [⟨457, true, (164273/1000000)⟩, ⟨367, true, (125283/1000000)⟩, ⟨237, true, (29001/200000)⟩, ⟨569, true, (72017/500000)⟩, ⟨378, true, (27351/125000)⟩, ⟨368, true, (2539/20000)⟩, ⟨346, true, (100489/1000000)⟩, ⟨567, true, (65941/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [55, 74, 50, 31, 47, 33, 9], ⟨479, true, (262837/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [56, 75, 51, 32, 42, 77, 4], ⟨579, true, (28283/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [14, 51, 90, 52, 102, 46, 96], ⟨17, true, (127657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [65, 14, 87, 9, 5, 46, 92], ⟨267, true, (31787/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [66, 15, 88, 10, 86, 3, 2], ⟨679, true, (140273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [59, 84, 6, 11, 90, 86, 37], ⟨156, true, (22227/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [19, 38, 89, 20, 65, 22], ⟨578, false, (144257/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [0, 78, 82, 14, 42, 9, 99], ⟨236, true, (59613/500000)⟩⟩]
def state53 : List Endpoint := [⟨236, true, (59613/500000)⟩, ⟨578, false, (144257/250000)⟩, ⟨156, true, (22227/100000)⟩, ⟨679, true, (140273/1000000)⟩, ⟨267, true, (31787/200000)⟩, ⟨17, true, (127657/1000000)⟩, ⟨579, true, (28283/200000)⟩, ⟨479, true, (262837/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨236, true, (59613/500000)⟩, ⟨156, true, (22227/100000)⟩, ⟨679, true, (140273/1000000)⟩, ⟨267, true, (31787/200000)⟩, ⟨17, true, (127657/1000000)⟩, ⟨579, true, (28283/200000)⟩, ⟨479, true, (262837/1000000)⟩, ⟨457, true, (164273/1000000)⟩, ⟨367, true, (125283/1000000)⟩, ⟨237, true, (29001/200000)⟩, ⟨569, true, (72017/500000)⟩, ⟨378, true, (27351/125000)⟩, ⟨368, true, (2539/20000)⟩, ⟨346, true, (100489/1000000)⟩, ⟨567, true, (65941/500000)⟩, ⟨179, true, (117813/1000000)⟩, ⟨456, true, (52059/500000)⟩, ⟨269, false, (118417/200000)⟩, ⟨135, false, (702487/1000000)⟩, ⟨248, true, (69277/500000)⟩, ⟨24, true, (221713/500000)⟩, ⟨256, true, (156651/1000000)⟩, ⟨147, true, (159281/1000000)⟩, ⟨129, true, (57599/500000)⟩, ⟨359, true, (52291/200000)⟩, ⟨234, true, (131583/1000000)⟩, ⟨347, false, (560863/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨358, false, (437029/1000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 32, 34, 37, 38, 42, 44, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 56, [50, 2], ⟨249, true, (740123/1000000)⟩⟩, ⟨.polynomial 2, [69, 68, 8], ⟨45, true, (350273/1000000)⟩⟩, ⟨.polynomial 57, [70, 6, 24], ⟨14, true, (189969/500000)⟩⟩, ⟨.polynomial 58, [70, 67, 17], ⟨56, true, (158941/500000)⟩⟩, ⟨.polynomial 59, [8, 68, 49], ⟨16, true, (313657/1000000)⟩⟩, ⟨.polynomial 60, [14, 64, 58], ⟨239, true, (66201/200000)⟩⟩, ⟨.polynomial 82, [67, 27, 22], ⟨245, true, (353769/1000000)⟩⟩, ⟨.polynomial 61, [68, 10, 57], ⟨247, true, (68987/200000)⟩⟩]
def state54 : List Endpoint := [⟨247, true, (68987/200000)⟩, ⟨245, true, (353769/1000000)⟩, ⟨239, true, (66201/200000)⟩, ⟨16, true, (313657/1000000)⟩, ⟨56, true, (158941/500000)⟩, ⟨14, true, (189969/500000)⟩, ⟨45, true, (350273/1000000)⟩, ⟨249, true, (740123/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 62, [45, 67, 14], ⟨247, false, (102951/200000)⟩⟩, ⟨.polynomial 62, [46, 1, 68], ⟨479, false, (432657/1000000)⟩⟩, ⟨.polynomial 63, [70, 69, 15], ⟨259, true, (65483/200000)⟩⟩, ⟨.polynomial 64, [24, 66, 27], ⟨345, true, (297607/1000000)⟩⟩, ⟨.polynomial 65, [25, 20, 62], ⟨347, true, (79693/250000)⟩⟩, ⟨.polynomial 66, [68, 25, 59], ⟨358, true, (6259/20000)⟩⟩, ⟨.polynomial 67, [68, 22, 59], ⟨136, true, (311283/1000000)⟩⟩, ⟨.polynomial 68, [69, 26, 58], ⟨138, true, (50601/125000)⟩⟩]
def state55 : List Endpoint := [⟨138, true, (50601/125000)⟩, ⟨136, true, (311283/1000000)⟩, ⟨358, true, (6259/20000)⟩, ⟨347, true, (79693/250000)⟩, ⟨345, true, (297607/1000000)⟩, ⟨259, true, (65483/200000)⟩, ⟨479, false, (432657/1000000)⟩, ⟨247, false, (102951/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 69, [70, 69, 31], ⟨139, true, (303813/1000000)⟩⟩, ⟨.polynomial 3, [18, 63, 61], ⟨158, true, (40827/100000)⟩⟩, ⟨.polynomial 8, [38, 41, 89, 17, 56], ⟨29, true, (35253/250000)⟩⟩, ⟨.polynomial 86, [44, 78, 13, 11, 56], ⟨237, true, (72601/500000)⟩⟩, ⟨.polynomial 83, [83, 19, 14, 39, 55], ⟨234, true, (131741/1000000)⟩⟩, ⟨.polynomial 72, [84, 45, 15, 7, 50], ⟨235, true, (102109/500000)⟩⟩, ⟨.polynomial 73, [20, 83, 91, 15, 63], ⟨456, true, (104183/1000000)⟩⟩, ⟨.polynomial 13, [20, 84, 92, 85, 64], ⟨146, true, (3973/25000)⟩⟩]
def state56 : List Endpoint := [⟨146, true, (3973/25000)⟩, ⟨456, true, (104183/1000000)⟩, ⟨235, true, (102109/500000)⟩, ⟨234, true, (131741/1000000)⟩, ⟨237, true, (72601/500000)⟩, ⟨29, true, (35253/250000)⟩, ⟨158, true, (40827/100000)⟩, ⟨139, true, (303813/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 14, [3, 0, 85, 82, 62], ⟨346, true, (50259/500000)⟩⟩, ⟨.polynomial 75, [13, 72, 81, 76, 53], ⟨359, true, (65387/250000)⟩⟩, ⟨.polynomial 15, [84, 73, 9, 78, 44], ⟨149, true, (169563/1000000)⟩⟩, ⟨.polynomial 17, [83, 70, 81, 9, 57], ⟨157, true, (4543/31250)⟩⟩, ⟨.polynomial 77, [20, 43, 87, 50, 18], ⟨127, true, (128163/1000000)⟩⟩, ⟨.polynomial 78, [10, 2, 94, 28, 68], ⟨129, true, (115253/1000000)⟩⟩, ⟨.polynomial 79, [6, 89, 75, 29, 80, 0, 47], ⟨147, true, (159317/1000000)⟩⟩, ⟨.polynomial 23, [51, 86, 92, 101, 100, 9, 65], ⟨26, true, (257619/1000000)⟩⟩]
def state57 : List Endpoint := [⟨26, true, (257619/1000000)⟩, ⟨147, true, (159317/1000000)⟩, ⟨129, true, (115253/1000000)⟩, ⟨127, true, (128163/1000000)⟩, ⟨157, true, (4543/31250)⟩, ⟨149, true, (169563/1000000)⟩, ⟨359, true, (65387/250000)⟩, ⟨346, true, (50259/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 87, [52, 86, 29, 12, 103, 19, 70], ⟨37, true, (148231/1000000)⟩⟩, ⟨.polynomial 25, [12, 43, 32, 88, 27, 10, 65], ⟨256, true, (2451/15625)⟩⟩, ⟨.polynomial 80, [54, 49, 31, 93, 105, 40, 72], ⟨79, true, (131729/1000000)⟩⟩, ⟨.polynomial 34, [3, 104, 96], ⟨24, true, (443619/1000000)⟩⟩, ⟨.polynomial 36, [104, 40, 5], ⟨14, true, (189987/500000)⟩⟩, ⟨.polynomial 38, [105, 2, 43], ⟨49, true, (243783/500000)⟩⟩, ⟨.polynomial 40, [18, 97, 91], ⟨239, true, (165601/500000)⟩⟩, ⟨.polynomial 41, [100, 5, 16], ⟨245, true, (354047/1000000)⟩⟩]
def state58 : List Endpoint := [⟨245, true, (354047/1000000)⟩, ⟨239, true, (165601/500000)⟩, ⟨49, true, (243783/500000)⟩, ⟨14, true, (189987/500000)⟩, ⟨24, true, (443619/1000000)⟩, ⟨79, true, (131729/1000000)⟩, ⟨256, true, (2451/15625)⟩, ⟨37, true, (148231/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 44, [11, 43, 85], ⟨126, true, (190049/500000)⟩⟩, ⟨.polynomial 45, [16, 96, 18], ⟨345, true, (297701/1000000)⟩⟩, ⟨.polynomial 84, [17, 50, 92], ⟨347, true, (318801/1000000)⟩⟩, ⟨.polynomial 88, [61, 74, 27], ⟨158, false, (183677/250000)⟩⟩, ⟨.polynomial 81, [92, 35], ⟨248, true, (34653/250000)⟩⟩, ⟨.polynomial 85, [2, 79], ⟨357, true, (11413/62500)⟩⟩, ⟨.polynomial 55, [4], ⟨135, false, (702299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [88, 108, 116, 15, 28, 84], ⟨269, false, (296033/500000)⟩⟩]
def state59 : List Endpoint := [⟨269, false, (296033/500000)⟩, ⟨135, false, (702299/1000000)⟩, ⟨357, true, (11413/62500)⟩, ⟨248, true, (34653/250000)⟩, ⟨158, false, (183677/250000)⟩, ⟨347, true, (318801/1000000)⟩, ⟨345, true, (297701/1000000)⟩, ⟨126, true, (190049/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨269, false, (296033/500000)⟩, ⟨135, false, (702299/1000000)⟩, ⟨357, true, (11413/62500)⟩, ⟨248, true, (34653/250000)⟩, ⟨158, false, (183677/250000)⟩, ⟨126, true, (190049/500000)⟩, ⟨245, true, (354047/1000000)⟩, ⟨239, true, (165601/500000)⟩, ⟨49, true, (243783/500000)⟩, ⟨14, true, (189987/500000)⟩, ⟨24, true, (443619/1000000)⟩, ⟨79, true, (131729/1000000)⟩, ⟨256, true, (2451/15625)⟩, ⟨37, true, (148231/1000000)⟩, ⟨26, true, (257619/1000000)⟩, ⟨147, true, (159317/1000000)⟩, ⟨129, true, (115253/1000000)⟩, ⟨127, true, (128163/1000000)⟩, ⟨157, true, (4543/31250)⟩, ⟨149, true, (169563/1000000)⟩, ⟨359, true, (65387/250000)⟩, ⟨235, true, (102109/500000)⟩, ⟨234, true, (131741/1000000)⟩, ⟨139, true, (303813/1000000)⟩, ⟨138, true, (50601/125000)⟩, ⟨136, true, (311283/1000000)⟩, ⟨259, true, (65483/200000)⟩, ⟨247, false, (102951/200000)⟩, ⟨247, true, (68987/200000)⟩, ⟨16, true, (313657/1000000)⟩, ⟨56, true, (158941/500000)⟩, ⟨45, true, (350273/1000000)⟩, ⟨249, true, (740123/1000000)⟩, ⟨236, true, (59613/500000)⟩, ⟨679, true, (140273/1000000)⟩, ⟨267, true, (31787/200000)⟩, ⟨579, true, (28283/200000)⟩, ⟨479, true, (262837/1000000)⟩, ⟨569, true, (72017/500000)⟩, ⟨179, true, (117813/1000000)⟩, ⟨347, false, (560863/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨358, false, (437029/1000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 31, 32, 33, 37, 39, 40, 43, 44, 46, 47, 48, 50, 51, 53, 54, 58, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [55, 75, 83, 14, 31, 6], ⟨456, true, (4169/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [56, 76, 84, 15, 10, 77], ⟨146, true, (79463/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [57, 77, 85, 16, 10, 34], ⟨469, true, (181673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [57, 70, 14, 16, 33, 72, 41], ⟨567, true, (32989/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [56, 2, 9, 79, 26, 76], ⟨346, true, (100519/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 3, 10, 80, 82, 76, 29], ⟨368, true, (1271/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 21, 23, 34, 83, 77, 30], ⟨378, true, (109739/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [34, 71, 42, 82, 33, 72, 43], ⟨569, true, (72049/500000)⟩⟩]
def state60 : List Endpoint := [⟨569, true, (72049/500000)⟩, ⟨378, true, (109739/500000)⟩, ⟨368, true, (1271/10000)⟩, ⟨346, true, (100519/1000000)⟩, ⟨567, true, (32989/250000)⟩, ⟨469, true, (181673/1000000)⟩, ⟨146, true, (79463/500000)⟩, ⟨456, true, (4169/40000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [59, 45, 81, 36, 30, 15], ⟨237, true, (145297/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [59, 27, 26, 83, 42, 78, 34], ⟨367, true, (6269/50000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [51, 69, 45, 27, 16, 76, 9], ⟨457, true, (164433/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [52, 70, 46, 28, 43, 30, 8], ⟨479, true, (26293/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [53, 71, 47, 29, 38, 73, 4], ⟨579, true, (70733/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [13, 47, 86, 48, 98, 42, 92], ⟨17, true, (6383/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [62, 13, 83, 9, 5, 42, 88], ⟨267, true, (159083/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [63, 14, 84, 10, 82, 3, 2], ⟨679, true, (35077/250000)⟩⟩]
def state61 : List Endpoint := [⟨679, true, (35077/250000)⟩, ⟨267, true, (159083/1000000)⟩, ⟨17, true, (6383/50000)⟩, ⟨579, true, (70733/500000)⟩, ⟨479, true, (26293/100000)⟩, ⟨457, true, (164433/1000000)⟩, ⟨367, true, (6269/50000)⟩, ⟨237, true, (145297/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [56, 80, 6, 11, 86, 82, 34], ⟨156, true, (222277/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [18, 35, 85, 19, 62, 21], ⟨578, false, (575797/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [0, 74, 78, 14, 39, 9, 95], ⟨236, true, (11941/100000)⟩⟩, ⟨.polynomial 56, [83, 3], ⟨249, true, (370079/500000)⟩⟩, ⟨.polynomial 2, [102, 101, 9], ⟨45, true, (350433/1000000)⟩⟩, ⟨.polynomial 57, [103, 7, 36], ⟨14, true, (379977/1000000)⟩⟩, ⟨.polynomial 58, [103, 100, 18], ⟨56, true, (79489/250000)⟩⟩, ⟨.polynomial 59, [9, 101, 82], ⟨16, true, (15683/50000)⟩⟩]
def state62 : List Endpoint := [⟨16, true, (15683/50000)⟩, ⟨56, true, (79489/250000)⟩, ⟨14, true, (379977/1000000)⟩, ⟨45, true, (350433/1000000)⟩, ⟨249, true, (370079/500000)⟩, ⟨236, true, (11941/100000)⟩, ⟨578, false, (575797/1000000)⟩, ⟨156, true, (222277/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨16, true, (15683/50000)⟩, ⟨56, true, (79489/250000)⟩, ⟨14, true, (379977/1000000)⟩, ⟨45, true, (350433/1000000)⟩, ⟨249, true, (370079/500000)⟩, ⟨236, true, (11941/100000)⟩, ⟨156, true, (222277/1000000)⟩, ⟨679, true, (35077/250000)⟩, ⟨267, true, (159083/1000000)⟩, ⟨17, true, (6383/50000)⟩, ⟨579, true, (70733/500000)⟩, ⟨479, true, (26293/100000)⟩, ⟨367, true, (6269/50000)⟩, ⟨237, true, (145297/1000000)⟩, ⟨569, true, (72049/500000)⟩, ⟨378, true, (109739/500000)⟩, ⟨368, true, (1271/10000)⟩, ⟨346, true, (100519/1000000)⟩, ⟨146, true, (79463/500000)⟩, ⟨456, true, (4169/40000)⟩, ⟨269, false, (296033/500000)⟩, ⟨135, false, (702299/1000000)⟩, ⟨248, true, (34653/250000)⟩, ⟨24, true, (443619/1000000)⟩, ⟨256, true, (2451/15625)⟩, ⟨147, true, (159317/1000000)⟩, ⟨129, true, (115253/1000000)⟩, ⟨359, true, (65387/250000)⟩, ⟨234, true, (131741/1000000)⟩, ⟨139, true, (303813/1000000)⟩, ⟨179, true, (117813/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨138, false, (124264513037/200000000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 34, 36, 39, 40, 44, 46, 47, 63, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 60, [13, 62, 56], ⟨239, true, (331297/1000000)⟩⟩, ⟨.polynomial 82, [65, 25, 20], ⟨245, true, (354089/1000000)⟩⟩, ⟨.polynomial 61, [66, 10, 55], ⟨247, true, (345083/1000000)⟩⟩, ⟨.polynomial 62, [43, 65, 14], ⟨247, false, (257331/500000)⟩⟩, ⟨.polynomial 62, [44, 1, 66], ⟨479, false, (432509/1000000)⟩⟩, ⟨.polynomial 63, [68, 67, 15], ⟨259, true, (163733/500000)⟩⟩, ⟨.polynomial 64, [23, 64, 25], ⟨345, true, (18609/62500)⟩⟩, ⟨.polynomial 65, [24, 19, 60], ⟨347, true, (318899/1000000)⟩⟩]
def state63 : List Endpoint := [⟨347, true, (318899/1000000)⟩, ⟨345, true, (18609/62500)⟩, ⟨259, true, (163733/500000)⟩, ⟨479, false, (432509/1000000)⟩, ⟨247, false, (257331/500000)⟩, ⟨247, true, (345083/1000000)⟩, ⟨245, true, (354089/1000000)⟩, ⟨239, true, (331297/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 66, [66, 24, 57], ⟨358, true, (3131/10000)⟩⟩, ⟨.polynomial 67, [66, 21, 57], ⟨136, true, (15569/50000)⟩⟩, ⟨.polynomial 68, [67, 25, 56], ⟨138, true, (202739/500000)⟩⟩, ⟨.polynomial 3, [17, 60, 58], ⟨158, true, (408277/1000000)⟩⟩, ⟨.polynomial 8, [35, 38, 86, 16, 53], ⟨29, true, (141071/1000000)⟩⟩, ⟨.polynomial 86, [41, 75, 12, 10, 53], ⟨237, true, (145391/1000000)⟩⟩, ⟨.polynomial 83, [80, 18, 13, 36, 52], ⟨234, true, (65907/500000)⟩⟩, ⟨.polynomial 72, [81, 42, 14, 6, 48], ⟨235, true, (204457/1000000)⟩⟩]
def state64 : List Endpoint := [⟨235, true, (204457/1000000)⟩, ⟨234, true, (65907/500000)⟩, ⟨237, true, (145391/1000000)⟩, ⟨29, true, (141071/1000000)⟩, ⟨158, true, (408277/1000000)⟩, ⟨138, true, (202739/500000)⟩, ⟨136, true, (15569/50000)⟩, ⟨358, true, (3131/10000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 73, [19, 80, 88, 14, 60], ⟨456, true, (52127/500000)⟩⟩, ⟨.polynomial 14, [2, 35, 81, 78, 58], ⟨346, true, (100533/1000000)⟩⟩, ⟨.polynomial 75, [11, 68, 77, 72, 50], ⟨359, true, (261589/1000000)⟩⟩, ⟨.polynomial 15, [80, 69, 48, 74, 40], ⟨149, true, (21201/125000)⟩⟩, ⟨.polynomial 17, [79, 66, 77, 8, 54], ⟨157, true, (145377/1000000)⟩⟩, ⟨.polynomial 77, [18, 51, 83, 46, 16], ⟨127, true, (25651/200000)⟩⟩, ⟨.polynomial 78, [9, 2, 90, 26, 64], ⟨129, true, (115277/1000000)⟩⟩, ⟨.polynomial 79, [41, 85, 71, 27, 76, 0, 43], ⟨147, true, (39833/250000)⟩⟩]
def state65 : List Endpoint := [⟨147, true, (39833/250000)⟩, ⟨129, true, (115277/1000000)⟩, ⟨127, true, (25651/200000)⟩, ⟨157, true, (145377/1000000)⟩, ⟨149, true, (21201/125000)⟩, ⟨359, true, (261589/1000000)⟩, ⟨346, true, (100533/1000000)⟩, ⟨456, true, (52127/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 23, [47, 82, 88, 97, 96, 8, 61], ⟨26, true, (257711/1000000)⟩⟩, ⟨.polynomial 87, [48, 82, 27, 11, 99, 17, 66], ⟨37, true, (148357/1000000)⟩⟩, ⟨.polynomial 25, [11, 40, 30, 84, 25, 9, 61], ⟨256, true, (78481/500000)⟩⟩, ⟨.polynomial 80, [50, 57, 29, 89, 101, 38, 68], ⟨79, true, (131771/1000000)⟩⟩, ⟨.polynomial 34, [3, 100, 92], ⟨24, true, (443711/1000000)⟩⟩, ⟨.polynomial 36, [100, 38, 5], ⟨14, true, (47499/125000)⟩⟩, ⟨.polynomial 38, [101, 2, 41], ⟨49, true, (487701/1000000)⟩⟩, ⟨.polynomial 40, [17, 93, 87], ⟨239, true, (331391/1000000)⟩⟩]
def state66 : List Endpoint := [⟨239, true, (331391/1000000)⟩, ⟨49, true, (487701/1000000)⟩, ⟨14, true, (47499/125000)⟩, ⟨24, true, (443711/1000000)⟩, ⟨79, true, (131771/1000000)⟩, ⟨256, true, (78481/500000)⟩, ⟨37, true, (148357/1000000)⟩, ⟨26, true, (257711/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 41, [96, 5, 15], ⟨245, true, (44277/125000)⟩⟩, ⟨.polynomial 44, [11, 41, 81], ⟨126, true, (190169/500000)⟩⟩, ⟨.polynomial 45, [16, 92, 17], ⟨345, true, (297787/1000000)⟩⟩, ⟨.polynomial 81, [86, 31], ⟨248, true, (138637/1000000)⟩⟩, ⟨.polynomial 55, [1], ⟨135, false, (702213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [81, 101, 109, 12, 24, 77], ⟨269, false, (592057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [82, 102, 110, 13, 41, 5], ⟨456, true, (104273/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [83, 103, 111, 14, 9, 104], ⟨146, true, (9933/62500)⟩⟩]
def state67 : List Endpoint := [⟨146, true, (9933/62500)⟩, ⟨456, true, (104273/1000000)⟩, ⟨269, false, (592057/1000000)⟩, ⟨135, false, (702213/1000000)⟩, ⟨248, true, (138637/1000000)⟩, ⟨345, true, (297787/1000000)⟩, ⟨126, true, (190169/500000)⟩, ⟨245, true, (44277/125000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨146, true, (9933/62500)⟩, ⟨456, true, (104273/1000000)⟩, ⟨269, false, (592057/1000000)⟩, ⟨135, false, (702213/1000000)⟩, ⟨248, true, (138637/1000000)⟩, ⟨126, true, (190169/500000)⟩, ⟨245, true, (44277/125000)⟩, ⟨239, true, (331391/1000000)⟩, ⟨49, true, (487701/1000000)⟩, ⟨24, true, (443711/1000000)⟩, ⟨79, true, (131771/1000000)⟩, ⟨256, true, (78481/500000)⟩, ⟨37, true, (148357/1000000)⟩, ⟨26, true, (257711/1000000)⟩, ⟨147, true, (39833/250000)⟩, ⟨129, true, (115277/1000000)⟩, ⟨127, true, (25651/200000)⟩, ⟨157, true, (145377/1000000)⟩, ⟨149, true, (21201/125000)⟩, ⟨359, true, (261589/1000000)⟩, ⟨346, true, (100533/1000000)⟩, ⟨234, true, (65907/500000)⟩, ⟨138, true, (202739/500000)⟩, ⟨136, true, (15569/50000)⟩, ⟨259, true, (163733/500000)⟩, ⟨247, false, (257331/500000)⟩, ⟨247, true, (345083/1000000)⟩, ⟨16, true, (15683/50000)⟩, ⟨56, true, (79489/250000)⟩, ⟨249, true, (370079/500000)⟩, ⟨236, true, (11941/100000)⟩, ⟨679, true, (35077/250000)⟩, ⟨267, true, (159083/1000000)⟩, ⟨579, true, (70733/500000)⟩, ⟨479, true, (26293/100000)⟩, ⟨569, true, (72049/500000)⟩, ⟨139, true, (303813/1000000)⟩, ⟨179, true, (117813/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨125, false, (744677101103/1000000000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 29, 30, 34, 36, 37, 40, 41, 44, 45, 47, 48, 50, 51, 54, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [50, 69, 77, 13, 8, 29], ⟨469, true, (90849/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [50, 62, 11, 13, 29, 64, 36], ⟨567, true, (131987/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 2, 7, 71, 73, 67, 24], ⟨368, true, (127173/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [50, 17, 19, 29, 74, 68, 25], ⟨378, true, (54951/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [29, 62, 36, 73, 28, 63, 37], ⟨569, true, (72063/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [51, 39, 72, 31, 26, 12], ⟨237, true, (36359/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [51, 23, 22, 74, 36, 69, 29], ⟨367, true, (31357/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [45, 60, 39, 23, 13, 67, 8], ⟨457, true, (82253/500000)⟩⟩]
def state68 : List Endpoint := [⟨457, true, (82253/500000)⟩, ⟨367, true, (31357/250000)⟩, ⟨237, true, (36359/250000)⟩, ⟨569, true, (72063/500000)⟩, ⟨378, true, (54951/250000)⟩, ⟨368, true, (127173/1000000)⟩, ⟨567, true, (131987/1000000)⟩, ⟨469, true, (90849/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [46, 61, 40, 24, 37, 26, 7], ⟨479, true, (262971/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [47, 62, 41, 25, 33, 64, 4], ⟨579, true, (8843/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [12, 41, 77, 42, 89, 37, 83], ⟨17, true, (127661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [54, 12, 74, 31, 5, 37, 79], ⟨267, true, (79577/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [55, 13, 75, 32, 73, 3, 2], ⟨679, true, (140323/1000000)⟩⟩, ⟨.polynomial 56, [71, 0], ⟨249, true, (740173/1000000)⟩⟩, ⟨.polynomial 2, [90, 89, 6], ⟨45, true, (175253/500000)⟩⟩, ⟨.polynomial 57, [91, 4, 29], ⟨14, true, (379993/1000000)⟩⟩]
def state69 : List Endpoint := [⟨14, true, (379993/1000000)⟩, ⟨45, true, (175253/500000)⟩, ⟨249, true, (740173/1000000)⟩, ⟨679, true, (140323/1000000)⟩, ⟨267, true, (79577/500000)⟩, ⟨17, true, (127661/1000000)⟩, ⟨579, true, (8843/62500)⟩, ⟨479, true, (262971/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 58, [91, 88, 14], ⟨56, true, (317987/1000000)⟩⟩, ⟨.polynomial 60, [11, 84, 78], ⟨239, true, (82859/250000)⟩⟩, ⟨.polynomial 82, [87, 29, 19], ⟨245, true, (70847/200000)⟩⟩, ⟨.polynomial 61, [88, 7, 77], ⟨247, true, (172577/500000)⟩⟩, ⟨.polynomial 62, [66, 87, 11], ⟨247, false, (514621/1000000)⟩⟩, ⟨.polynomial 62, [67, 1, 88], ⟨479, false, (216219/500000)⟩⟩, ⟨.polynomial 63, [90, 89, 12], ⟨259, true, (5117/15625)⟩⟩, ⟨.polynomial 64, [43, 86, 24], ⟨345, true, (148903/500000)⟩⟩]
def state70 : List Endpoint := [⟨345, true, (148903/500000)⟩, ⟨259, true, (5117/15625)⟩, ⟨479, false, (216219/500000)⟩, ⟨247, false, (514621/1000000)⟩, ⟨247, true, (172577/500000)⟩, ⟨245, true, (70847/200000)⟩, ⟨239, true, (82859/250000)⟩, ⟨56, true, (317987/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨345, true, (148903/500000)⟩, ⟨259, true, (5117/15625)⟩, ⟨479, false, (216219/500000)⟩, ⟨247, false, (514621/1000000)⟩, ⟨247, true, (172577/500000)⟩, ⟨245, true, (70847/200000)⟩, ⟨239, true, (82859/250000)⟩, ⟨56, true, (317987/1000000)⟩, ⟨14, true, (379993/1000000)⟩, ⟨45, true, (175253/500000)⟩, ⟨249, true, (740173/1000000)⟩, ⟨267, true, (79577/500000)⟩, ⟨17, true, (127661/1000000)⟩, ⟨579, true, (8843/62500)⟩, ⟨479, true, (262971/1000000)⟩, ⟨367, true, (31357/250000)⟩, ⟨569, true, (72063/500000)⟩, ⟨378, true, (54951/250000)⟩, ⟨368, true, (127173/1000000)⟩, ⟨269, false, (592057/1000000)⟩, ⟨135, false, (702213/1000000)⟩, ⟨248, true, (138637/1000000)⟩, ⟨24, true, (443711/1000000)⟩, ⟨147, true, (39833/250000)⟩, ⟨129, true, (115277/1000000)⟩, ⟨359, true, (261589/1000000)⟩, ⟨346, true, (100533/1000000)⟩, ⟨234, true, (65907/500000)⟩, ⟨139, true, (303813/1000000)⟩, ⟨179, true, (117813/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨349, false, (779598832501/1000000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨289, false, (13603/15625)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (562971/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 20, 21, 26, 27, 28, 33, 38, 39, 43, 44, 45, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 65, [26, 15, 49], ⟨347, true, (318961/1000000)⟩⟩, ⟨.polynomial 66, [55, 19, 46], ⟨358, true, (313173/1000000)⟩⟩, ⟨.polynomial 68, [55, 19, 45], ⟨138, true, (101451/250000)⟩⟩, ⟨.polynomial 8, [25, 27, 72, 13, 41], ⟨29, true, (141097/1000000)⟩⟩, ⟨.polynomial 86, [31, 62, 10, 8, 41], ⟨237, true, (145481/1000000)⟩⟩, ⟨.polynomial 83, [67, 15, 11, 26, 41], ⟨234, true, (131847/1000000)⟩⟩, ⟨.polynomial 72, [68, 31, 12, 4, 38], ⟨235, true, (204571/1000000)⟩⟩, ⟨.polynomial 73, [16, 67, 74, 12, 48], ⟨456, true, (104287/1000000)⟩⟩]
def state71 : List Endpoint := [⟨456, true, (104287/1000000)⟩, ⟨235, true, (204571/1000000)⟩, ⟨234, true, (131847/1000000)⟩, ⟨237, true, (145481/1000000)⟩, ⟨29, true, (141097/1000000)⟩, ⟨138, true, (101451/250000)⟩, ⟨358, true, (313173/1000000)⟩, ⟨347, true, (318961/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 13, [16, 68, 75, 69, 49], ⟨146, true, (158929/1000000)⟩⟩, ⟨.polynomial 14, [3, 0, 69, 66, 47], ⟨346, true, (100539/1000000)⟩⟩, ⟨.polynomial 75, [10, 56, 65, 60, 41], ⟨359, true, (32701/125000)⟩⟩, ⟨.polynomial 15, [68, 57, 39, 62, 31], ⟨149, true, (169629/1000000)⟩⟩, ⟨.polynomial 77, [16, 41, 70, 35, 14], ⟨127, true, (128299/1000000)⟩⟩, ⟨.polynomial 78, [9, 1, 76, 23, 52], ⟨129, true, (14411/125000)⟩⟩, ⟨.polynomial 79, [5, 72, 58, 24, 63, 0, 33], ⟨147, true, (159339/1000000)⟩⟩, ⟨.polynomial 23, [37, 69, 75, 83, 82, 8, 50], ⟨26, true, (51551/200000)⟩⟩]
def state72 : List Endpoint := [⟨26, true, (51551/200000)⟩, ⟨147, true, (159339/1000000)⟩, ⟨129, true, (14411/125000)⟩, ⟨127, true, (128299/1000000)⟩, ⟨149, true, (169629/1000000)⟩, ⟨359, true, (32701/125000)⟩, ⟨346, true, (100539/1000000)⟩, ⟨146, true, (158929/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 87, [38, 69, 24, 11, 85, 15, 54], ⟨37, true, (148417/1000000)⟩⟩, ⟨.polynomial 25, [11, 33, 27, 71, 23, 9, 50], ⟨256, true, (157007/1000000)⟩⟩, ⟨.polynomial 80, [40, 47, 26, 76, 87, 32, 56], ⟨79, true, (13179/100000)⟩⟩, ⟨.polynomial 34, [3, 86, 79], ⟨24, true, (88751/200000)⟩⟩, ⟨.polynomial 36, [86, 32, 5], ⟨14, true, (19/50)⟩⟩, ⟨.polynomial 38, [87, 2, 35], ⟨49, true, (487761/1000000)⟩⟩, ⟨.polynomial 40, [17, 80, 74], ⟨239, true, (331481/1000000)⟩⟩, ⟨.polynomial 41, [83, 5, 15], ⟨245, true, (177147/500000)⟩⟩]
def state73 : List Endpoint := [⟨245, true, (177147/500000)⟩, ⟨239, true, (331481/1000000)⟩, ⟨49, true, (487761/1000000)⟩, ⟨14, true, (19/50)⟩, ⟨24, true, (88751/200000)⟩, ⟨79, true, (13179/100000)⟩, ⟨256, true, (157007/1000000)⟩, ⟨37, true, (148417/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 44, [11, 35, 68], ⟨126, true, (380453/1000000)⟩⟩, ⟨.polynomial 45, [15, 79, 17], ⟨345, true, (148913/500000)⟩⟩, ⟨.polynomial 84, [16, 41, 75], ⟨347, true, (318967/1000000)⟩⟩, ⟨.polynomial 55, [1], ⟨135, false, (351087/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [69, 88, 95, 12, 24, 65], ⟨269, false, (592053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [70, 89, 96, 13, 38, 5], ⟨456, true, (13037/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [71, 90, 97, 14, 9, 91], ⟨146, true, (15893/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [72, 91, 98, 15, 9, 41], ⟨469, true, (181709/1000000)⟩⟩]
def state74 : List Endpoint := [⟨469, true, (181709/1000000)⟩, ⟨146, true, (15893/100000)⟩, ⟨456, true, (13037/125000)⟩, ⟨269, false, (592053/1000000)⟩, ⟨135, false, (351087/500000)⟩, ⟨347, true, (318967/1000000)⟩, ⟨345, true, (148913/500000)⟩, ⟨126, true, (380453/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨469, true, (181709/1000000)⟩, ⟨146, true, (15893/100000)⟩, ⟨456, true, (13037/125000)⟩, ⟨269, false, (592053/1000000)⟩, ⟨135, false, (351087/500000)⟩, ⟨347, true, (318967/1000000)⟩, ⟨126, true, (380453/1000000)⟩, ⟨239, true, (331481/1000000)⟩, ⟨14, true, (19/50)⟩, ⟨24, true, (88751/200000)⟩, ⟨79, true, (13179/100000)⟩, ⟨37, true, (148417/1000000)⟩, ⟨147, true, (159339/1000000)⟩, ⟨129, true, (14411/125000)⟩, ⟨127, true, (128299/1000000)⟩, ⟨149, true, (169629/1000000)⟩, ⟨359, true, (32701/125000)⟩, ⟨234, true, (131847/1000000)⟩, ⟨138, true, (101451/250000)⟩, ⟨259, true, (5117/15625)⟩, ⟨247, false, (514621/1000000)⟩, ⟨247, true, (172577/500000)⟩, ⟨56, true, (317987/1000000)⟩, ⟨249, true, (740173/1000000)⟩, ⟨267, true, (79577/500000)⟩, ⟨17, true, (127661/1000000)⟩, ⟨579, true, (8843/62500)⟩, ⟨479, true, (262971/1000000)⟩, ⟨569, true, (72063/500000)⟩, ⟨139, true, (303813/1000000)⟩, ⟨179, true, (117813/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨134, false, (2050923517/2500000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨39, false, (731048138171/1000000000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 15, 17, 18, 19, 20, 21, 26, 29, 33, 35, 36, 39, 42, 43, 44, 45, 46, 48, 60, 61, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [39, 51, 10, 11, 22, 53, 28], ⟨567, true, (132001/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [38, 2, 7, 59, 18, 56], ⟨346, true, (5027/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [39, 3, 8, 60, 62, 56, 20], ⟨368, true, (127209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [23, 51, 27, 61, 22, 52, 29], ⟨569, true, (72069/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [40, 31, 60, 25, 21, 11], ⟨237, true, (145503/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [36, 48, 29, 19, 28, 20, 5], ⟨479, true, (26299/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [37, 49, 30, 20, 25, 51, 2], ⟨579, true, (70749/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [42, 9, 60, 5, 2, 28, 64], ⟨267, true, (39797/250000)⟩⟩]
def state75 : List Endpoint := [⟨267, true, (39797/250000)⟩, ⟨579, true, (70749/500000)⟩, ⟨479, true, (26299/100000)⟩, ⟨237, true, (145503/1000000)⟩, ⟨569, true, (72069/500000)⟩, ⟨368, true, (127209/1000000)⟩, ⟨346, true, (5027/50000)⟩, ⟨567, true, (132001/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [43, 10, 61, 6, 59, 2, 1], ⟨679, true, (140331/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [43, 21, 61, 14, 44, 41], ⟨457, false, (336541/1000000)⟩⟩, ⟨.polynomial 56, [58, 1], ⟨249, true, (740181/1000000)⟩⟩, ⟨.polynomial 60, [6, 67, 62], ⟨239, true, (331503/1000000)⟩⟩, ⟨.polynomial 61, [70, 4, 60], ⟨247, true, (86297/250000)⟩⟩, ⟨.polynomial 62, [49, 0, 69], ⟨479, false, (108101/250000)⟩⟩, ⟨.polynomial 66, [67, 11, 58], ⟨358, true, (313209/1000000)⟩⟩, ⟨.polynomial 71, [14, 59, 56], ⟨578, true, (318001/1000000)⟩⟩]
def state76 : List Endpoint := [⟨578, true, (318001/1000000)⟩, ⟨358, true, (313209/1000000)⟩, ⟨479, false, (108101/250000)⟩, ⟨247, true, (86297/250000)⟩, ⟨239, true, (331503/1000000)⟩, ⟨249, true, (740181/1000000)⟩, ⟨457, false, (336541/1000000)⟩, ⟨679, true, (140331/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨578, true, (318001/1000000)⟩, ⟨358, true, (313209/1000000)⟩, ⟨479, false, (108101/250000)⟩, ⟨247, true, (86297/250000)⟩, ⟨239, true, (331503/1000000)⟩, ⟨249, true, (740181/1000000)⟩, ⟨457, false, (336541/1000000)⟩, ⟨267, true, (39797/250000)⟩, ⟨479, true, (26299/100000)⟩, ⟨146, true, (15893/100000)⟩, ⟨269, false, (592053/1000000)⟩, ⟨135, false, (351087/500000)⟩, ⟨14, true, (19/50)⟩, ⟨24, true, (88751/200000)⟩, ⟨147, true, (159339/1000000)⟩, ⟨129, true, (14411/125000)⟩, ⟨359, true, (32701/125000)⟩, ⟨234, true, (131847/1000000)⟩, ⟨17, true, (127661/1000000)⟩, ⟨139, true, (303813/1000000)⟩, ⟨179, true, (117813/1000000)⟩, ⟨126, false, (116987/200000)⟩, ⟨389, false, (313153065203/500000000000)⟩, ⟨345, false, (437029/1000000)⟩, ⟨249, false, (13603/15625)⟩, ⟨124, false, (531482479/625000000)⟩, ⟨49, false, (12573097819/15625000000)⟩, ⟨24, false, (613735061/976562500)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (449076483/2500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (562971/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 8, 10, 17, 19, 20, 24, 25, 28, 29, 32, 33, 41, 45, 46, 47, 49, 51, 52, 53, 54, 56, 58, 59, 61, 62, 63, 64, 66, 67, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 8, [13, 15, 48, 5, 25], ⟨29, true, (14111/100000)⟩⟩, ⟨.polynomial 86, [18, 39, 5, 4, 25], ⟨237, true, (36381/250000)⟩⟩, ⟨.polynomial 72, [43, 18, 6, 3, 24], ⟨235, true, (204627/1000000)⟩⟩, ⟨.polynomial 15, [40, 33, 22, 37, 14], ⟨149, true, (169639/1000000)⟩⟩, ⟨.polynomial 89, [49, 4, 48, 35, 10], ⟨78, true, (6599/40000)⟩⟩, ⟨.polynomial 77, [8, 25, 43, 19, 7], ⟨127, true, (401/3125)⟩⟩, ⟨.polynomial 78, [5, 2, 48, 11, 32], ⟨129, true, (57647/500000)⟩⟩, ⟨.polynomial 79, [16, 45, 36, 12, 40, 0, 17], ⟨147, true, (159343/1000000)⟩⟩]
def state77 : List Endpoint := [⟨147, true, (159343/1000000)⟩, ⟨129, true, (57647/500000)⟩, ⟨127, true, (401/3125)⟩, ⟨78, true, (6599/40000)⟩, ⟨149, true, (169639/1000000)⟩, ⟨235, true, (204627/1000000)⟩, ⟨237, true, (36381/250000)⟩, ⟨29, true, (14111/100000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 23, [21, 44, 47, 55, 54, 5, 31], ⟨26, true, (16111/62500)⟩⟩, ⟨.polynomial 80, [22, 29, 21, 47, 57, 17, 34], ⟨79, true, (131799/1000000)⟩⟩, ⟨.polynomial 34, [1, 56, 49], ⟨24, true, (6934/15625)⟩⟩, ⟨.polynomial 38, [56, 1, 19], ⟨49, true, (487789/1000000)⟩⟩, ⟨.polynomial 90, [30, 7, 40], ⟨18, true, (96409/250000)⟩⟩, ⟨.polynomial 40, [11, 51, 48], ⟨239, true, (82881/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [41, 53, 60, 5, 2, 19], ⟨469, true, (90857/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [36, 44, 22, 9, 20, 11, 0], ⟨479, true, (262999/1000000)⟩⟩]
def state78 : List Endpoint := [⟨479, true, (262999/1000000)⟩, ⟨469, true, (90857/500000)⟩, ⟨239, true, (82881/250000)⟩, ⟨18, true, (96409/250000)⟩, ⟨49, true, (487789/1000000)⟩, ⟨24, true, (6934/15625)⟩, ⟨79, true, (131799/1000000)⟩, ⟨26, true, (16111/62500)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-96409/250000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-82881/250000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-740181/1000000),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-313209/1000000),[])]
def factor10 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-159343/1000000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-262999/1000000),[])]
def factor23 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation31
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation31
def factor31 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor32 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-6934/15625),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (96409/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((96409/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨239, true, (82881/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((82881/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (740181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((740181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (313209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((313209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (159343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((159343/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (262999/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((262999/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation31.terms (by simpa [CoordinateRelation31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨24, true, (6934/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((6934/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((172799/1000000),(117359/250000)), ((2137/15625),(443019/1000000)), ((571739/1000000),(768021/1000000)), ((571739/1000000),(768021/1000000)), ((571739/1000000),(768021/1000000)), ((39371/62500),(426391/500000)), ((661491/1000000),(852107/1000000)), ((97081/250000),(633503/1000000)), ((229309/1000000),(527519/1000000)), ((177949/500000),(82343/125000)), ((8817/10000),1), ((73609/500000),(203553/500000)), ((2137/15625),(353569/1000000)), ((856997/1000000),1)]

def box0 : Box := [((28151/200000),(473691/1000000)), ((129423/1000000),(458603/1000000)), ((562971/1000000),(790127/1000000)), ((562971/1000000),(790127/1000000)), ((562971/1000000),(790127/1000000)), ((605527/1000000),(859327/1000000)), ((130507/200000),(858083/1000000)), ((365831/1000000),(65717/100000)), ((222023/1000000),(140009/250000)), ((32643/100000),(692049/1000000)), ((435083/500000),1), ((70379/500000),(434279/1000000)), ((129423/1000000),(72209/200000)), ((211273/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(28151/200000)⟩, ⟨1,1,true,(129423/1000000)⟩, ⟨2,11,false,(434279/1000000)⟩, ⟨3,0,false,(473691/1000000)⟩, ⟨4,12,true,(129423/1000000)⟩, ⟨5,11,true,(70379/500000)⟩, ⟨6,1,false,(458603/1000000)⟩, ⟨7,12,false,(72209/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmppmpmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((28151/200000),(473691/1000000)), ((129423/1000000),(458603/1000000)), ((562971/1000000),(781843/1000000)), ((282829/500000),(790127/1000000)), ((562971/1000000),(790127/1000000)), ((612573/1000000),(429621/500000)), ((130507/200000),(171357/200000)), ((365831/1000000),(65717/100000)), ((222023/1000000),(140009/250000)), ((32643/100000),(692049/1000000)), ((43809/50000),1), ((70379/500000),(86301/200000)), ((129423/1000000),(72209/200000)), ((425109/500000),1)]
def cutGroup1 : List Cut := [⟨7,13,true,(425109/500000)⟩, ⟨8,5,true,(612573/1000000)⟩, ⟨9,2,false,(781843/1000000)⟩, ⟨9,10,true,(43809/50000)⟩, ⟨10,3,true,(282829/500000)⟩, ⟨11,5,false,(429621/500000)⟩, ⟨12,6,false,(171357/200000)⟩, ⟨13,11,false,(86301/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((28151/200000),(473691/1000000)), ((129423/1000000),(458603/1000000)), ((562971/1000000),(781843/1000000)), ((282829/500000),(790127/1000000)), ((562971/1000000),(790127/1000000)), ((612573/1000000),(429621/500000)), ((655971/1000000),(171357/200000)), ((234/625),(651809/1000000)), ((222423/1000000),(550783/1000000)), ((328093/1000000),(342277/500000)), ((43809/50000),1), ((70379/500000),(86301/200000)), ((129423/1000000),(72209/200000)), ((425109/500000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(163133/250000)⟩, ⟨15,9,false,(342277/500000)⟩, ⟨16,7,false,(651809/1000000)⟩, ⟨17,9,true,(328093/1000000)⟩, ⟨18,7,true,(234/625)⟩, ⟨19,8,true,(222423/1000000)⟩, ⟨20,6,true,(655971/1000000)⟩, ⟨21,8,false,(550783/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((71273/500000),(473691/1000000)), ((65043/500000),(458603/1000000)), ((562971/1000000),(781843/1000000)), ((282829/500000),(790127/1000000)), ((562971/1000000),(781843/1000000)), ((612573/1000000),(428727/500000)), ((655971/1000000),(171357/200000)), ((234/625),(651809/1000000)), ((222423/1000000),(550783/1000000)), ((328093/1000000),(10486/15625)), ((43809/50000),1), ((71273/500000),(86301/200000)), ((65043/500000),(72209/200000)), ((425109/500000),1)]
def cutGroup3 : List Cut := [⟨22,9,false,(682623/1000000)⟩, ⟨23,9,false,(10486/15625)⟩, ⟨24,4,false,(781843/1000000)⟩, ⟨25,0,true,(71273/500000)⟩, ⟨26,11,true,(71273/500000)⟩, ⟨27,5,false,(428727/500000)⟩, ⟨28,12,true,(65043/500000)⟩, ⟨29,1,true,(65043/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((4919/31250),(235909/500000)), ((8303/62500),(458603/1000000)), ((282829/500000),(781843/1000000)), ((282829/500000),(781843/1000000)), ((282829/500000),(781843/1000000)), ((612573/1000000),(428727/500000)), ((655971/1000000),(171357/200000)), ((234/625),(651809/1000000)), ((222423/1000000),(550783/1000000)), ((328093/1000000),(10486/15625)), ((43809/50000),1), ((71273/500000),(420097/1000000)), ((65043/500000),(72209/200000)), ((425109/500000),1)]
def cutGroup4 : List Cut := [⟨30,3,false,(781843/1000000)⟩, ⟨30,4,true,(282829/500000)⟩, ⟨31,2,true,(282829/500000)⟩, ⟨0,0,true,(142691/1000000)⟩, ⟨32,0,true,(4919/31250)⟩, ⟨1,1,true,(8303/62500)⟩, ⟨2,11,false,(420097/1000000)⟩, ⟨3,0,false,(235909/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((4919/31250),(235909/500000)), ((8303/62500),(450319/1000000)), ((282829/500000),(774543/1000000)), ((282829/500000),(781843/1000000)), ((282829/500000),(781843/1000000)), ((124407/200000),(428727/500000)), ((655971/1000000),(171357/200000)), ((234/625),(651809/1000000)), ((222423/1000000),(550783/1000000)), ((328093/1000000),(10486/15625)), ((878867/1000000),1), ((71649/500000),(420097/1000000)), ((8303/62500),(71463/200000)), ((106697/125000),1)]
def cutGroup5 : List Cut := [⟨4,12,true,(8303/62500)⟩, ⟨5,11,true,(71649/500000)⟩, ⟨6,1,false,(450319/1000000)⟩, ⟨7,12,false,(71463/200000)⟩, ⟨7,13,true,(106697/125000)⟩, ⟨8,5,true,(124407/200000)⟩, ⟨9,2,false,(774543/1000000)⟩, ⟨9,10,true,(878867/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((4919/31250),(235909/500000)), ((8303/62500),(450319/1000000)), ((282829/500000),(774543/1000000)), ((568491/1000000),(781843/1000000)), ((282829/500000),(781843/1000000)), ((124407/200000),(428351/500000)), ((329329/500000),(854357/1000000)), ((190939/500000),(641499/1000000)), ((28231/125000),(550783/1000000)), ((170921/500000),(10486/15625)), ((878867/1000000),1), ((71649/500000),(420097/1000000)), ((8303/62500),(71463/200000)), ((106697/125000),1)]
def cutGroup6 : List Cut := [⟨10,3,true,(568491/1000000)⟩, ⟨11,5,false,(428351/500000)⟩, ⟨12,6,false,(854357/1000000)⟩, ⟨14,7,false,(641499/1000000)⟩, ⟨17,9,true,(170921/500000)⟩, ⟨18,7,true,(190939/500000)⟩, ⟨19,8,true,(28231/125000)⟩, ⟨20,6,true,(329329/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((4919/31250),(235909/500000)), ((133301/1000000),(450319/1000000)), ((282829/500000),(774543/1000000)), ((568491/1000000),(774543/1000000)), ((282829/500000),(774543/1000000)), ((124407/200000),(26721/31250)), ((329329/500000),(854357/1000000)), ((190939/500000),(641499/1000000)), ((28231/125000),(538917/1000000)), ((170921/500000),(83137/125000)), ((878867/1000000),1), ((4529/31250),(420097/1000000)), ((133301/1000000),(71463/200000)), ((106697/125000),1)]
def cutGroup7 : List Cut := [⟨21,8,false,(538917/1000000)⟩, ⟨23,9,false,(83137/125000)⟩, ⟨24,4,false,(774543/1000000)⟩, ⟨26,11,true,(4529/31250)⟩, ⟨27,5,false,(26721/31250)⟩, ⟨28,12,true,(133301/1000000)⟩, ⟨29,1,true,(133301/1000000)⟩, ⟨30,3,false,(774543/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((172799/1000000),(117359/250000)), ((136309/1000000),(450319/1000000)), ((568491/1000000),(774543/1000000)), ((568491/1000000),(774543/1000000)), ((568491/1000000),(774543/1000000)), ((124407/200000),(26721/31250)), ((329329/500000),(854357/1000000)), ((190939/500000),(641499/1000000)), ((28231/125000),(538917/1000000)), ((170921/500000),(83137/125000)), ((878867/1000000),1), ((72857/500000),(203553/500000)), ((136309/1000000),(71463/200000)), ((106697/125000),1)]
def cutGroup8 : List Cut := [⟨30,4,true,(568491/1000000)⟩, ⟨31,2,true,(568491/1000000)⟩, ⟨32,0,true,(172799/1000000)⟩, ⟨1,1,true,(136309/1000000)⟩, ⟨2,11,false,(203553/500000)⟩, ⟨3,0,false,(117359/250000)⟩, ⟨4,12,true,(136309/1000000)⟩, ⟨5,11,true,(72857/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((172799/1000000),(117359/250000)), ((136309/1000000),(443019/1000000)), ((568491/1000000),(768021/1000000)), ((571739/1000000),(774543/1000000)), ((568491/1000000),(774543/1000000)), ((39371/62500),(427143/500000)), ((329329/500000),(854357/1000000)), ((190939/500000),(641499/1000000)), ((28231/125000),(538917/1000000)), ((170921/500000),(83137/125000)), ((8817/10000),1), ((72857/500000),(203553/500000)), ((136309/1000000),(353569/1000000)), ((856997/1000000),1)]
def cutGroup9 : List Cut := [⟨6,1,false,(443019/1000000)⟩, ⟨7,12,false,(353569/1000000)⟩, ⟨7,13,true,(856997/1000000)⟩, ⟨8,5,true,(39371/62500)⟩, ⟨9,2,false,(768021/1000000)⟩, ⟨9,10,true,(8817/10000)⟩, ⟨10,3,true,(571739/1000000)⟩, ⟨11,5,false,(427143/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((172799/1000000),(117359/250000)), ((136309/1000000),(443019/1000000)), ((568491/1000000),(768021/1000000)), ((571739/1000000),(774543/1000000)), ((568491/1000000),(774543/1000000)), ((39371/62500),(427143/500000)), ((661491/1000000),(852107/1000000)), ((97081/250000),(633503/1000000)), ((229309/1000000),(527519/1000000)), ((177949/500000),(82343/125000)), ((8817/10000),1), ((72857/500000),(203553/500000)), ((136309/1000000),(353569/1000000)), ((856997/1000000),1)]
def cutGroup10 : List Cut := [⟨12,6,false,(852107/1000000)⟩, ⟨14,7,false,(633503/1000000)⟩, ⟨17,9,true,(177949/500000)⟩, ⟨18,7,true,(97081/250000)⟩, ⟨19,8,true,(229309/1000000)⟩, ⟨20,6,true,(661491/1000000)⟩, ⟨21,8,false,(527519/1000000)⟩, ⟨23,9,false,(82343/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨24,4,false,(768021/1000000)⟩, ⟨26,11,true,(73609/500000)⟩, ⟨27,5,false,(426391/500000)⟩, ⟨28,12,true,(2137/15625)⟩, ⟨29,1,true,(2137/15625)⟩, ⟨30,3,false,(768021/1000000)⟩, ⟨30,4,true,(571739/1000000)⟩, ⟨31,2,true,(571739/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS hFPR hHPR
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  exact coordinate_bounds p hbox hs hstate78


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) false, Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) true, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) true :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-59382257821/250000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-10223165713/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-24794888541/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((14922328523/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1423513713/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-77414571987/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((12289232579/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((971912483/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-13872839399/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-10604273233/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-2211/50000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-3400728653/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((5564499927/500000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-29836742469/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-8249613981/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht15 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((614542115431/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,8,7) false) := by
    apply Bracket.fact_intro (1,8,7) false
    change sarea (W 1) (W 8) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (1,8,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (4,1,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
          [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((6308302263/10000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (1,8,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨578, false, (304411017321/500000000000)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨139, false, (3960490351/7812500000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨358, false, (428261/1000000)⟩, ⟨135, false, (768021/1000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨128, false, (6186154569/7812500000)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨245, false, (614542115431/1000000000000)⟩, ⟨89, false, (836245648589/1000000000000)⟩, ⟨18, false, (679983/1000000)⟩, ⟨58, false, (846847745201/1000000000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨14, false, (679983/1000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨38, false, (43379950813/100000000000)⟩, ⟨35, false, (768021/1000000)⟩, ⟨34, false, (139751110057/200000000000)⟩, ⟨12, false, (301245388677/1000000000000)⟩, ⟨25, false, (74448329859/125000000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (222753738219/1000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (67477819541/500000000000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (21817/100000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨349, true, (435763679091/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (1831402589/15625000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (153686319479/500000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (132710133099/1000000000000)⟩, ⟨36, true, (59382257821/250000000000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨26, true, (143781906509/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,8) true (304411017321/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((304411017321/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (302670151963/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((302670151963/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (3960490351/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((3960490351/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (149492912359/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((149492912359/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (428261/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((428261/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (768021/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((768021/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (762327862391/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((762327862391/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (804320830621/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((804320830621/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (428261/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((428261/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (13488/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((13488/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (6186154569/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((6186154569/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (180043713891/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((180043713891/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (13488/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((13488/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (13143584493/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((13143584493/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (614542115431/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((614542115431/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (836245648589/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((836245648589/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (679983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((679983/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (846847745201/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((846847745201/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2414496169/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2414496169/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (679983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((679983/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (29955572167/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((29955572167/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (174101027213/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((174101027213/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (43379950813/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((43379950813/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (768021/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((768021/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (139751110057/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((139751110057/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (301245388677/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((301245388677/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (74448329859/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((74448329859/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (120342965623/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((120342965623/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (222753738219/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-222753738219/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (67477819541/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-67477819541/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (195679169379/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-195679169379/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (21817/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-21817/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (571739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-571739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (435763679091/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-435763679091/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (1831402589/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-1831402589/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (153686319479/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-153686319479/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (132710133099/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-132710133099/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (59382257821/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-59382257821/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (571739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-571739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (143781906509/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-143781906509/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,7,8⟩
def clause : Clause := [[(1,[45, 78]), (-1,[47, 58]), (-1,[48, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,5,1,7,9⟩
def clause : Clause := [[(-1,[135, 379]), (1,[357, 139]), (-1,[359, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (-1,[137, 158]), (1,[138, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (1,[68, 578]), (-1,[78, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 3 7 9
def clause : Clause := [[(1,[237, 49]), (-1,[379, 24]), (-1,[279, 34]), (-1,[239, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 3 1 7 8
def clause : Clause := [[(-1,[137, 48]), (-1,[178, 34]), (1,[378, 14]), (-1,[138, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(-1,[45, 178]), (1,[457, 18]), (-1,[57, 148]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (-1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (5,7,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨2,3,4,7,9⟩
def clause : Clause := [[(-1,[234, 279]), (1,[237, 249]), (-1,[239, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,0,2,3,1⟩
def clause : Clause := [[(-1,[24, 134]), (1,[34, 124]), (-1,[14, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,5,1,8)
def clause : Clause := [[(1,[135]), (-1,[138]), (1,[358]), (-1,[158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,7,2,3,8) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.2
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [84, 79, 62], ⟨24, true, (329781/1000000)⟩⟩, ⟨.polynomial 1, [83, 80, 54], ⟨34, true, (423529/1000000)⟩⟩, ⟨.polynomial 2, [80, 77, 43], ⟨45, true, (64191/200000)⟩⟩, ⟨.polynomial 3, [37, 35, 33], ⟨158, true, (408753/1000000)⟩⟩, ⟨.polynomial 4, [2, 79, 87, 82, 24], ⟨37, true, (30899/200000)⟩⟩, ⟨.polynomial 5, [83, 79, 82, 80, 25], ⟨78, true, (75519/500000)⟩⟩, ⟨.polynomial 6, [92, 69, 91, 74, 33], ⟨123, true, (121637/1000000)⟩⟩, ⟨.polynomial 7, [6, 64, 92, 67, 20], ⟨29, true, (61339/500000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (61339/500000)⟩, ⟨123, true, (121637/1000000)⟩, ⟨78, true, (75519/500000)⟩, ⟨37, true, (30899/200000)⟩, ⟨158, true, (408753/1000000)⟩, ⟨45, true, (64191/200000)⟩, ⟨34, true, (423529/1000000)⟩, ⟨24, true, (329781/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 64, 69, 65, 20], ⟨127, true, (2253/20000)⟩⟩, ⟨.polynomial 9, [95, 57, 92, 75, 31], ⟨235, true, (36477/200000)⟩⟩, ⟨.polynomial 10, [3, 62, 76, 64, 13], ⟨234, true, (31713/250000)⟩⟩, ⟨.polynomial 11, [61, 54, 58, 57, 13], ⟨357, true, (14491/100000)⟩⟩, ⟨.polynomial 12, [9, 74, 91, 76, 39], ⟨456, true, (97113/1000000)⟩⟩, ⟨.polynomial 13, [93, 75, 92, 76, 40], ⟨146, true, (30077/200000)⟩⟩, ⟨.polynomial 14, [3, 0, 76, 68, 27], ⟨346, true, (19881/200000)⟩⟩, ⟨.polynomial 15, [69, 48, 59, 57, 20], ⟨149, true, (155121/1000000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (155121/1000000)⟩, ⟨346, true, (19881/200000)⟩, ⟨146, true, (30077/200000)⟩, ⟨456, true, (97113/1000000)⟩, ⟨357, true, (14491/100000)⟩, ⟨234, true, (31713/250000)⟩, ⟨235, true, (36477/200000)⟩, ⟨127, true, (2253/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [70, 45, 62, 54, 19], ⟨147, true, (75663/500000)⟩⟩, ⟨.polynomial 17, [67, 46, 63, 13, 20], ⟨157, true, (152491/1000000)⟩⟩, ⟨.polynomial 18, [63, 51, 62, 14, 23], ⟨189, true, (2848/15625)⟩⟩, ⟨.polynomial 19, [93, 47, 13, 51, 19], ⟨68, true, (64541/500000)⟩⟩, ⟨.polynomial 20, [63, 19, 76, 18, 85, 98, 38], ⟨237, true, (24851/200000)⟩⟩, ⟨.polynomial 21, [67, 98, 50, 19, 66, 99, 40], ⟨378, true, (134241/1000000)⟩⟩, ⟨.polynomial 22, [21, 71, 84, 105, 101, 12, 30], ⟨26, true, (235377/1000000)⟩⟩, ⟨.polynomial 23, [86, 72, 9, 13, 85, 73, 31], ⟨126, true, (338909/1000000)⟩⟩]
def state2 : List Endpoint := [⟨126, true, (338909/1000000)⟩, ⟨26, true, (235377/1000000)⟩, ⟨378, true, (134241/1000000)⟩, ⟨237, true, (24851/200000)⟩, ⟨68, true, (64541/500000)⟩, ⟨189, true, (2848/15625)⟩, ⟨157, true, (152491/1000000)⟩, ⟨147, true, (75663/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [86, 12, 61, 14, 85, 73, 32], ⟨267, true, (131661/1000000)⟩⟩, ⟨.polynomial 25, [15, 11, 74, 88, 92, 67, 32], ⟨256, true, (13697/100000)⟩⟩, ⟨.polynomial 26, [23, 55, 101, 64, 104, 22, 42], ⟨457, true, (137959/1000000)⟩⟩, ⟨.polynomial 27, [103, 56, 97, 23, 102, 57, 43], ⟨567, true, (53391/500000)⟩⟩, ⟨.polynomial 28, [89, 9, 84, 66, 88, 57, 38], ⟨479, true, (89251/500000)⟩⟩, ⟨.polynomial 29, [88, 10, 85, 25, 87, 58, 39], ⟨579, true, (12773/125000)⟩⟩, ⟨.polynomial 30, [113, 58, 78, 100, 111, 2, 47], ⟨367, true, (110161/1000000)⟩⟩, ⟨.polynomial 31, [15, 6, 88, 68, 91, 62, 44], ⟨679, true, (28491/250000)⟩⟩]
def state3 : List Endpoint := [⟨679, true, (28491/250000)⟩, ⟨367, true, (110161/1000000)⟩, ⟨579, true, (12773/125000)⟩, ⟨479, true, (89251/500000)⟩, ⟨567, true, (53391/500000)⟩, ⟨457, true, (137959/1000000)⟩, ⟨256, true, (13697/100000)⟩, ⟨267, true, (131661/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [87, 63, 74, 1, 82, 69, 39], ⟨567, true, (125167/1000000)⟩⟩, ⟨.polynomial 33, [17, 11, 77, 68, 84, 62, 40], ⟨789, true, (173053/1000000)⟩⟩, ⟨.polynomial 34, [11, 113, 96], ⟨24, true, (421377/1000000)⟩⟩, ⟨.polynomial 35, [113, 110, 8], ⟨45, true, (323959/1000000)⟩⟩, ⟨.polynomial 36, [114, 108, 19], ⟨14, true, (168663/500000)⟩⟩, ⟨.polynomial 37, [116, 17, 73], ⟨48, true, (157541/500000)⟩⟩, ⟨.polynomial 38, [116, 107, 9], ⟨49, true, (182251/500000)⟩⟩, ⟨.polynomial 39, [114, 109, 6], ⟨56, true, (311167/1000000)⟩⟩]
def state4 : List Endpoint := [⟨56, true, (311167/1000000)⟩, ⟨49, true, (182251/500000)⟩, ⟨48, true, (157541/500000)⟩, ⟨14, true, (168663/500000)⟩, ⟨45, true, (323959/1000000)⟩, ⟨24, true, (421377/1000000)⟩, ⟨789, true, (173053/1000000)⟩, ⟨567, true, (125167/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨56, true, (311167/1000000)⟩, ⟨49, true, (182251/500000)⟩, ⟨48, true, (157541/500000)⟩, ⟨14, true, (168663/500000)⟩, ⟨45, true, (323959/1000000)⟩, ⟨24, true, (421377/1000000)⟩, ⟨789, true, (173053/1000000)⟩, ⟨567, true, (125167/1000000)⟩, ⟨679, true, (28491/250000)⟩, ⟨367, true, (110161/1000000)⟩, ⟨579, true, (12773/125000)⟩, ⟨256, true, (13697/100000)⟩, ⟨267, true, (131661/1000000)⟩, ⟨126, true, (338909/1000000)⟩, ⟨26, true, (235377/1000000)⟩, ⟨378, true, (134241/1000000)⟩, ⟨237, true, (24851/200000)⟩, ⟨68, true, (64541/500000)⟩, ⟨157, true, (152491/1000000)⟩, ⟨147, true, (75663/500000)⟩, ⟨149, true, (155121/1000000)⟩, ⟨346, true, (19881/200000)⟩, ⟨146, true, (30077/200000)⟩, ⟨456, true, (97113/1000000)⟩, ⟨234, true, (31713/250000)⟩, ⟨235, true, (36477/200000)⟩, ⟨127, true, (2253/20000)⟩, ⟨29, true, (61339/500000)⟩, ⟨37, true, (30899/200000)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨139, false, (3960490351/7812500000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨358, false, (428261/1000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨245, false, (614542115431/1000000000000)⟩, ⟨89, false, (836245648589/1000000000000)⟩, ⟨58, false, (846847745201/1000000000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨14, false, (679983/1000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨35, false, (768021/1000000)⟩, ⟨34, false, (139751110057/200000000000)⟩, ⟨12, false, (301245388677/1000000000000)⟩, ⟨25, false, (74448329859/125000000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (21817/100000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (1831402589/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (59382257821/250000000000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 35, 41, 42, 43, 44, 46, 47, 48, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 82, 83, 84, 86, 87, 88, 89, 90, 92, 94, 96, 97, 99, 100, 102, 103, 106, 109, 110, 111, 112, 113, 114, 115, 118, 119, 122, 123, 125, 126] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [16, 73, 64], ⟨239, true, (62051/200000)⟩⟩, ⟨.polynomial 41, [78, 12, 24], ⟨245, true, (327083/1000000)⟩⟩, ⟨.polynomial 42, [79, 14, 62], ⟨247, true, (317661/1000000)⟩⟩, ⟨.polynomial 43, [78, 76, 13], ⟨259, true, (36023/125000)⟩⟩, ⟨.polynomial 44, [25, 73, 27], ⟨345, true, (144759/500000)⟩⟩, ⟨.polynomial 45, [71, 14, 60], ⟨136, true, (296161/1000000)⟩⟩, ⟨.polynomial 46, [72, 21, 59], ⟨138, true, (320241/1000000)⟩⟩, ⟨.polynomial 47, [29, 66, 61], ⟨148, true, (67277/200000)⟩⟩]
def state5 : List Endpoint := [⟨148, true, (67277/200000)⟩, ⟨138, true, (320241/1000000)⟩, ⟨136, true, (296161/1000000)⟩, ⟨345, true, (144759/500000)⟩, ⟨259, true, (36023/125000)⟩, ⟨247, true, (317661/1000000)⟩, ⟨245, true, (327083/1000000)⟩, ⟨239, true, (62051/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [15, 64, 60], ⟨578, true, (311167/1000000)⟩⟩, ⟨.polynomial 49, [8, 39], ⟨123, true, (156509/1000000)⟩⟩, ⟨.polynomial 50, [6, 60], ⟨59, true, (30101/250000)⟩⟩, ⟨.polynomial 51, [14, 56], ⟨15, true, (139773/1000000)⟩⟩, ⟨.polynomial 52, [3, 44], ⟨357, true, (90451/500000)⟩⟩, ⟨.polynomial 53, [85], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 54, [9], ⟨135, false, (355241/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [66, 92, 103, 29, 64, 59], ⟨16, false, (516349/1000000)⟩⟩]
def state6 : List Endpoint := [⟨16, false, (516349/1000000)⟩, ⟨135, false, (355241/500000)⟩, ⟨145, false, (153/500)⟩, ⟨357, true, (90451/500000)⟩, ⟨15, true, (139773/1000000)⟩, ⟨59, true, (30101/250000)⟩, ⟨123, true, (156509/1000000)⟩, ⟨578, true, (311167/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [67, 93, 104, 30, 107, 55], ⟨126, false, (56679/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [68, 94, 105, 31, 44, 55], ⟨269, false, (72179/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [69, 95, 106, 32, 22, 16], ⟨456, true, (100623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [70, 96, 107, 33, 22, 97], ⟨146, true, (159399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [71, 97, 108, 34, 21, 96], ⟨469, true, (409/2500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [72, 98, 109, 35, 10, 17, 82], ⟨569, true, (63701/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 9, 108, 50, 104, 87, 79], ⟨179, true, (57761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [69, 87, 103, 51, 27, 18, 84], ⟨457, true, (75043/500000)⟩⟩]
def state7 : List Endpoint := [⟨457, true, (75043/500000)⟩, ⟨179, true, (57761/500000)⟩, ⟨569, true, (63701/500000)⟩, ⟨469, true, (409/2500)⟩, ⟨146, true, (159399/1000000)⟩, ⟨456, true, (100623/1000000)⟩, ⟨269, false, (72179/125000)⟩, ⟨126, false, (56679/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [70, 88, 104, 52, 24, 93, 2], ⟨567, true, (64883/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [70, 1, 111, 112, 27, 110], ⟨78, true, (156639/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [71, 2, 112, 113, 77, 66], ⟨247, false, (257967/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, true⟩, [72, 3, 113, 114, 75, 62], ⟨347, false, (548299/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [73, 4, 114, 115, 70, 90], ⟨578, false, (1139/2000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [71, 85, 46, 29, 121, 54, 108], ⟨236, true, (1666/15625)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [14, 85, 111, 113, 31, 50, 9], ⟨479, true, (194359/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [72, 37, 111, 5, 123, 110, 30], ⟨237, true, (66847/500000)⟩⟩]
def state8 : List Endpoint := [⟨237, true, (66847/500000)⟩, ⟨479, true, (194359/1000000)⟩, ⟨236, true, (1666/15625)⟩, ⟨578, false, (1139/2000)⟩, ⟨347, false, (548299/1000000)⟩, ⟨247, false, (257967/500000)⟩, ⟨78, true, (156639/1000000)⟩, ⟨567, true, (64883/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨237, true, (66847/500000)⟩, ⟨479, true, (194359/1000000)⟩, ⟨236, true, (1666/15625)⟩, ⟨578, false, (1139/2000)⟩, ⟨347, false, (548299/1000000)⟩, ⟨247, false, (257967/500000)⟩, ⟨567, true, (64883/500000)⟩, ⟨179, true, (57761/500000)⟩, ⟨469, true, (409/2500)⟩, ⟨146, true, (159399/1000000)⟩, ⟨456, true, (100623/1000000)⟩, ⟨269, false, (72179/125000)⟩, ⟨126, false, (56679/100000)⟩, ⟨135, false, (355241/500000)⟩, ⟨145, false, (153/500)⟩, ⟨357, true, (90451/500000)⟩, ⟨15, true, (139773/1000000)⟩, ⟨123, true, (156509/1000000)⟩, ⟨148, true, (67277/200000)⟩, ⟨138, true, (320241/1000000)⟩, ⟨136, true, (296161/1000000)⟩, ⟨259, true, (36023/125000)⟩, ⟨247, true, (317661/1000000)⟩, ⟨245, true, (327083/1000000)⟩, ⟨24, true, (421377/1000000)⟩, ⟨679, true, (28491/250000)⟩, ⟨256, true, (13697/100000)⟩, ⟨267, true, (131661/1000000)⟩, ⟨126, true, (338909/1000000)⟩, ⟨157, true, (152491/1000000)⟩, ⟨147, true, (75663/500000)⟩, ⟨149, true, (155121/1000000)⟩, ⟨234, true, (31713/250000)⟩, ⟨235, true, (36477/200000)⟩, ⟨127, true, (2253/20000)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨139, false, (3960490351/7812500000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨358, false, (428261/1000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨245, false, (614542115431/1000000000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨35, false, (768021/1000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (21817/100000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (1831402589/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (59382257821/250000000000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 25, 26, 28, 29, 30, 37, 40, 43, 44, 45, 50, 51, 52, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 77, 78, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [46, 10, 26, 75, 77, 69, 66], ⟨368, true, (121147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [46, 10, 29, 76, 33, 71], ⟨346, true, (25191/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [47, 32, 36, 24, 79, 71, 21], ⟨378, true, (178813/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [48, 33, 37, 25, 24, 64, 60], ⟨579, true, (8007/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [9, 64, 31, 79, 25, 65, 0], ⟨569, true, (8407/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [49, 6, 76, 27, 81, 77], ⟨127, true, (117899/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [49, 35, 0, 79, 8, 73, 26], ⟨367, true, (3053/25000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [19, 62, 34, 1, 30, 69, 17], ⟨457, true, (159861/1000000)⟩⟩]
def state9 : List Endpoint := [⟨457, true, (159861/1000000)⟩, ⟨367, true, (3053/25000)⟩, ⟨127, true, (117899/1000000)⟩, ⟨569, true, (8407/62500)⟩, ⟨579, true, (8007/62500)⟩, ⟨378, true, (178813/1000000)⟩, ⟨346, true, (25191/250000)⟩, ⟨368, true, (121147/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [20, 63, 35, 2, 82, 39, 16], ⟨479, true, (49061/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [21, 64, 36, 3, 30, 66, 4], ⟨579, true, (133661/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [21, 35, 81, 37, 97, 90, 89], ⟨17, true, (30739/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [52, 21, 78, 9, 11, 33, 84], ⟨267, true, (37837/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [53, 22, 79, 10, 75, 3, 2], ⟨679, true, (135641/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [17, 73, 6, 11, 81, 75, 42], ⟨156, true, (233221/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,4, true⟩, [51, 67, 11, 78, 54, 83], ⟨347, false, (67459/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [52, 68, 12, 79, 85, 33], ⟨147, true, (160251/1000000)⟩⟩]
def state10 : List Endpoint := [⟨147, true, (160251/1000000)⟩, ⟨347, false, (67459/125000)⟩, ⟨156, true, (233221/1000000)⟩, ⟨679, true, (135641/1000000)⟩, ⟨267, true, (37837/250000)⟩, ⟨17, true, (30739/250000)⟩, ⟨579, true, (133661/1000000)⟩, ⟨479, true, (49061/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [19, 68, 72, 22, 49, 16, 93], ⟨236, true, (57121/500000)⟩⟩, ⟨.polynomial 55, [77, 4], ⟨249, true, (735491/1000000)⟩⟩, ⟨.polynomial 1, [103, 102, 16], ⟨34, true, (431293/1000000)⟩⟩, ⟨.polynomial 2, [102, 101, 11], ⟨45, true, (345861/1000000)⟩⟩, ⟨.polynomial 56, [103, 9, 4], ⟨14, true, (376207/1000000)⟩⟩, ⟨.polynomial 57, [10, 99, 76], ⟨16, true, (77239/250000)⟩⟩, ⟨.polynomial 58, [22, 93, 85], ⟨239, true, (159847/500000)⟩⟩, ⟨.polynomial 59, [98, 49, 33], ⟨245, true, (330593/1000000)⟩⟩]
def state11 : List Endpoint := [⟨245, true, (330593/1000000)⟩, ⟨239, true, (159847/500000)⟩, ⟨16, true, (77239/250000)⟩, ⟨14, true, (376207/1000000)⟩, ⟨45, true, (345861/1000000)⟩, ⟨34, true, (431293/1000000)⟩, ⟨249, true, (735491/1000000)⟩, ⟨236, true, (57121/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [99, 12, 84], ⟨247, true, (84337/250000)⟩⟩, ⟨.polynomial 61, [69, 0, 96], ⟨479, false, (108221/250000)⟩⟩, ⟨.polynomial 62, [99, 97, 16], ⟨259, true, (319661/1000000)⟩⟩, ⟨.polynomial 63, [25, 94, 37], ⟨345, true, (294387/1000000)⟩⟩, ⟨.polynomial 64, [95, 27, 84], ⟨358, true, (307147/1000000)⟩⟩, ⟨.polynomial 65, [93, 22, 84], ⟨136, true, (7703/25000)⟩⟩, ⟨.polynomial 66, [94, 27, 83], ⟨138, true, (364813/1000000)⟩⟩, ⟨.polynomial 67, [95, 94, 38], ⟨139, true, (150761/500000)⟩⟩]
def state12 : List Endpoint := [⟨139, true, (150761/500000)⟩, ⟨138, true, (364813/1000000)⟩, ⟨136, true, (7703/25000)⟩, ⟨358, true, (307147/1000000)⟩, ⟨345, true, (294387/1000000)⟩, ⟨259, true, (319661/1000000)⟩, ⟨479, false, (108221/250000)⟩, ⟨247, true, (84337/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨139, true, (150761/500000)⟩, ⟨138, true, (364813/1000000)⟩, ⟨136, true, (7703/25000)⟩, ⟨358, true, (307147/1000000)⟩, ⟨345, true, (294387/1000000)⟩, ⟨259, true, (319661/1000000)⟩, ⟨479, false, (108221/250000)⟩, ⟨247, true, (84337/250000)⟩, ⟨245, true, (330593/1000000)⟩, ⟨239, true, (159847/500000)⟩, ⟨16, true, (77239/250000)⟩, ⟨14, true, (376207/1000000)⟩, ⟨45, true, (345861/1000000)⟩, ⟨34, true, (431293/1000000)⟩, ⟨249, true, (735491/1000000)⟩, ⟨236, true, (57121/500000)⟩, ⟨347, false, (67459/125000)⟩, ⟨156, true, (233221/1000000)⟩, ⟨679, true, (135641/1000000)⟩, ⟨17, true, (30739/250000)⟩, ⟨479, true, (49061/200000)⟩, ⟨367, true, (3053/25000)⟩, ⟨569, true, (8407/62500)⟩, ⟨578, false, (1139/2000)⟩, ⟨179, true, (57761/500000)⟩, ⟨146, true, (159399/1000000)⟩, ⟨269, false, (72179/125000)⟩, ⟨126, false, (56679/100000)⟩, ⟨135, false, (355241/500000)⟩, ⟨145, false, (153/500)⟩, ⟨357, true, (90451/500000)⟩, ⟨15, true, (139773/1000000)⟩, ⟨123, true, (156509/1000000)⟩, ⟨24, true, (421377/1000000)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨139, false, (3960490351/7812500000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨358, false, (428261/1000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨245, false, (614542115431/1000000000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨35, false, (768021/1000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (21817/100000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (1831402589/15625000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (59382257821/250000000000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 25, 27, 35, 39, 41, 43, 44, 45, 46, 47, 48, 49, 56, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [25, 58, 53], ⟨148, true, (345399/1000000)⟩⟩, ⟨.polynomial 3, [18, 56, 54], ⟨158, true, (419221/1000000)⟩⟩, ⟨.polynomial 4, [15, 80, 84, 81, 49], ⟨37, true, (1557/10000)⟩⟩, ⟨.polynomial 7, [36, 73, 86, 17, 47], ⟨29, true, (35007/250000)⟩⟩, ⟨.polynomial 10, [36, 71, 78, 72, 40], ⟨234, true, (33069/250000)⟩⟩, ⟨.polynomial 69, [79, 69, 14, 8, 39], ⟨235, true, (195729/1000000)⟩⟩, ⟨.polynomial 12, [18, 78, 86, 14, 56], ⟨456, true, (104551/1000000)⟩⟩, ⟨.polynomial 13, [18, 79, 87, 80, 57], ⟨146, true, (165409/1000000)⟩⟩]
def state13 : List Endpoint := [⟨146, true, (165409/1000000)⟩, ⟨456, true, (104551/1000000)⟩, ⟨235, true, (195729/1000000)⟩, ⟨234, true, (33069/250000)⟩, ⟨29, true, (35007/250000)⟩, ⟨37, true, (1557/10000)⟩, ⟨158, true, (419221/1000000)⟩, ⟨148, true, (345399/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [3, 0, 80, 76, 52], ⟨346, true, (102737/1000000)⟩⟩, ⟨.polynomial 70, [21, 65, 40, 69, 38], ⟨59, true, (73797/500000)⟩⟩, ⟨.polynomial 71, [14, 66, 76, 70, 39], ⟨359, true, (131617/500000)⟩⟩, ⟨.polynomial 15, [79, 67, 11, 72, 39], ⟨149, true, (86943/500000)⟩⟩, ⟨.polynomial 16, [80, 64, 75, 11, 48], ⟨147, true, (161653/1000000)⟩⟩, ⟨.polynomial 17, [79, 65, 76, 11, 49], ⟨157, true, (154119/1000000)⟩⟩, ⟨.polynomial 72, [21, 38, 83, 1, 20], ⟨127, true, (24951/200000)⟩⟩, ⟨.polynomial 73, [11, 3, 91, 29, 61], ⟨129, true, (60021/500000)⟩⟩]
def state14 : List Endpoint := [⟨129, true, (60021/500000)⟩, ⟨127, true, (24951/200000)⟩, ⟨157, true, (154119/1000000)⟩, ⟨147, true, (161653/1000000)⟩, ⟨149, true, (86943/500000)⟩, ⟨359, true, (131617/500000)⟩, ⟨59, true, (73797/500000)⟩, ⟨346, true, (102737/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 20, [78, 49, 85, 29, 25, 95, 62], ⟨237, true, (141113/1000000)⟩⟩, ⟨.polynomial 74, [9, 86, 71, 31, 76, 1, 43], ⟨147, true, (16443/100000)⟩⟩, ⟨.polynomial 22, [51, 83, 90, 100, 98, 12, 58], ⟨26, true, (129083/500000)⟩⟩, ⟨.polynomial 24, [91, 49, 78, 13, 26, 84, 59], ⟨267, true, (31009/200000)⟩⟩, ⟨.polynomial 75, [15, 42, 34, 85, 29, 13, 58], ⟨256, true, (156911/1000000)⟩⟩, ⟨.polynomial 32, [25, 75, 82, 42, 87, 80, 60], ⟨567, true, (2029/15625)⟩⟩, ⟨.polynomial 76, [55, 46, 33, 91, 105, 42, 66], ⟨79, true, (126581/1000000)⟩⟩, ⟨.polynomial 34, [4, 103, 95], ⟨24, true, (222083/500000)⟩⟩]
def state15 : List Endpoint := [⟨24, true, (222083/500000)⟩, ⟨79, true, (126581/1000000)⟩, ⟨567, true, (2029/15625)⟩, ⟨256, true, (156911/1000000)⟩, ⟨267, true, (31009/200000)⟩, ⟨26, true, (129083/500000)⟩, ⟨147, true, (16443/100000)⟩, ⟨237, true, (141113/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [103, 43, 6], ⟨14, true, (190193/500000)⟩⟩, ⟨.polynomial 38, [104, 2, 45], ⟨49, true, (232443/500000)⟩⟩, ⟨.polynomial 39, [104, 101, 4], ⟨56, true, (19741/62500)⟩⟩, ⟨.polynomial 40, [10, 96, 89], ⟨239, true, (327113/1000000)⟩⟩, ⟨.polynomial 41, [100, 7, 21], ⟨245, true, (177231/500000)⟩⟩, ⟨.polynomial 42, [101, 9, 88], ⟨247, true, (68209/200000)⟩⟩, ⟨.polynomial 77, [15, 10, 84], ⟨126, true, (233/625)⟩⟩, ⟨.polynomial 44, [22, 96, 24], ⟨345, true, (4692/15625)⟩⟩]
def state16 : List Endpoint := [⟨345, true, (4692/15625)⟩, ⟨126, true, (233/625)⟩, ⟨247, true, (68209/200000)⟩, ⟨245, true, (177231/500000)⟩, ⟨239, true, (327113/1000000)⟩, ⟨56, true, (19741/62500)⟩, ⟨49, true, (232443/500000)⟩, ⟨14, true, (190193/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 78, [23, 53, 91], ⟨347, true, (317857/1000000)⟩⟩, ⟨.polynomial 49, [5, 68], ⟨123, true, (165013/1000000)⟩⟩, ⟨.polynomial 79, [1, 74], ⟨357, true, (184791/1000000)⟩⟩, ⟨.polynomial 54, [3], ⟨135, false, (10933/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [86, 108, 116, 17, 32, 79], ⟨269, false, (574751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [87, 109, 117, 18, 49, 8], ⟨456, true, (1353/12500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [88, 110, 118, 19, 13, 111], ⟨146, true, (33211/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [89, 111, 119, 20, 13, 53], ⟨469, true, (23191/125000)⟩⟩]
def state17 : List Endpoint := [⟨469, true, (23191/125000)⟩, ⟨146, true, (33211/200000)⟩, ⟨456, true, (1353/12500)⟩, ⟨269, false, (574751/1000000)⟩, ⟨135, false, (10933/15625)⟩, ⟨357, true, (184791/1000000)⟩, ⟨123, true, (165013/1000000)⟩, ⟨347, true, (317857/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨469, true, (23191/125000)⟩, ⟨146, true, (33211/200000)⟩, ⟨456, true, (1353/12500)⟩, ⟨269, false, (574751/1000000)⟩, ⟨135, false, (10933/15625)⟩, ⟨357, true, (184791/1000000)⟩, ⟨123, true, (165013/1000000)⟩, ⟨345, true, (4692/15625)⟩, ⟨126, true, (233/625)⟩, ⟨247, true, (68209/200000)⟩, ⟨245, true, (177231/500000)⟩, ⟨239, true, (327113/1000000)⟩, ⟨56, true, (19741/62500)⟩, ⟨24, true, (222083/500000)⟩, ⟨79, true, (126581/1000000)⟩, ⟨256, true, (156911/1000000)⟩, ⟨267, true, (31009/200000)⟩, ⟨26, true, (129083/500000)⟩, ⟨147, true, (16443/100000)⟩, ⟨129, true, (60021/500000)⟩, ⟨127, true, (24951/200000)⟩, ⟨157, true, (154119/1000000)⟩, ⟨149, true, (86943/500000)⟩, ⟨359, true, (131617/500000)⟩, ⟨59, true, (73797/500000)⟩, ⟨235, true, (195729/1000000)⟩, ⟨234, true, (33069/250000)⟩, ⟨37, true, (1557/10000)⟩, ⟨139, true, (150761/500000)⟩, ⟨138, true, (364813/1000000)⟩, ⟨136, true, (7703/25000)⟩, ⟨358, true, (307147/1000000)⟩, ⟨259, true, (319661/1000000)⟩, ⟨16, true, (77239/250000)⟩, ⟨45, true, (345861/1000000)⟩, ⟨249, true, (735491/1000000)⟩, ⟨236, true, (57121/500000)⟩, ⟨347, false, (67459/125000)⟩, ⟨679, true, (135641/1000000)⟩, ⟨479, true, (49061/200000)⟩, ⟨578, false, (1139/2000)⟩, ⟨126, false, (56679/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨358, false, (428261/1000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨245, false, (614542115431/1000000000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨35, false, (768021/1000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (59382257821/250000000000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 22, 24, 25, 26, 28, 29, 30, 34, 35, 37, 40, 41, 42, 43, 45, 50, 52, 54, 55, 56, 58, 60, 63, 67, 69, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [58, 78, 86, 17, 24, 32, 68], ⟨569, true, (13647/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 6, 85, 28, 83, 29, 65], ⟨179, true, (473/4000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [58, 72, 16, 29, 36, 9, 70], ⟨457, true, (32889/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [59, 73, 17, 30, 15, 75, 2], ⟨567, true, (132479/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [59, 1, 88, 89, 62, 57], ⟨247, false, (257813/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [58, 7, 20, 83, 85, 79, 36], ⟨368, true, (125407/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [58, 7, 14, 84, 32, 81], ⟨346, true, (102839/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 25, 27, 16, 87, 81, 36], ⟨378, true, (203201/1000000)⟩⟩]
def state18 : List Endpoint := [⟨378, true, (203201/1000000)⟩, ⟨346, true, (102839/1000000)⟩, ⟨368, true, (125407/1000000)⟩, ⟨247, false, (257813/500000)⟩, ⟨567, true, (132479/1000000)⟩, ⟨457, true, (32889/200000)⟩, ⟨179, true, (473/4000)⟩, ⟨569, true, (13647/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 26, 28, 17, 40, 76, 72], ⟨579, true, (68653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [4, 76, 25, 87, 41, 77, 0], ⟨569, true, (8867/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [61, 49, 86, 19, 36, 21], ⟨237, true, (71743/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [61, 32, 31, 88, 47, 83, 41], ⟨367, true, (5013/40000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [53, 74, 28, 32, 22, 81, 14], ⟨457, true, (172559/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [54, 75, 29, 33, 48, 35, 13], ⟨479, true, (268597/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [55, 76, 30, 34, 46, 78, 4], ⟨579, true, (35237/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [18, 53, 91, 31, 104, 48, 97], ⟨17, true, (127943/1000000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (127943/1000000)⟩, ⟨579, true, (35237/250000)⟩, ⟨479, true, (268597/1000000)⟩, ⟨457, true, (172559/1000000)⟩, ⟨367, true, (5013/40000)⟩, ⟨237, true, (71743/500000)⟩, ⟨569, true, (8867/62500)⟩, ⟨579, true, (68653/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [64, 18, 88, 9, 5, 25, 93], ⟨267, true, (19953/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [65, 19, 89, 10, 87, 3, 2], ⟨679, true, (28529/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [55, 85, 6, 11, 91, 87, 39], ⟨156, true, (235737/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [59, 78, 82, 15, 44, 8, 99], ⟨236, true, (5901/50000)⟩⟩, ⟨.polynomial 55, [87, 2], ⟨249, true, (148499/200000)⟩⟩, ⟨.polynomial 1, [108, 107, 14], ⟨34, true, (54171/125000)⟩⟩, ⟨.polynomial 2, [107, 106, 9], ⟨45, true, (358559/1000000)⟩⟩, ⟨.polynomial 56, [108, 7, 41], ⟨14, true, (385373/1000000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (385373/1000000)⟩, ⟨45, true, (358559/1000000)⟩, ⟨34, true, (54171/125000)⟩, ⟨249, true, (148499/200000)⟩, ⟨236, true, (5901/50000)⟩, ⟨156, true, (235737/1000000)⟩, ⟨679, true, (28529/200000)⟩, ⟨267, true, (19953/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨14, true, (385373/1000000)⟩, ⟨45, true, (358559/1000000)⟩, ⟨34, true, (54171/125000)⟩, ⟨249, true, (148499/200000)⟩, ⟨236, true, (5901/50000)⟩, ⟨156, true, (235737/1000000)⟩, ⟨679, true, (28529/200000)⟩, ⟨267, true, (19953/125000)⟩, ⟨17, true, (127943/1000000)⟩, ⟨579, true, (35237/250000)⟩, ⟨479, true, (268597/1000000)⟩, ⟨367, true, (5013/40000)⟩, ⟨237, true, (71743/500000)⟩, ⟨569, true, (8867/62500)⟩, ⟨378, true, (203201/1000000)⟩, ⟨346, true, (102839/1000000)⟩, ⟨368, true, (125407/1000000)⟩, ⟨567, true, (132479/1000000)⟩, ⟨179, true, (473/4000)⟩, ⟨456, true, (1353/12500)⟩, ⟨269, false, (574751/1000000)⟩, ⟨135, false, (10933/15625)⟩, ⟨357, true, (184791/1000000)⟩, ⟨123, true, (165013/1000000)⟩, ⟨24, true, (222083/500000)⟩, ⟨256, true, (156911/1000000)⟩, ⟨147, true, (16443/100000)⟩, ⟨129, true, (60021/500000)⟩, ⟨359, true, (131617/500000)⟩, ⟨234, true, (33069/250000)⟩, ⟨347, false, (67459/125000)⟩, ⟨578, false, (1139/2000)⟩, ⟨126, false, (56679/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨358, false, (428261/1000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨245, false, (614542115431/1000000000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨35, false, (768021/1000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (59382257821/250000000000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 20, 22, 26, 27, 28, 29, 30, 37, 39, 42, 43, 47, 50, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 80, [75, 72, 17], ⟨56, true, (318479/1000000)⟩⟩, ⟨.polynomial 57, [9, 73, 54], ⟨16, true, (313943/1000000)⟩⟩, ⟨.polynomial 58, [14, 69, 63], ⟨239, true, (164743/500000)⟩⟩, ⟨.polynomial 59, [72, 28, 22], ⟨245, true, (358151/1000000)⟩⟩, ⟨.polynomial 60, [73, 11, 62], ⟨247, true, (43203/125000)⟩⟩, ⟨.polynomial 61, [47, 72, 15], ⟨247, false, (100327/200000)⟩⟩, ⟨.polynomial 61, [48, 1, 73], ⟨479, false, (13269/31250)⟩⟩, ⟨.polynomial 62, [75, 74, 16], ⟨259, true, (81737/250000)⟩⟩]
def state21 : List Endpoint := [⟨259, true, (81737/250000)⟩, ⟨479, false, (13269/31250)⟩, ⟨247, false, (100327/200000)⟩, ⟨247, true, (43203/125000)⟩, ⟨245, true, (358151/1000000)⟩, ⟨239, true, (164743/500000)⟩, ⟨16, true, (313943/1000000)⟩, ⟨56, true, (318479/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [23, 71, 27], ⟨345, true, (304079/1000000)⟩⟩, ⟨.polynomial 64, [72, 25, 63], ⟨358, true, (311407/1000000)⟩⟩, ⟨.polynomial 65, [72, 21, 63], ⟨136, true, (12453/40000)⟩⟩, ⟨.polynomial 66, [73, 25, 62], ⟨138, true, (389201/1000000)⟩⟩, ⟨.polynomial 67, [74, 73, 30], ⟨139, true, (1217/4000)⟩⟩, ⟨.polynomial 3, [18, 67, 65], ⟨158, true, (421737/1000000)⟩⟩, ⟨.polynomial 4, [16, 89, 93, 90, 60], ⟨37, true, (78011/500000)⟩⟩, ⟨.polynomial 7, [39, 42, 95, 18, 58], ⟨29, true, (145473/1000000)⟩⟩]
def state22 : List Endpoint := [⟨29, true, (145473/1000000)⟩, ⟨37, true, (78011/500000)⟩, ⟨158, true, (421737/1000000)⟩, ⟨139, true, (1217/4000)⟩, ⟨138, true, (389201/1000000)⟩, ⟨136, true, (12453/40000)⟩, ⟨358, true, (311407/1000000)⟩, ⟨345, true, (304079/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 81, [45, 83, 13, 11, 58], ⟨237, true, (146171/1000000)⟩⟩, ⟨.polynomial 10, [40, 82, 88, 83, 52], ⟨234, true, (66799/500000)⟩⟩, ⟨.polynomial 69, [89, 46, 15, 8, 52], ⟨235, true, (209939/1000000)⟩⟩, ⟨.polynomial 12, [20, 88, 96, 15, 68], ⟨456, true, (110773/1000000)⟩⟩, ⟨.polynomial 13, [20, 89, 97, 90, 69], ⟨146, true, (83413/500000)⟩⟩, ⟨.polynomial 14, [3, 0, 90, 87, 64], ⟨346, true, (51611/500000)⟩⟩, ⟨.polynomial 71, [13, 77, 86, 81, 55], ⟨359, true, (266179/1000000)⟩⟩, ⟨.polynomial 15, [89, 78, 10, 83, 44], ⟨149, true, (88663/500000)⟩⟩]
def state23 : List Endpoint := [⟨149, true, (88663/500000)⟩, ⟨359, true, (266179/1000000)⟩, ⟨346, true, (51611/500000)⟩, ⟨146, true, (83413/500000)⟩, ⟨456, true, (110773/1000000)⟩, ⟨235, true, (209939/1000000)⟩, ⟨234, true, (66799/500000)⟩, ⟨237, true, (146171/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 17, [88, 75, 86, 10, 59], ⟨157, true, (154511/1000000)⟩⟩, ⟨.polynomial 72, [20, 43, 92, 51, 18], ⟨127, true, (132267/1000000)⟩⟩, ⟨.polynomial 73, [10, 2, 99, 29, 71], ⟨129, true, (61379/500000)⟩⟩, ⟨.polynomial 74, [6, 94, 80, 30, 85, 0, 47], ⟨147, true, (166999/1000000)⟩⟩, ⟨.polynomial 22, [52, 91, 97, 107, 105, 9, 67], ⟨26, true, (1331/5000)⟩⟩, ⟨.polynomial 24, [98, 51, 87, 10, 24, 92, 68], ⟨267, true, (160773/1000000)⟩⟩, ⟨.polynomial 75, [12, 43, 33, 93, 27, 10, 67], ⟨256, true, (4083/25000)⟩⟩, ⟨.polynomial 76, [55, 49, 31, 98, 111, 41, 74], ⟨79, true, (134739/1000000)⟩⟩]
def state24 : List Endpoint := [⟨79, true, (134739/1000000)⟩, ⟨256, true, (4083/25000)⟩, ⟨267, true, (160773/1000000)⟩, ⟨26, true, (1331/5000)⟩, ⟨147, true, (166999/1000000)⟩, ⟨129, true, (61379/500000)⟩, ⟨127, true, (132267/1000000)⟩, ⟨157, true, (154511/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 34, [3, 109, 101], ⟨24, true, (2261/5000)⟩⟩, ⟨.polynomial 36, [109, 41, 5], ⟨14, true, (193971/500000)⟩⟩, ⟨.polynomial 38, [110, 2, 44], ⟨49, true, (31021/62500)⟩⟩, ⟨.polynomial 40, [18, 102, 96], ⟨239, true, (332171/1000000)⟩⟩, ⟨.polynomial 41, [105, 5, 16], ⟨245, true, (367093/1000000)⟩⟩, ⟨.polynomial 42, [106, 7, 95], ⟨247, true, (346773/1000000)⟩⟩, ⟨.polynomial 77, [12, 8, 91], ⟨126, true, (9651/25000)⟩⟩, ⟨.polynomial 44, [17, 102, 19], ⟨345, true, (61399/200000)⟩⟩]
def state25 : List Endpoint := [⟨345, true, (61399/200000)⟩, ⟨126, true, (9651/25000)⟩, ⟨247, true, (346773/1000000)⟩, ⟨245, true, (367093/1000000)⟩, ⟨239, true, (332171/1000000)⟩, ⟨49, true, (31021/62500)⟩, ⟨14, true, (193971/500000)⟩, ⟨24, true, (2261/5000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 78, [18, 51, 98], ⟨347, true, (321547/1000000)⟩⟩, ⟨.polynomial 82, [97, 35], ⟨248, true, (14219/100000)⟩⟩, ⟨.polynomial 79, [1, 81], ⟨357, true, (23367/125000)⟩⟩, ⟨.polynomial 54, [3], ⟨135, false, (138601/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [93, 113, 121, 15, 28, 86], ⟨269, false, (573909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [94, 114, 122, 16, 46, 8], ⟨456, true, (22431/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [95, 115, 123, 17, 12, 116], ⟨146, true, (167223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [96, 116, 124, 18, 12, 50], ⟨469, true, (191471/1000000)⟩⟩]
def state26 : List Endpoint := [⟨469, true, (191471/1000000)⟩, ⟨146, true, (167223/1000000)⟩, ⟨456, true, (22431/200000)⟩, ⟨269, false, (573909/1000000)⟩, ⟨135, false, (138601/200000)⟩, ⟨357, true, (23367/125000)⟩, ⟨248, true, (14219/100000)⟩, ⟨347, true, (321547/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨469, true, (191471/1000000)⟩, ⟨146, true, (167223/1000000)⟩, ⟨456, true, (22431/200000)⟩, ⟨269, false, (573909/1000000)⟩, ⟨135, false, (138601/200000)⟩, ⟨357, true, (23367/125000)⟩, ⟨248, true, (14219/100000)⟩, ⟨126, true, (9651/25000)⟩, ⟨247, true, (346773/1000000)⟩, ⟨245, true, (367093/1000000)⟩, ⟨239, true, (332171/1000000)⟩, ⟨24, true, (2261/5000)⟩, ⟨79, true, (134739/1000000)⟩, ⟨256, true, (4083/25000)⟩, ⟨267, true, (160773/1000000)⟩, ⟨147, true, (166999/1000000)⟩, ⟨129, true, (61379/500000)⟩, ⟨127, true, (132267/1000000)⟩, ⟨157, true, (154511/1000000)⟩, ⟨149, true, (88663/500000)⟩, ⟨359, true, (266179/1000000)⟩, ⟨235, true, (209939/1000000)⟩, ⟨234, true, (66799/500000)⟩, ⟨37, true, (78011/500000)⟩, ⟨139, true, (1217/4000)⟩, ⟨138, true, (389201/1000000)⟩, ⟨136, true, (12453/40000)⟩, ⟨358, true, (311407/1000000)⟩, ⟨259, true, (81737/250000)⟩, ⟨247, false, (100327/200000)⟩, ⟨16, true, (313943/1000000)⟩, ⟨56, true, (318479/1000000)⟩, ⟨249, true, (148499/200000)⟩, ⟨236, true, (5901/50000)⟩, ⟨679, true, (28529/200000)⟩, ⟨579, true, (35237/250000)⟩, ⟨479, true, (268597/1000000)⟩, ⟨569, true, (8867/62500)⟩, ⟨347, false, (67459/125000)⟩, ⟨578, false, (1139/2000)⟩, ⟨126, false, (56679/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨358, false, (428261/1000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨245, false, (614542115431/1000000000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨35, false, (768021/1000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (59382257821/250000000000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 29, 30, 33, 35, 36, 37, 38, 40, 42, 46, 47, 51, 52, 54, 57, 58, 61, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 5, 83, 23, 81, 24, 63], ⟨179, true, (5929/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [56, 70, 13, 24, 32, 72, 38], ⟨567, true, (6703/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [54, 4, 15, 79, 81, 75, 29], ⟨368, true, (31513/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [54, 4, 10, 80, 25, 77], ⟨346, true, (20657/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [55, 19, 21, 12, 83, 77, 29], ⟨378, true, (107553/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [34, 71, 19, 82, 33, 72, 40], ⟨569, true, (145261/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [56, 42, 81, 14, 28, 16], ⟨237, true, (147831/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [56, 25, 24, 83, 40, 78, 33], ⟨367, true, (126561/1000000)⟩⟩]
def state27 : List Endpoint := [⟨367, true, (126561/1000000)⟩, ⟨237, true, (147831/1000000)⟩, ⟨569, true, (145261/1000000)⟩, ⟨378, true, (107553/500000)⟩, ⟨346, true, (20657/200000)⟩, ⟨368, true, (31513/250000)⟩, ⟨567, true, (6703/50000)⟩, ⟨179, true, (5929/50000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [48, 69, 22, 25, 17, 76, 10], ⟨457, true, (177677/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [49, 70, 23, 26, 41, 28, 9], ⟨479, true, (3417/12500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [50, 71, 24, 27, 38, 73, 4], ⟨579, true, (71791/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [14, 45, 86, 25, 99, 41, 92], ⟨17, true, (128803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [59, 14, 83, 8, 5, 20, 88], ⟨267, true, (40617/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [60, 15, 84, 9, 82, 3, 2], ⟨679, true, (28873/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [52, 80, 6, 10, 86, 82, 32], ⟨156, true, (47213/200000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [54, 73, 77, 13, 36, 8, 94], ⟨236, true, (2421/20000)⟩⟩]
def state28 : List Endpoint := [⟨236, true, (2421/20000)⟩, ⟨156, true, (47213/200000)⟩, ⟨679, true, (28873/200000)⟩, ⟨267, true, (40617/250000)⟩, ⟨17, true, (128803/1000000)⟩, ⟨579, true, (71791/500000)⟩, ⟨479, true, (3417/12500)⟩, ⟨457, true, (177677/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 55, [82, 2], ⟨249, true, (148843/200000)⟩⟩, ⟨.polynomial 1, [103, 102, 13], ⟨34, true, (216907/500000)⟩⟩, ⟨.polynomial 2, [102, 101, 9], ⟨45, true, (363677/1000000)⟩⟩, ⟨.polynomial 56, [103, 7, 34], ⟨14, true, (194401/500000)⟩⟩, ⟨.polynomial 80, [103, 100, 18], ⟨56, true, (16003/50000)⟩⟩, ⟨.polynomial 57, [9, 101, 82], ⟨16, true, (314803/1000000)⟩⟩, ⟨.polynomial 58, [15, 97, 91], ⟨239, true, (333831/1000000)⟩⟩, ⟨.polynomial 59, [100, 36, 25], ⟨245, true, (14739/40000)⟩⟩]
def state29 : List Endpoint := [⟨245, true, (14739/40000)⟩, ⟨239, true, (333831/1000000)⟩, ⟨16, true, (314803/1000000)⟩, ⟨56, true, (16003/50000)⟩, ⟨14, true, (194401/500000)⟩, ⟨45, true, (363677/1000000)⟩, ⟨34, true, (216907/500000)⟩, ⟨249, true, (148843/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨245, true, (14739/40000)⟩, ⟨239, true, (333831/1000000)⟩, ⟨16, true, (314803/1000000)⟩, ⟨56, true, (16003/50000)⟩, ⟨14, true, (194401/500000)⟩, ⟨45, true, (363677/1000000)⟩, ⟨34, true, (216907/500000)⟩, ⟨249, true, (148843/200000)⟩, ⟨236, true, (2421/20000)⟩, ⟨156, true, (47213/200000)⟩, ⟨679, true, (28873/200000)⟩, ⟨267, true, (40617/250000)⟩, ⟨17, true, (128803/1000000)⟩, ⟨579, true, (71791/500000)⟩, ⟨479, true, (3417/12500)⟩, ⟨457, true, (177677/1000000)⟩, ⟨367, true, (126561/1000000)⟩, ⟨569, true, (145261/1000000)⟩, ⟨378, true, (107553/500000)⟩, ⟨346, true, (20657/200000)⟩, ⟨368, true, (31513/250000)⟩, ⟨179, true, (5929/50000)⟩, ⟨456, true, (22431/200000)⟩, ⟨269, false, (573909/1000000)⟩, ⟨135, false, (138601/200000)⟩, ⟨357, true, (23367/125000)⟩, ⟨248, true, (14219/100000)⟩, ⟨24, true, (2261/5000)⟩, ⟨147, true, (166999/1000000)⟩, ⟨129, true, (61379/500000)⟩, ⟨359, true, (266179/1000000)⟩, ⟨234, true, (66799/500000)⟩, ⟨347, false, (67459/125000)⟩, ⟨126, false, (56679/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨358, false, (428261/1000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨35, false, (768021/1000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 26, 27, 28, 29, 30, 35, 39, 40, 44, 46, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 60, [69, 11, 58], ⟨247, true, (87117/250000)⟩⟩, ⟨.polynomial 61, [44, 68, 15], ⟨247, false, (62109/125000)⟩⟩, ⟨.polynomial 61, [45, 1, 69], ⟨479, false, (105441/250000)⟩⟩, ⟨.polynomial 62, [71, 70, 16], ⟨259, true, (164791/500000)⟩⟩, ⟨.polynomial 63, [23, 67, 26], ⟨345, true, (7711/25000)⟩⟩, ⟨.polynomial 64, [68, 25, 59], ⟨358, true, (78013/250000)⟩⟩, ⟨.polynomial 65, [68, 22, 59], ⟨136, true, (312561/1000000)⟩⟩, ⟨.polynomial 66, [69, 25, 58], ⟨138, true, (200553/500000)⟩⟩]
def state30 : List Endpoint := [⟨138, true, (200553/500000)⟩, ⟨136, true, (312561/1000000)⟩, ⟨358, true, (78013/250000)⟩, ⟨345, true, (7711/25000)⟩, ⟨259, true, (164791/500000)⟩, ⟨479, false, (105441/250000)⟩, ⟨247, false, (62109/125000)⟩, ⟨247, true, (87117/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 67, [70, 69, 29], ⟨139, true, (15229/50000)⟩⟩, ⟨.polynomial 3, [18, 63, 61], ⟨158, true, (84413/200000)⟩⟩, ⟨.polynomial 4, [16, 85, 88, 86, 56], ⟨37, true, (156091/1000000)⟩⟩, ⟨.polynomial 7, [38, 40, 90, 18, 55], ⟨29, true, (14827/100000)⟩⟩, ⟨.polynomial 81, [43, 79, 13, 11, 55], ⟨237, true, (149153/1000000)⟩⟩, ⟨.polynomial 83, [84, 20, 14, 39, 54], ⟨234, true, (27033/200000)⟩⟩, ⟨.polynomial 69, [85, 44, 15, 8, 49], ⟨235, true, (212983/1000000)⟩⟩, ⟨.polynomial 84, [42, 81, 19, 1, 59], ⟨34, true, (435549/1000000)⟩⟩]
def state31 : List Endpoint := [⟨34, true, (435549/1000000)⟩, ⟨235, true, (212983/1000000)⟩, ⟨234, true, (27033/200000)⟩, ⟨237, true, (149153/1000000)⟩, ⟨29, true, (14827/100000)⟩, ⟨37, true, (156091/1000000)⟩, ⟨158, true, (84413/200000)⟩, ⟨139, true, (15229/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 12, [21, 85, 93, 16, 65], ⟨456, true, (2829/25000)⟩⟩, ⟨.polynomial 13, [21, 86, 94, 87, 66], ⟨146, true, (33471/200000)⟩⟩, ⟨.polynomial 14, [4, 0, 87, 84, 62], ⟨346, true, (51809/500000)⟩⟩, ⟨.polynomial 71, [14, 74, 83, 78, 53], ⟨359, true, (53501/200000)⟩⟩, ⟨.polynomial 15, [86, 75, 11, 80, 44], ⟨149, true, (35827/200000)⟩⟩, ⟨.polynomial 17, [85, 72, 83, 11, 57], ⟨157, true, (77281/500000)⟩⟩, ⟨.polynomial 72, [21, 43, 89, 50, 19], ⟨127, true, (33699/250000)⟩⟩, ⟨.polynomial 73, [11, 2, 96, 30, 68], ⟨129, true, (61977/500000)⟩⟩]
def state32 : List Endpoint := [⟨129, true, (61977/500000)⟩, ⟨127, true, (33699/250000)⟩, ⟨157, true, (77281/500000)⟩, ⟨149, true, (35827/200000)⟩, ⟨359, true, (53501/200000)⟩, ⟨346, true, (51809/500000)⟩, ⟨146, true, (33471/200000)⟩, ⟨456, true, (2829/25000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 74, [6, 91, 77, 31, 82, 0, 47], ⟨147, true, (167803/1000000)⟩⟩, ⟨.polynomial 22, [52, 88, 94, 103, 102, 10, 65], ⟨26, true, (134303/500000)⟩⟩, ⟨.polynomial 24, [95, 51, 84, 11, 25, 89, 66], ⟨267, true, (162517/1000000)⟩⟩, ⟨.polynomial 75, [13, 44, 34, 90, 28, 10, 65], ⟨256, true, (166099/1000000)⟩⟩, ⟨.polynomial 76, [55, 49, 32, 95, 107, 42, 72], ⟨79, true, (17119/125000)⟩⟩, ⟨.polynomial 34, [3, 106, 98], ⟨24, true, (227303/500000)⟩⟩, ⟨.polynomial 36, [106, 42, 5], ⟨14, true, (194803/500000)⟩⟩, ⟨.polynomial 38, [107, 2, 45], ⟨49, true, (31457/62500)⟩⟩]
def state33 : List Endpoint := [⟨49, true, (31457/62500)⟩, ⟨14, true, (194803/500000)⟩, ⟨24, true, (227303/500000)⟩, ⟨79, true, (17119/125000)⟩, ⟨256, true, (166099/1000000)⟩, ⟨267, true, (162517/1000000)⟩, ⟨26, true, (134303/500000)⟩, ⟨147, true, (167803/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 40, [19, 99, 93], ⟨239, true, (335153/1000000)⟩⟩, ⟨.polynomial 41, [102, 5, 16], ⟨245, true, (372259/1000000)⟩⟩, ⟨.polynomial 42, [103, 7, 92], ⟨247, true, (348517/1000000)⟩⟩, ⟨.polynomial 77, [12, 8, 88], ⟨126, true, (390313/1000000)⟩⟩, ⟨.polynomial 44, [17, 99, 19], ⟨345, true, (154889/500000)⟩⟩, ⟨.polynomial 78, [18, 53, 95], ⟨347, true, (323179/1000000)⟩⟩, ⟨.polynomial 85, [62, 75, 30], ⟨158, false, (4501/6250)⟩⟩, ⟨.polynomial 82, [95, 37], ⟨248, true, (143489/1000000)⟩⟩]
def state34 : List Endpoint := [⟨248, true, (143489/1000000)⟩, ⟨158, false, (4501/6250)⟩, ⟨347, true, (323179/1000000)⟩, ⟨345, true, (154889/500000)⟩, ⟨126, true, (390313/1000000)⟩, ⟨247, true, (348517/1000000)⟩, ⟨245, true, (372259/1000000)⟩, ⟨239, true, (335153/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 79, [2, 80], ⟨357, true, (37577/200000)⟩⟩, ⟨.polynomial 54, [4], ⟨135, false, (345111/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [91, 111, 119, 16, 30, 85], ⟨269, false, (573477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [92, 112, 120, 17, 48, 9], ⟨456, true, (7109/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [93, 113, 121, 18, 13, 114], ⟨146, true, (4187/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [94, 114, 122, 19, 13, 52], ⟨469, true, (38563/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [94, 5, 121, 35, 119, 37, 101], ⟨179, true, (5931/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [94, 108, 18, 36, 50, 110, 64], ⟨567, true, (33759/250000)⟩⟩]
def state35 : List Endpoint := [⟨567, true, (33759/250000)⟩, ⟨179, true, (5931/50000)⟩, ⟨469, true, (38563/200000)⟩, ⟨146, true, (4187/25000)⟩, ⟨456, true, (7109/62500)⟩, ⟨269, false, (573477/1000000)⟩, ⟨135, false, (345111/500000)⟩, ⟨357, true, (37577/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨567, true, (33759/250000)⟩, ⟨179, true, (5931/50000)⟩, ⟨469, true, (38563/200000)⟩, ⟨146, true, (4187/25000)⟩, ⟨456, true, (7109/62500)⟩, ⟨269, false, (573477/1000000)⟩, ⟨135, false, (345111/500000)⟩, ⟨357, true, (37577/200000)⟩, ⟨248, true, (143489/1000000)⟩, ⟨158, false, (4501/6250)⟩, ⟨126, true, (390313/1000000)⟩, ⟨247, true, (348517/1000000)⟩, ⟨245, true, (372259/1000000)⟩, ⟨239, true, (335153/1000000)⟩, ⟨24, true, (227303/500000)⟩, ⟨256, true, (166099/1000000)⟩, ⟨267, true, (162517/1000000)⟩, ⟨147, true, (167803/1000000)⟩, ⟨129, true, (61977/500000)⟩, ⟨127, true, (33699/250000)⟩, ⟨157, true, (77281/500000)⟩, ⟨149, true, (35827/200000)⟩, ⟨359, true, (53501/200000)⟩, ⟨34, true, (435549/1000000)⟩, ⟨235, true, (212983/1000000)⟩, ⟨234, true, (27033/200000)⟩, ⟨138, true, (200553/500000)⟩, ⟨136, true, (312561/1000000)⟩, ⟨259, true, (164791/500000)⟩, ⟨247, false, (62109/125000)⟩, ⟨16, true, (314803/1000000)⟩, ⟨249, true, (148843/200000)⟩, ⟨236, true, (2421/20000)⟩, ⟨679, true, (28873/200000)⟩, ⟨579, true, (71791/500000)⟩, ⟨479, true, (3417/12500)⟩, ⟨457, true, (177677/1000000)⟩, ⟨347, false, (67459/125000)⟩, ⟨126, false, (56679/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨358, false, (428261/1000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨35, false, (768021/1000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 32, 33, 34, 40, 41, 44, 46, 50, 55, 56, 58, 61, 62, 63, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,3, false⟩, [51, 36, 80, 81, 23, 83], ⟨37, true, (156361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [50, 4, 11, 75, 26, 72], ⟨346, true, (51819/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 5, 12, 76, 78, 72, 28], ⟨368, true, (127063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [52, 20, 22, 14, 79, 73, 29], ⟨378, true, (55163/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [33, 67, 20, 78, 32, 68, 38], ⟨569, true, (36687/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [53, 40, 77, 16, 30, 18], ⟨237, true, (74937/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [53, 26, 25, 79, 38, 74, 33], ⟨367, true, (127373/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [45, 65, 23, 26, 19, 72, 11], ⟨457, true, (35931/200000)⟩⟩]
def state36 : List Endpoint := [⟨457, true, (35931/200000)⟩, ⟨367, true, (127373/1000000)⟩, ⟨237, true, (74937/500000)⟩, ⟨569, true, (36687/250000)⟩, ⟨378, true, (55163/250000)⟩, ⟨368, true, (127063/1000000)⟩, ⟨346, true, (51819/500000)⟩, ⟨37, true, (156361/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [46, 66, 24, 27, 39, 29, 10], ⟨479, true, (275107/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [47, 67, 25, 28, 37, 69, 4], ⟨579, true, (144601/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [15, 43, 82, 26, 94, 40, 88], ⟨17, true, (128969/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [56, 15, 79, 9, 5, 22, 84], ⟨267, true, (20449/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [57, 16, 80, 10, 78, 3, 2], ⟨679, true, (145033/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [50, 76, 6, 11, 82, 78, 33], ⟨156, true, (236157/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [20, 34, 81, 21, 56, 23], ⟨578, false, (557761/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [0, 70, 74, 15, 39, 9, 91], ⟨236, true, (15311/125000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (15311/125000)⟩, ⟨578, false, (557761/1000000)⟩, ⟨156, true, (236157/1000000)⟩, ⟨679, true, (145033/1000000)⟩, ⟨267, true, (20449/125000)⟩, ⟨17, true, (128969/1000000)⟩, ⟨579, true, (144601/1000000)⟩, ⟨479, true, (275107/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 55, [79, 3], ⟨249, true, (744883/1000000)⟩⟩, ⟨.polynomial 2, [98, 97, 9], ⟨45, true, (73131/200000)⟩⟩, ⟨.polynomial 56, [99, 7, 35], ⟨14, true, (97443/250000)⟩⟩, ⟨.polynomial 80, [99, 96, 19], ⟨56, true, (80259/250000)⟩⟩, ⟨.polynomial 57, [9, 97, 78], ⟨16, true, (314969/1000000)⟩⟩, ⟨.polynomial 58, [15, 93, 87], ⟨239, true, (167937/500000)⟩⟩, ⟨.polynomial 59, [96, 37, 26], ⟨245, true, (372843/1000000)⟩⟩, ⟨.polynomial 60, [97, 11, 86], ⟨247, true, (43699/125000)⟩⟩]
def state38 : List Endpoint := [⟨247, true, (43699/125000)⟩, ⟨245, true, (372843/1000000)⟩, ⟨239, true, (167937/500000)⟩, ⟨16, true, (314969/1000000)⟩, ⟨56, true, (80259/250000)⟩, ⟨14, true, (97443/250000)⟩, ⟨45, true, (73131/200000)⟩, ⟨249, true, (744883/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 61, [72, 96, 15], ⟨247, false, (3961/8000)⟩⟩, ⟨.polynomial 61, [73, 1, 97], ⟨479, false, (2629/6250)⟩⟩, ⟨.polynomial 62, [99, 98, 16], ⟨259, true, (330601/1000000)⟩⟩, ⟨.polynomial 63, [25, 95, 31], ⟨345, true, (155191/500000)⟩⟩, ⟨.polynomial 64, [96, 25, 87], ⟨358, true, (313063/1000000)⟩⟩, ⟨.polynomial 65, [96, 22, 87], ⟨136, true, (313373/1000000)⟩⟩, ⟨.polynomial 66, [97, 26, 86], ⟨138, true, (101663/250000)⟩⟩, ⟨.polynomial 67, [98, 97, 32], ⟨139, true, (15231/50000)⟩⟩]
def state39 : List Endpoint := [⟨139, true, (15231/50000)⟩, ⟨138, true, (101663/250000)⟩, ⟨136, true, (313373/1000000)⟩, ⟨358, true, (313063/1000000)⟩, ⟨345, true, (155191/500000)⟩, ⟨259, true, (330601/1000000)⟩, ⟨479, false, (2629/6250)⟩, ⟨247, false, (3961/8000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨139, true, (15231/50000)⟩, ⟨138, true, (101663/250000)⟩, ⟨136, true, (313373/1000000)⟩, ⟨358, true, (313063/1000000)⟩, ⟨345, true, (155191/500000)⟩, ⟨259, true, (330601/1000000)⟩, ⟨479, false, (2629/6250)⟩, ⟨247, false, (3961/8000)⟩, ⟨247, true, (43699/125000)⟩, ⟨245, true, (372843/1000000)⟩, ⟨239, true, (167937/500000)⟩, ⟨16, true, (314969/1000000)⟩, ⟨56, true, (80259/250000)⟩, ⟨14, true, (97443/250000)⟩, ⟨45, true, (73131/200000)⟩, ⟨249, true, (744883/1000000)⟩, ⟨236, true, (15311/125000)⟩, ⟨156, true, (236157/1000000)⟩, ⟨679, true, (145033/1000000)⟩, ⟨267, true, (20449/125000)⟩, ⟨17, true, (128969/1000000)⟩, ⟨579, true, (144601/1000000)⟩, ⟨479, true, (275107/1000000)⟩, ⟨457, true, (35931/200000)⟩, ⟨367, true, (127373/1000000)⟩, ⟨569, true, (36687/250000)⟩, ⟨37, true, (156361/1000000)⟩, ⟨179, true, (5931/50000)⟩, ⟨269, false, (573477/1000000)⟩, ⟨135, false, (345111/500000)⟩, ⟨248, true, (143489/1000000)⟩, ⟨24, true, (227303/500000)⟩, ⟨147, true, (167803/1000000)⟩, ⟨129, true, (61977/500000)⟩, ⟨359, true, (53501/200000)⟩, ⟨234, true, (27033/200000)⟩, ⟨347, false, (67459/125000)⟩, ⟨126, false, (56679/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨358, false, (428261/1000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨35, false, (768021/1000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 31, 33, 37, 38, 40, 46, 49, 50, 54, 57, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 3, [17, 58, 56], ⟨158, true, (422157/1000000)⟩⟩, ⟨.polynomial 7, [32, 34, 84, 16, 49], ⟨29, true, (149341/1000000)⟩⟩, ⟨.polynomial 81, [37, 73, 12, 10, 49], ⟨237, true, (18823/125000)⟩⟩, ⟨.polynomial 83, [78, 18, 13, 33, 48], ⟨234, true, (136079/1000000)⟩⟩, ⟨.polynomial 69, [79, 38, 14, 7, 43], ⟨235, true, (537/2500)⟩⟩, ⟨.polynomial 84, [36, 75, 18, 1, 53], ⟨34, true, (438113/1000000)⟩⟩, ⟨.polynomial 12, [20, 79, 87, 15, 59], ⟨456, true, (5707/50000)⟩⟩, ⟨.polynomial 13, [20, 80, 88, 81, 60], ⟨146, true, (33501/200000)⟩⟩]
def state40 : List Endpoint := [⟨146, true, (33501/200000)⟩, ⟨456, true, (5707/50000)⟩, ⟨34, true, (438113/1000000)⟩, ⟨235, true, (537/2500)⟩, ⟨234, true, (136079/1000000)⟩, ⟨237, true, (18823/125000)⟩, ⟨29, true, (149341/1000000)⟩, ⟨158, true, (422157/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 14, [4, 0, 81, 78, 56], ⟨346, true, (6489/62500)⟩⟩, ⟨.polynomial 71, [13, 68, 77, 72, 47], ⟨359, true, (53619/200000)⟩⟩, ⟨.polynomial 15, [80, 69, 10, 74, 39], ⟨149, true, (179869/1000000)⟩⟩, ⟨.polynomial 17, [79, 66, 77, 10, 51], ⟨157, true, (9661/62500)⟩⟩, ⟨.polynomial 72, [20, 39, 83, 44, 18], ⟨127, true, (33921/250000)⟩⟩, ⟨.polynomial 73, [11, 2, 90, 28, 62], ⟨129, true, (4977/40000)⟩⟩, ⟨.polynomial 74, [6, 85, 71, 29, 76, 0, 42], ⟨147, true, (84069/500000)⟩⟩, ⟨.polynomial 22, [46, 82, 88, 97, 96, 10, 59], ⟨26, true, (269523/1000000)⟩⟩]
def state41 : List Endpoint := [⟨26, true, (269523/1000000)⟩, ⟨147, true, (84069/500000)⟩, ⟨129, true, (4977/40000)⟩, ⟨127, true, (33921/250000)⟩, ⟨157, true, (9661/62500)⟩, ⟨149, true, (179869/1000000)⟩, ⟨359, true, (53619/200000)⟩, ⟨346, true, (6489/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 75, [12, 41, 31, 83, 26, 9, 58], ⟨256, true, (33471/200000)⟩⟩, ⟨.polynomial 76, [48, 44, 30, 88, 100, 39, 65], ⟨79, true, (137613/1000000)⟩⟩, ⟨.polynomial 34, [2, 99, 91], ⟨24, true, (455523/1000000)⟩⟩, ⟨.polynomial 36, [99, 39, 4], ⟨14, true, (390107/1000000)⟩⟩, ⟨.polynomial 38, [100, 2, 42], ⟨49, true, (12643/25000)⟩⟩, ⟨.polynomial 40, [18, 92, 86], ⟨239, true, (42073/125000)⟩⟩, ⟨.polynomial 41, [95, 5, 15], ⟨245, true, (74899/200000)⟩⟩, ⟨.polynomial 77, [10, 42, 80], ⟨126, true, (98069/250000)⟩⟩]
def state42 : List Endpoint := [⟨126, true, (98069/250000)⟩, ⟨245, true, (74899/200000)⟩, ⟨239, true, (42073/125000)⟩, ⟨49, true, (12643/25000)⟩, ⟨14, true, (390107/1000000)⟩, ⟨24, true, (455523/1000000)⟩, ⟨79, true, (137613/1000000)⟩, ⟨256, true, (33471/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 44, [15, 91, 17], ⟨345, true, (77741/250000)⟩⟩, ⟨.polynomial 78, [16, 49, 87], ⟨347, true, (324197/1000000)⟩⟩, ⟨.polynomial 85, [55, 67, 27], ⟨158, false, (711831/1000000)⟩⟩, ⟨.polynomial 82, [87, 34], ⟨248, true, (28793/200000)⟩⟩, ⟨.polynomial 79, [2, 72], ⟨357, true, (188477/1000000)⟩⟩, ⟨.polynomial 54, [4], ⟨135, false, (172259/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [83, 103, 111, 14, 28, 77], ⟨269, false, (573311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [84, 104, 112, 15, 45, 8], ⟨456, true, (28599/250000)⟩⟩]
def state43 : List Endpoint := [⟨456, true, (28599/250000)⟩, ⟨269, false, (573311/1000000)⟩, ⟨135, false, (172259/250000)⟩, ⟨357, true, (188477/1000000)⟩, ⟨248, true, (28793/200000)⟩, ⟨158, false, (711831/1000000)⟩, ⟨347, true, (324197/1000000)⟩, ⟨345, true, (77741/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [85, 105, 113, 16, 12, 106], ⟨146, true, (167557/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [86, 106, 114, 17, 12, 48], ⟨469, true, (193291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 5, 113, 60, 111, 34, 93], ⟨179, true, (949/8000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [86, 100, 17, 61, 47, 102, 60], ⟨567, true, (847/6250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,3, false⟩, [86, 59, 115, 116, 30, 118], ⟨37, true, (156759/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [85, 4, 13, 110, 33, 107], ⟨346, true, (12979/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [86, 5, 14, 111, 113, 107, 39], ⟨368, true, (31919/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [87, 24, 26, 47, 114, 108, 40], ⟨378, true, (223351/1000000)⟩⟩]
def state44 : List Endpoint := [⟨378, true, (223351/1000000)⟩, ⟨368, true, (31919/250000)⟩, ⟨346, true, (12979/125000)⟩, ⟨37, true, (156759/1000000)⟩, ⟨567, true, (847/6250)⟩, ⟨179, true, (949/8000)⟩, ⟨469, true, (193291/1000000)⟩, ⟨146, true, (167557/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨378, true, (223351/1000000)⟩, ⟨368, true, (31919/250000)⟩, ⟨346, true, (12979/125000)⟩, ⟨37, true, (156759/1000000)⟩, ⟨567, true, (847/6250)⟩, ⟨179, true, (949/8000)⟩, ⟨469, true, (193291/1000000)⟩, ⟨456, true, (28599/250000)⟩, ⟨269, false, (573311/1000000)⟩, ⟨135, false, (172259/250000)⟩, ⟨357, true, (188477/1000000)⟩, ⟨248, true, (28793/200000)⟩, ⟨158, false, (711831/1000000)⟩, ⟨245, true, (74899/200000)⟩, ⟨239, true, (42073/125000)⟩, ⟨24, true, (455523/1000000)⟩, ⟨256, true, (33471/200000)⟩, ⟨147, true, (84069/500000)⟩, ⟨129, true, (4977/40000)⟩, ⟨127, true, (33921/250000)⟩, ⟨157, true, (9661/62500)⟩, ⟨149, true, (179869/1000000)⟩, ⟨359, true, (53619/200000)⟩, ⟨235, true, (537/2500)⟩, ⟨234, true, (136079/1000000)⟩, ⟨136, true, (313373/1000000)⟩, ⟨259, true, (330601/1000000)⟩, ⟨247, false, (3961/8000)⟩, ⟨247, true, (43699/125000)⟩, ⟨16, true, (314969/1000000)⟩, ⟨249, true, (744883/1000000)⟩, ⟨236, true, (15311/125000)⟩, ⟨679, true, (145033/1000000)⟩, ⟨267, true, (20449/125000)⟩, ⟨579, true, (144601/1000000)⟩, ⟨479, true, (275107/1000000)⟩, ⟨347, false, (67459/125000)⟩, ⟨126, false, (56679/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨358, false, (428261/1000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 17, 18, 21, 23, 25, 26, 27, 28, 29, 30, 35, 36, 42, 45, 47, 48, 51, 55, 56, 58, 59, 61, 62, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [27, 61, 33, 72, 26, 62, 34], ⟨569, true, (147321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [48, 36, 71, 29, 25, 15], ⟨237, true, (15097/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [48, 22, 21, 73, 33, 68, 27], ⟨367, true, (127787/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [40, 59, 36, 22, 16, 66, 10], ⟨457, true, (90267/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [41, 60, 37, 23, 34, 25, 10], ⟨479, true, (27579/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [42, 61, 38, 24, 31, 63, 4], ⟨579, true, (144989/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [14, 38, 76, 39, 88, 35, 82], ⟨17, true, (64503/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [51, 14, 73, 9, 5, 35, 78], ⟨267, true, (32841/200000)⟩⟩]
def state45 : List Endpoint := [⟨267, true, (32841/200000)⟩, ⟨17, true, (64503/500000)⟩, ⟨579, true, (144989/1000000)⟩, ⟨479, true, (27579/100000)⟩, ⟨457, true, (90267/500000)⟩, ⟨367, true, (127787/1000000)⟩, ⟨237, true, (15097/100000)⟩, ⟨569, true, (147321/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [52, 15, 74, 10, 72, 3, 2], ⟨679, true, (72649/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [45, 70, 6, 11, 76, 72, 29], ⟨156, true, (236197/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [19, 30, 75, 20, 51, 22], ⟨578, false, (27607/50000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [0, 64, 68, 15, 34, 9, 85], ⟨236, true, (123279/1000000)⟩⟩, ⟨.polynomial 55, [73, 3], ⟨249, true, (186287/250000)⟩⟩, ⟨.polynomial 2, [92, 91, 9], ⟨45, true, (183267/500000)⟩⟩, ⟨.polynomial 56, [93, 7, 31], ⟨14, true, (6096/15625)⟩⟩, ⟨.polynomial 80, [93, 90, 19], ⟨56, true, (4019/12500)⟩⟩]
def state46 : List Endpoint := [⟨56, true, (4019/12500)⟩, ⟨14, true, (6096/15625)⟩, ⟨45, true, (183267/500000)⟩, ⟨249, true, (186287/250000)⟩, ⟨236, true, (123279/1000000)⟩, ⟨578, false, (27607/50000)⟩, ⟨156, true, (236197/1000000)⟩, ⟨679, true, (72649/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 57, [9, 91, 72], ⟨16, true, (157503/500000)⟩⟩, ⟨.polynomial 58, [15, 87, 81], ⟨239, true, (33697/100000)⟩⟩, ⟨.polynomial 59, [90, 34, 25], ⟨245, true, (374751/1000000)⟩⟩, ⟨.polynomial 60, [91, 11, 80], ⟨247, true, (70041/200000)⟩⟩, ⟨.polynomial 61, [67, 90, 15], ⟨247, false, (247221/500000)⟩⟩, ⟨.polynomial 61, [68, 1, 91], ⟨479, false, (420027/1000000)⟩⟩, ⟨.polynomial 62, [93, 92, 16], ⟨259, true, (330989/1000000)⟩⟩, ⟨.polynomial 63, [25, 89, 30], ⟨345, true, (77807/250000)⟩⟩]
def state47 : List Endpoint := [⟨345, true, (77807/250000)⟩, ⟨259, true, (330989/1000000)⟩, ⟨479, false, (420027/1000000)⟩, ⟨247, false, (247221/500000)⟩, ⟨247, true, (70041/200000)⟩, ⟨245, true, (374751/1000000)⟩, ⟨239, true, (33697/100000)⟩, ⟨16, true, (157503/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 64, [90, 25, 81], ⟨358, true, (78419/250000)⟩⟩, ⟨.polynomial 65, [90, 22, 81], ⟨136, true, (313787/1000000)⟩⟩, ⟨.polynomial 66, [91, 26, 80], ⟨138, true, (409351/1000000)⟩⟩, ⟨.polynomial 67, [92, 91, 32], ⟨139, true, (2437/8000)⟩⟩, ⟨.polynomial 3, [18, 85, 83], ⟨158, true, (422197/1000000)⟩⟩, ⟨.polynomial 7, [44, 47, 111, 16, 77], ⟨29, true, (468/3125)⟩⟩, ⟨.polynomial 81, [54, 100, 12, 10, 77], ⟨237, true, (30273/200000)⟩⟩, ⟨.polynomial 83, [105, 18, 13, 42, 76], ⟨234, true, (34119/250000)⟩⟩]
def state48 : List Endpoint := [⟨234, true, (34119/250000)⟩, ⟨237, true, (30273/200000)⟩, ⟨29, true, (468/3125)⟩, ⟨158, true, (422197/1000000)⟩, ⟨139, true, (2437/8000)⟩, ⟨138, true, (409351/1000000)⟩, ⟨136, true, (313787/1000000)⟩, ⟨358, true, (78419/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨234, true, (34119/250000)⟩, ⟨237, true, (30273/200000)⟩, ⟨29, true, (468/3125)⟩, ⟨158, true, (422197/1000000)⟩, ⟨139, true, (2437/8000)⟩, ⟨138, true, (409351/1000000)⟩, ⟨136, true, (313787/1000000)⟩, ⟨358, true, (78419/250000)⟩, ⟨345, true, (77807/250000)⟩, ⟨259, true, (330989/1000000)⟩, ⟨479, false, (420027/1000000)⟩, ⟨247, false, (247221/500000)⟩, ⟨247, true, (70041/200000)⟩, ⟨245, true, (374751/1000000)⟩, ⟨239, true, (33697/100000)⟩, ⟨16, true, (157503/500000)⟩, ⟨56, true, (4019/12500)⟩, ⟨14, true, (6096/15625)⟩, ⟨45, true, (183267/500000)⟩, ⟨249, true, (186287/250000)⟩, ⟨236, true, (123279/1000000)⟩, ⟨679, true, (72649/500000)⟩, ⟨267, true, (32841/200000)⟩, ⟨17, true, (64503/500000)⟩, ⟨579, true, (144989/1000000)⟩, ⟨479, true, (27579/100000)⟩, ⟨457, true, (90267/500000)⟩, ⟨367, true, (127787/1000000)⟩, ⟨569, true, (147321/1000000)⟩, ⟨37, true, (156759/1000000)⟩, ⟨179, true, (949/8000)⟩, ⟨269, false, (573311/1000000)⟩, ⟨135, false, (172259/250000)⟩, ⟨24, true, (455523/1000000)⟩, ⟨147, true, (84069/500000)⟩, ⟨359, true, (53619/200000)⟩, ⟨347, false, (67459/125000)⟩, ⟨126, false, (56679/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨358, false, (428261/1000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 31, 35, 37, 40, 41, 47, 49, 54, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 69, [74, 35, 14, 7, 39], ⟨235, true, (215799/1000000)⟩⟩, ⟨.polynomial 84, [34, 70, 18, 1, 49], ⟨34, true, (219557/500000)⟩⟩, ⟨.polynomial 12, [20, 74, 82, 15, 54], ⟨456, true, (114571/1000000)⟩⟩, ⟨.polynomial 13, [20, 75, 83, 76, 55], ⟨146, true, (167563/1000000)⟩⟩, ⟨.polynomial 14, [4, 0, 76, 73, 52], ⟨346, true, (12989/125000)⟩⟩, ⟨.polynomial 71, [13, 63, 72, 67, 43], ⟨359, true, (4193/15625)⟩⟩, ⟨.polynomial 15, [75, 64, 10, 69, 38], ⟨149, true, (9009/50000)⟩⟩, ⟨.polynomial 17, [74, 61, 72, 10, 47], ⟨157, true, (77291/500000)⟩⟩]
def state49 : List Endpoint := [⟨157, true, (77291/500000)⟩, ⟨149, true, (9009/50000)⟩, ⟨359, true, (4193/15625)⟩, ⟨346, true, (12989/125000)⟩, ⟨146, true, (167563/1000000)⟩, ⟨456, true, (114571/1000000)⟩, ⟨34, true, (219557/500000)⟩, ⟨235, true, (215799/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 72, [20, 38, 78, 42, 18], ⟨127, true, (136133/1000000)⟩⟩, ⟨.polynomial 73, [11, 2, 85, 28, 58], ⟨129, true, (24923/200000)⟩⟩, ⟨.polynomial 74, [6, 80, 66, 29, 71, 0, 41], ⟨147, true, (16827/100000)⟩⟩, ⟨.polynomial 22, [44, 77, 83, 92, 91, 10, 55], ⟨26, true, (269939/1000000)⟩⟩, ⟨.polynomial 75, [12, 40, 31, 78, 26, 9, 54], ⟨256, true, (167921/1000000)⟩⟩, ⟨.polynomial 76, [46, 43, 30, 83, 95, 38, 61], ⟨79, true, (68931/500000)⟩⟩, ⟨.polynomial 34, [2, 94, 86], ⟨24, true, (455939/1000000)⟩⟩, ⟨.polynomial 36, [94, 38, 4], ⟨14, true, (97569/250000)⟩⟩]
def state50 : List Endpoint := [⟨14, true, (97569/250000)⟩, ⟨24, true, (455939/1000000)⟩, ⟨79, true, (68931/500000)⟩, ⟨256, true, (167921/1000000)⟩, ⟨26, true, (269939/1000000)⟩, ⟨147, true, (16827/100000)⟩, ⟨129, true, (24923/200000)⟩, ⟨127, true, (136133/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 38, [95, 2, 41], ⟨49, true, (126663/250000)⟩⟩, ⟨.polynomial 40, [18, 87, 81], ⟨239, true, (67473/200000)⟩⟩, ⟨.polynomial 41, [90, 5, 15], ⟨245, true, (93873/250000)⟩⟩, ⟨.polynomial 77, [10, 41, 75], ⟨126, true, (196669/500000)⟩⟩, ⟨.polynomial 44, [15, 86, 17], ⟨345, true, (311483/1000000)⟩⟩, ⟨.polynomial 78, [16, 48, 82], ⟨347, true, (324699/1000000)⟩⟩, ⟨.polynomial 85, [54, 63, 27], ⟨158, false, (353973/500000)⟩⟩, ⟨.polynomial 82, [82, 34], ⟨248, true, (18019/125000)⟩⟩]
def state51 : List Endpoint := [⟨248, true, (18019/125000)⟩, ⟨158, false, (353973/500000)⟩, ⟨347, true, (324699/1000000)⟩, ⟨345, true, (311483/1000000)⟩, ⟨126, true, (196669/500000)⟩, ⟨245, true, (93873/250000)⟩, ⟨239, true, (67473/200000)⟩, ⟨49, true, (126663/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 79, [2, 68], ⟨357, true, (188769/1000000)⟩⟩, ⟨.polynomial 54, [4], ⟨135, false, (688517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [78, 98, 106, 14, 28, 73], ⟨269, false, (573247/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [79, 99, 107, 15, 45, 8], ⟨456, true, (57343/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [80, 100, 108, 16, 12, 101], ⟨146, true, (167583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [81, 101, 109, 17, 12, 48], ⟨469, true, (48369/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [81, 94, 16, 59, 46, 96, 58], ⟨567, true, (2121/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,3, false⟩, [81, 57, 109, 110, 29, 112], ⟨37, true, (78457/500000)⟩⟩]
def state52 : List Endpoint := [⟨37, true, (78457/500000)⟩, ⟨567, true, (2121/15625)⟩, ⟨469, true, (48369/250000)⟩, ⟨146, true, (167583/1000000)⟩, ⟨456, true, (57343/500000)⟩, ⟨269, false, (573247/1000000)⟩, ⟨135, false, (688517/1000000)⟩, ⟨357, true, (188769/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [80, 3, 12, 104, 32, 101], ⟨346, true, (25979/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [81, 4, 13, 105, 107, 101, 38], ⟨368, true, (5119/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [82, 23, 25, 46, 108, 102, 39], ⟨378, true, (224703/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [46, 96, 57, 107, 44, 97, 59], ⟨569, true, (73771/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [83, 61, 106, 48, 36, 18], ⟨237, true, (9473/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [83, 29, 28, 108, 57, 103, 43], ⟨367, true, (12801/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [75, 94, 60, 29, 19, 101, 10], ⟨457, true, (11309/62500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [76, 95, 61, 30, 58, 32, 9], ⟨479, true, (138037/500000)⟩⟩]
def state53 : List Endpoint := [⟨479, true, (138037/500000)⟩, ⟨457, true, (11309/62500)⟩, ⟨367, true, (12801/100000)⟩, ⟨237, true, (9473/62500)⟩, ⟨569, true, (73771/500000)⟩, ⟨378, true, (224703/1000000)⟩, ⟨368, true, (5119/40000)⟩, ⟨346, true, (25979/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨479, true, (138037/500000)⟩, ⟨457, true, (11309/62500)⟩, ⟨367, true, (12801/100000)⟩, ⟨237, true, (9473/62500)⟩, ⟨569, true, (73771/500000)⟩, ⟨378, true, (224703/1000000)⟩, ⟨368, true, (5119/40000)⟩, ⟨346, true, (25979/250000)⟩, ⟨37, true, (78457/500000)⟩, ⟨567, true, (2121/15625)⟩, ⟨456, true, (57343/500000)⟩, ⟨269, false, (573247/1000000)⟩, ⟨135, false, (688517/1000000)⟩, ⟨357, true, (188769/1000000)⟩, ⟨248, true, (18019/125000)⟩, ⟨158, false, (353973/500000)⟩, ⟨24, true, (455939/1000000)⟩, ⟨256, true, (167921/1000000)⟩, ⟨147, true, (16827/100000)⟩, ⟨129, true, (24923/200000)⟩, ⟨127, true, (136133/1000000)⟩, ⟨157, true, (77291/500000)⟩, ⟨359, true, (4193/15625)⟩, ⟨235, true, (215799/1000000)⟩, ⟨234, true, (34119/250000)⟩, ⟨139, true, (2437/8000)⟩, ⟨259, true, (330989/1000000)⟩, ⟨247, true, (70041/200000)⟩, ⟨16, true, (157503/500000)⟩, ⟨679, true, (72649/500000)⟩, ⟨267, true, (32841/200000)⟩, ⟨179, true, (949/8000)⟩, ⟨347, false, (67459/125000)⟩, ⟨126, false, (56679/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨358, false, (428261/1000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 25, 27, 29, 30, 31, 32, 34, 39, 40, 44, 49, 52, 55, 61, 62, 70, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [33, 52, 30, 20, 26, 54, 4], ⟨579, true, (145149/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [12, 30, 67, 31, 79, 29, 73], ⟨17, true, (16127/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [42, 12, 64, 9, 5, 29, 69], ⟨267, true, (82269/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [43, 13, 65, 10, 63, 3, 2], ⟨679, true, (145409/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [36, 61, 6, 11, 67, 63, 25], ⟨156, true, (236217/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [17, 26, 66, 18, 42, 20], ⟨578, false, (549529/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [0, 55, 59, 15, 29, 9, 76], ⟨236, true, (123693/1000000)⟩⟩, ⟨.polynomial 55, [64, 3], ⟨249, true, (745259/1000000)⟩⟩]
def state54 : List Endpoint := [⟨249, true, (745259/1000000)⟩, ⟨236, true, (123693/1000000)⟩, ⟨578, false, (549529/1000000)⟩, ⟨156, true, (236217/1000000)⟩, ⟨679, true, (145409/1000000)⟩, ⟨267, true, (82269/500000)⟩, ⟨17, true, (16127/125000)⟩, ⟨579, true, (145149/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 2, [83, 82, 9], ⟨45, true, (11467/31250)⟩⟩, ⟨.polynomial 56, [84, 7, 27], ⟨14, true, (195143/500000)⟩⟩, ⟨.polynomial 80, [84, 81, 19], ⟨56, true, (20109/62500)⟩⟩, ⟨.polynomial 57, [9, 82, 63], ⟨16, true, (39377/125000)⟩⟩, ⟨.polynomial 58, [15, 78, 72], ⟨239, true, (10549/31250)⟩⟩, ⟨.polynomial 59, [81, 30, 23], ⟨245, true, (375607/1000000)⟩⟩, ⟨.polynomial 60, [82, 11, 71], ⟨247, true, (175269/500000)⟩⟩, ⟨.polynomial 61, [58, 81, 15], ⟨247, false, (247079/500000)⟩⟩]
def state55 : List Endpoint := [⟨247, false, (247079/500000)⟩, ⟨247, true, (175269/500000)⟩, ⟨245, true, (375607/1000000)⟩, ⟨239, true, (10549/31250)⟩, ⟨16, true, (39377/125000)⟩, ⟨56, true, (20109/62500)⟩, ⟨14, true, (195143/500000)⟩, ⟨45, true, (11467/31250)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 61, [59, 1, 82], ⟨479, false, (209847/500000)⟩⟩, ⟨.polynomial 62, [84, 83, 16], ⟨259, true, (331149/1000000)⟩⟩, ⟨.polynomial 63, [25, 80, 28], ⟨345, true, (155801/500000)⟩⟩, ⟨.polynomial 64, [81, 25, 72], ⟨358, true, (12559/40000)⟩⟩, ⟨.polynomial 65, [81, 22, 72], ⟨136, true, (31401/100000)⟩⟩, ⟨.polynomial 66, [82, 26, 71], ⟨138, true, (410703/1000000)⟩⟩, ⟨.polynomial 3, [17, 75, 73], ⟨158, true, (422217/1000000)⟩⟩, ⟨.polynomial 7, [39, 42, 101, 15, 67], ⟨29, true, (149937/1000000)⟩⟩]
def state56 : List Endpoint := [⟨29, true, (149937/1000000)⟩, ⟨158, true, (422217/1000000)⟩, ⟨138, true, (410703/1000000)⟩, ⟨136, true, (31401/100000)⟩, ⟨358, true, (12559/40000)⟩, ⟨345, true, (155801/500000)⟩, ⟨259, true, (331149/1000000)⟩, ⟨479, false, (209847/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 81, [48, 90, 11, 9, 67], ⟨237, true, (151781/1000000)⟩⟩, ⟨.polynomial 83, [95, 17, 12, 39, 66], ⟨234, true, (136661/1000000)⟩⟩, ⟨.polynomial 69, [96, 48, 13, 6, 61], ⟨235, true, (43263/200000)⟩⟩, ⟨.polynomial 84, [43, 92, 17, 1, 71], ⟨34, true, (219783/500000)⟩⟩, ⟨.polynomial 12, [19, 96, 104, 14, 76], ⟨456, true, (114767/1000000)⟩⟩, ⟨.polynomial 13, [19, 97, 105, 98, 77], ⟨146, true, (33517/200000)⟩⟩, ⟨.polynomial 14, [4, 0, 98, 95, 74], ⟨346, true, (103953/1000000)⟩⟩, ⟨.polynomial 71, [12, 85, 94, 89, 65], ⟨359, true, (134233/500000)⟩⟩]
def state57 : List Endpoint := [⟨359, true, (134233/500000)⟩, ⟨346, true, (103953/1000000)⟩, ⟨146, true, (33517/200000)⟩, ⟨456, true, (114767/1000000)⟩, ⟨34, true, (219783/500000)⟩, ⟨235, true, (43263/200000)⟩, ⟨234, true, (136661/1000000)⟩, ⟨237, true, (151781/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 15, [97, 86, 57, 91, 44], ⟨149, true, (45079/250000)⟩⟩, ⟨.polynomial 17, [96, 83, 94, 10, 69], ⟨157, true, (30917/200000)⟩⟩, ⟨.polynomial 72, [19, 65, 100, 52, 17], ⟨127, true, (27273/200000)⟩⟩, ⟨.polynomial 73, [11, 2, 107, 27, 80], ⟨129, true, (15587/125000)⟩⟩, ⟨.polynomial 74, [6, 102, 88, 28, 93, 0, 47], ⟨147, true, (168323/1000000)⟩⟩, ⟨.polynomial 22, [53, 99, 105, 114, 113, 10, 77], ⟨26, true, (135071/500000)⟩⟩, ⟨.polynomial 75, [12, 42, 30, 100, 25, 9, 76], ⟨256, true, (168187/1000000)⟩⟩, ⟨.polynomial 76, [55, 70, 29, 105, 117, 39, 83], ⟨79, true, (8623/62500)⟩⟩]
def state58 : List Endpoint := [⟨79, true, (8623/62500)⟩, ⟨256, true, (168187/1000000)⟩, ⟨26, true, (135071/500000)⟩, ⟨147, true, (168323/1000000)⟩, ⟨129, true, (15587/125000)⟩, ⟨127, true, (27273/200000)⟩, ⟨157, true, (30917/200000)⟩, ⟨149, true, (45079/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨79, true, (8623/62500)⟩, ⟨256, true, (168187/1000000)⟩, ⟨26, true, (135071/500000)⟩, ⟨147, true, (168323/1000000)⟩, ⟨129, true, (15587/125000)⟩, ⟨127, true, (27273/200000)⟩, ⟨157, true, (30917/200000)⟩, ⟨149, true, (45079/250000)⟩, ⟨359, true, (134233/500000)⟩, ⟨346, true, (103953/1000000)⟩, ⟨456, true, (114767/1000000)⟩, ⟨34, true, (219783/500000)⟩, ⟨235, true, (43263/200000)⟩, ⟨234, true, (136661/1000000)⟩, ⟨237, true, (151781/1000000)⟩, ⟨29, true, (149937/1000000)⟩, ⟨138, true, (410703/1000000)⟩, ⟨136, true, (31401/100000)⟩, ⟨259, true, (331149/1000000)⟩, ⟨247, false, (247079/500000)⟩, ⟨247, true, (175269/500000)⟩, ⟨16, true, (39377/125000)⟩, ⟨56, true, (20109/62500)⟩, ⟨45, true, (11467/31250)⟩, ⟨249, true, (745259/1000000)⟩, ⟨236, true, (123693/1000000)⟩, ⟨679, true, (145409/1000000)⟩, ⟨267, true, (82269/500000)⟩, ⟨17, true, (16127/125000)⟩, ⟨579, true, (145149/1000000)⟩, ⟨479, true, (138037/500000)⟩, ⟨457, true, (11309/62500)⟩, ⟨367, true, (12801/100000)⟩, ⟨569, true, (73771/500000)⟩, ⟨37, true, (78457/500000)⟩, ⟨135, false, (688517/1000000)⟩, ⟨139, true, (2437/8000)⟩, ⟨179, true, (949/8000)⟩, ⟨347, false, (67459/125000)⟩, ⟨126, false, (56679/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨358, false, (428261/1000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 22, 24, 25, 28, 29, 31, 32, 33, 36, 37, 38, 39, 40, 41, 42, 44, 48, 52, 65, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 34, [2, 82, 74], ⟨24, true, (228071/500000)⟩⟩, ⟨.polynomial 36, [82, 29, 4], ⟨14, true, (390339/1000000)⟩⟩, ⟨.polynomial 38, [83, 2, 32], ⟨49, true, (253521/500000)⟩⟩, ⟨.polynomial 40, [17, 75, 69], ⟨239, true, (337781/1000000)⟩⟩, ⟨.polynomial 41, [78, 5, 14], ⟨245, true, (187977/500000)⟩⟩, ⟨.polynomial 77, [10, 32, 63], ⟨126, true, (393903/1000000)⟩⟩, ⟨.polynomial 44, [15, 74, 16], ⟨345, true, (7793/25000)⟩⟩, ⟨.polynomial 78, [16, 39, 70], ⟨347, true, (324963/1000000)⟩⟩]
def state59 : List Endpoint := [⟨347, true, (324963/1000000)⟩, ⟨345, true, (7793/25000)⟩, ⟨126, true, (393903/1000000)⟩, ⟨245, true, (187977/500000)⟩, ⟨239, true, (337781/1000000)⟩, ⟨49, true, (253521/500000)⟩, ⟨14, true, (390339/1000000)⟩, ⟨24, true, (228071/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 85, [43, 51, 24], ⟨158, false, (28243/40000)⟩⟩, ⟨.polynomial 82, [70, 28], ⟨248, true, (144229/1000000)⟩⟩, ⟨.polynomial 79, [2, 56], ⟨357, true, (94461/500000)⟩⟩, ⟨.polynomial 54, [4], ⟨135, false, (17207/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [66, 86, 94, 14, 27, 61], ⟨269, false, (573219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [67, 87, 95, 15, 36, 8], ⟨456, true, (114821/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [68, 88, 96, 16, 12, 89], ⟨146, true, (167593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [69, 89, 97, 17, 12, 39], ⟨469, true, (193553/1000000)⟩⟩]
def state60 : List Endpoint := [⟨469, true, (193553/1000000)⟩, ⟨146, true, (167593/1000000)⟩, ⟨456, true, (114821/1000000)⟩, ⟨269, false, (573219/1000000)⟩, ⟨135, false, (17207/25000)⟩, ⟨357, true, (94461/500000)⟩, ⟨248, true, (144229/1000000)⟩, ⟨158, false, (28243/40000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [69, 82, 16, 50, 38, 84, 49], ⟨567, true, (33959/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,3, false⟩, [69, 48, 97, 98, 28, 100], ⟨37, true, (19623/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [68, 3, 12, 92, 31, 89], ⟨346, true, (51977/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 4, 13, 93, 95, 89, 35], ⟨368, true, (32031/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [70, 23, 25, 40, 96, 90, 36], ⟨378, true, (14087/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [40, 84, 48, 95, 39, 85, 50], ⟨569, true, (147633/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [71, 52, 94, 42, 35, 18], ⟨237, true, (151887/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [71, 29, 28, 96, 48, 91, 40], ⟨367, true, (2002/15625)⟩⟩]
def state61 : List Endpoint := [⟨367, true, (2002/15625)⟩, ⟨237, true, (151887/1000000)⟩, ⟨569, true, (147633/1000000)⟩, ⟨378, true, (14087/62500)⟩, ⟨368, true, (32031/250000)⟩, ⟨346, true, (51977/500000)⟩, ⟨37, true, (19623/125000)⟩, ⟨567, true, (33959/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [63, 82, 51, 29, 19, 89, 10], ⟨457, true, (181141/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [64, 83, 52, 30, 49, 32, 9], ⟨479, true, (276197/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [65, 84, 53, 31, 44, 86, 4], ⟨579, true, (7261/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [14, 53, 99, 54, 111, 48, 105], ⟨17, true, (6451/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [74, 14, 96, 9, 5, 48, 101], ⟨267, true, (82357/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [75, 15, 97, 10, 95, 3, 2], ⟨679, true, (72729/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [68, 93, 6, 11, 99, 95, 36], ⟨156, true, (59057/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [19, 37, 98, 20, 74, 22], ⟨578, false, (21931/40000)⟩⟩]
def state62 : List Endpoint := [⟨578, false, (21931/40000)⟩, ⟨156, true, (59057/250000)⟩, ⟨679, true, (72729/500000)⟩, ⟨267, true, (82357/500000)⟩, ⟨17, true, (6451/50000)⟩, ⟨579, true, (7261/50000)⟩, ⟨479, true, (276197/1000000)⟩, ⟨457, true, (181141/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨578, false, (21931/40000)⟩, ⟨156, true, (59057/250000)⟩, ⟨679, true, (72729/500000)⟩, ⟨267, true, (82357/500000)⟩, ⟨17, true, (6451/50000)⟩, ⟨579, true, (7261/50000)⟩, ⟨479, true, (276197/1000000)⟩, ⟨457, true, (181141/1000000)⟩, ⟨367, true, (2002/15625)⟩, ⟨237, true, (151887/1000000)⟩, ⟨569, true, (147633/1000000)⟩, ⟨378, true, (14087/62500)⟩, ⟨368, true, (32031/250000)⟩, ⟨346, true, (51977/500000)⟩, ⟨37, true, (19623/125000)⟩, ⟨567, true, (33959/250000)⟩, ⟨456, true, (114821/1000000)⟩, ⟨269, false, (573219/1000000)⟩, ⟨135, false, (17207/25000)⟩, ⟨248, true, (144229/1000000)⟩, ⟨24, true, (228071/500000)⟩, ⟨256, true, (168187/1000000)⟩, ⟨147, true, (168323/1000000)⟩, ⟨129, true, (15587/125000)⟩, ⟨359, true, (134233/500000)⟩, ⟨235, true, (43263/200000)⟩, ⟨234, true, (136661/1000000)⟩, ⟨139, true, (2437/8000)⟩, ⟨179, true, (949/8000)⟩, ⟨126, false, (56679/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨138, false, (149492912359/250000000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 31, 33, 35, 36, 40, 44, 45, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [0, 44, 48, 15, 25, 9, 65], ⟨236, true, (24781/200000)⟩⟩, ⟨.polynomial 55, [53, 3], ⟨249, true, (186327/250000)⟩⟩, ⟨.polynomial 2, [72, 71, 9], ⟨45, true, (367141/1000000)⟩⟩, ⟨.polynomial 56, [73, 7, 25], ⟨14, true, (390343/1000000)⟩⟩, ⟨.polynomial 80, [73, 70, 19], ⟨56, true, (80459/250000)⟩⟩, ⟨.polynomial 57, [9, 71, 52], ⟨16, true, (15751/50000)⟩⟩, ⟨.polynomial 58, [15, 67, 61], ⟨239, true, (337887/1000000)⟩⟩, ⟨.polynomial 59, [70, 28, 23], ⟨245, true, (47001/125000)⟩⟩]
def state63 : List Endpoint := [⟨245, true, (47001/125000)⟩, ⟨239, true, (337887/1000000)⟩, ⟨16, true, (15751/50000)⟩, ⟨56, true, (80459/250000)⟩, ⟨14, true, (390343/1000000)⟩, ⟨45, true, (367141/1000000)⟩, ⟨249, true, (186327/250000)⟩, ⟨236, true, (24781/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 60, [71, 11, 60], ⟨247, true, (175357/500000)⟩⟩, ⟨.polynomial 61, [47, 70, 15], ⟨247, false, (98807/200000)⟩⟩, ⟨.polynomial 61, [48, 1, 71], ⟨479, false, (209759/500000)⟩⟩, ⟨.polynomial 62, [73, 72, 16], ⟨259, true, (16561/50000)⟩⟩, ⟨.polynomial 63, [25, 69, 28], ⟨345, true, (12471/40000)⟩⟩, ⟨.polynomial 64, [70, 25, 61], ⟨358, true, (78531/250000)⟩⟩, ⟨.polynomial 65, [70, 22, 61], ⟨136, true, (19633/62500)⟩⟩, ⟨.polynomial 66, [71, 26, 60], ⟨138, true, (6428/15625)⟩⟩]
def state64 : List Endpoint := [⟨138, true, (6428/15625)⟩, ⟨136, true, (19633/62500)⟩, ⟨358, true, (78531/250000)⟩, ⟨345, true, (12471/40000)⟩, ⟨259, true, (16561/50000)⟩, ⟨479, false, (209759/500000)⟩, ⟨247, false, (98807/200000)⟩, ⟨247, true, (175357/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 3, [17, 64, 62], ⟨158, true, (105557/250000)⟩⟩, ⟨.polynomial 7, [37, 40, 90, 15, 56], ⟨29, true, (150017/1000000)⟩⟩, ⟨.polynomial 81, [44, 79, 11, 9, 56], ⟨237, true, (151999/1000000)⟩⟩, ⟨.polynomial 83, [84, 17, 12, 38, 55], ⟨234, true, (136749/1000000)⟩⟩, ⟨.polynomial 69, [85, 44, 13, 6, 51], ⟨235, true, (216581/1000000)⟩⟩, ⟨.polynomial 84, [41, 81, 17, 1, 60], ⟨34, true, (439783/1000000)⟩⟩, ⟨.polynomial 12, [19, 85, 93, 14, 65], ⟨456, true, (114859/1000000)⟩⟩, ⟨.polynomial 13, [19, 86, 94, 87, 66], ⟨146, true, (83797/500000)⟩⟩]
def state65 : List Endpoint := [⟨146, true, (83797/500000)⟩, ⟨456, true, (114859/1000000)⟩, ⟨34, true, (439783/1000000)⟩, ⟨235, true, (216581/1000000)⟩, ⟨234, true, (136749/1000000)⟩, ⟨237, true, (151999/1000000)⟩, ⟨29, true, (150017/1000000)⟩, ⟨158, true, (105557/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 14, [4, 0, 87, 84, 63], ⟨346, true, (25993/250000)⟩⟩, ⟨.polynomial 71, [12, 74, 83, 78, 55], ⟨359, true, (134259/500000)⟩⟩, ⟨.polynomial 15, [86, 75, 53, 80, 44], ⟨149, true, (90189/500000)⟩⟩, ⟨.polynomial 17, [85, 72, 83, 10, 59], ⟨157, true, (154587/1000000)⟩⟩, ⟨.polynomial 72, [19, 56, 89, 50, 17], ⟨127, true, (136483/1000000)⟩⟩, ⟨.polynomial 73, [11, 2, 96, 27, 69], ⟨129, true, (31183/250000)⟩⟩, ⟨.polynomial 74, [6, 91, 77, 28, 82, 0, 47], ⟨147, true, (168347/1000000)⟩⟩, ⟨.polynomial 22, [51, 88, 94, 103, 102, 10, 66], ⟨26, true, (67561/250000)⟩⟩]
def state66 : List Endpoint := [⟨26, true, (67561/250000)⟩, ⟨147, true, (168347/1000000)⟩, ⟨129, true, (31183/250000)⟩, ⟨127, true, (136483/1000000)⟩, ⟨157, true, (154587/1000000)⟩, ⟨149, true, (90189/500000)⟩, ⟨359, true, (134259/500000)⟩, ⟨346, true, (25993/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 75, [12, 42, 30, 89, 25, 9, 65], ⟨256, true, (33663/200000)⟩⟩, ⟨.polynomial 76, [53, 61, 29, 94, 106, 39, 72], ⟨79, true, (4313/31250)⟩⟩, ⟨.polynomial 34, [2, 105, 97], ⟨24, true, (114061/250000)⟩⟩, ⟨.polynomial 36, [105, 39, 4], ⟨14, true, (390367/1000000)⟩⟩, ⟨.polynomial 38, [106, 2, 42], ⟨49, true, (507213/1000000)⟩⟩, ⟨.polynomial 40, [18, 98, 92], ⟨239, true, (337999/1000000)⟩⟩, ⟨.polynomial 41, [101, 5, 15], ⟨245, true, (188087/500000)⟩⟩, ⟨.polynomial 77, [10, 42, 86], ⟨126, true, (394197/1000000)⟩⟩]
def state67 : List Endpoint := [⟨126, true, (394197/1000000)⟩, ⟨245, true, (188087/500000)⟩, ⟨239, true, (337999/1000000)⟩, ⟨49, true, (507213/1000000)⟩, ⟨14, true, (390367/1000000)⟩, ⟨24, true, (114061/250000)⟩, ⟨79, true, (4313/31250)⟩, ⟨256, true, (33663/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨126, true, (394197/1000000)⟩, ⟨245, true, (188087/500000)⟩, ⟨239, true, (337999/1000000)⟩, ⟨49, true, (507213/1000000)⟩, ⟨14, true, (390367/1000000)⟩, ⟨24, true, (114061/250000)⟩, ⟨79, true, (4313/31250)⟩, ⟨256, true, (33663/200000)⟩, ⟨26, true, (67561/250000)⟩, ⟨147, true, (168347/1000000)⟩, ⟨129, true, (31183/250000)⟩, ⟨127, true, (136483/1000000)⟩, ⟨157, true, (154587/1000000)⟩, ⟨149, true, (90189/500000)⟩, ⟨359, true, (134259/500000)⟩, ⟨346, true, (25993/250000)⟩, ⟨456, true, (114859/1000000)⟩, ⟨34, true, (439783/1000000)⟩, ⟨234, true, (136749/1000000)⟩, ⟨29, true, (150017/1000000)⟩, ⟨138, true, (6428/15625)⟩, ⟨136, true, (19633/62500)⟩, ⟨259, true, (16561/50000)⟩, ⟨247, false, (98807/200000)⟩, ⟨247, true, (175357/500000)⟩, ⟨16, true, (15751/50000)⟩, ⟨56, true, (80459/250000)⟩, ⟨45, true, (367141/1000000)⟩, ⟨249, true, (186327/250000)⟩, ⟨236, true, (24781/200000)⟩, ⟨679, true, (72729/500000)⟩, ⟨267, true, (82357/500000)⟩, ⟨579, true, (7261/50000)⟩, ⟨479, true, (276197/1000000)⟩, ⟨457, true, (181141/1000000)⟩, ⟨569, true, (147633/1000000)⟩, ⟨37, true, (19623/125000)⟩, ⟨139, true, (2437/8000)⟩, ⟨179, true, (949/8000)⟩, ⟨126, false, (56679/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨125, false, (180043713891/250000000000)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨45, false, (29955572167/50000000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 24, 25, 28, 30, 31, 34, 35, 37, 38, 39, 42, 43, 45, 46, 47, 50, 54, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 44, [15, 65, 16], ⟨345, true, (311831/1000000)⟩⟩, ⟨.polynomial 82, [59, 24], ⟨248, true, (144263/1000000)⟩⟩, ⟨.polynomial 54, [1], ⟨135, false, (688169/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [55, 74, 82, 11, 22, 50], ⟨269, false, (573207/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [56, 75, 83, 12, 31, 5], ⟨456, true, (22977/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [57, 76, 84, 13, 9, 77], ⟨146, true, (167597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [58, 77, 85, 14, 9, 34], ⟨469, true, (193587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [58, 70, 13, 43, 33, 72, 42], ⟨567, true, (67937/500000)⟩⟩]
def state68 : List Endpoint := [⟨567, true, (67937/500000)⟩, ⟨469, true, (193587/1000000)⟩, ⟨146, true, (167597/1000000)⟩, ⟨456, true, (22977/200000)⟩, ⟨269, false, (573207/1000000)⟩, ⟨135, false, (688169/1000000)⟩, ⟨248, true, (144263/1000000)⟩, ⟨345, true, (311831/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,3, false⟩, [58, 42, 85, 86, 25, 88], ⟨37, true, (78509/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 3, 9, 80, 82, 76, 29], ⟨368, true, (641/5000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 19, 21, 34, 83, 77, 30], ⟨378, true, (112873/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [34, 71, 42, 82, 33, 72, 43], ⟨569, true, (73837/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [59, 45, 81, 36, 30, 14], ⟨237, true, (76027/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [59, 25, 24, 83, 42, 78, 34], ⟨367, true, (128189/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [53, 69, 45, 25, 15, 76, 9], ⟨457, true, (181237/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [54, 70, 46, 26, 43, 28, 8], ⟨479, true, (276253/1000000)⟩⟩]
def state69 : List Endpoint := [⟨479, true, (276253/1000000)⟩, ⟨457, true, (181237/1000000)⟩, ⟨367, true, (128189/1000000)⟩, ⟨237, true, (76027/500000)⟩, ⟨569, true, (73837/500000)⟩, ⟨378, true, (112873/500000)⟩, ⟨368, true, (641/5000)⟩, ⟨37, true, (78509/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [55, 71, 47, 27, 38, 73, 4], ⟨579, true, (145253/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [13, 47, 86, 48, 98, 42, 92], ⟨17, true, (129021/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [62, 13, 83, 33, 5, 42, 88], ⟨267, true, (82403/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [63, 14, 84, 34, 82, 3, 2], ⟨679, true, (3637/25000)⟩⟩, ⟨.polynomial 55, [80, 0], ⟨249, true, (74533/100000)⟩⟩, ⟨.polynomial 2, [99, 98, 6], ⟨45, true, (367237/1000000)⟩⟩, ⟨.polynomial 56, [100, 4, 31], ⟨14, true, (12199/31250)⟩⟩, ⟨.polynomial 80, [100, 97, 15], ⟨56, true, (160937/500000)⟩⟩]
def state70 : List Endpoint := [⟨56, true, (160937/500000)⟩, ⟨14, true, (12199/31250)⟩, ⟨45, true, (367237/1000000)⟩, ⟨249, true, (74533/100000)⟩, ⟨679, true, (3637/25000)⟩, ⟨267, true, (82403/500000)⟩, ⟨17, true, (129021/1000000)⟩, ⟨579, true, (145253/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨56, true, (160937/500000)⟩, ⟨14, true, (12199/31250)⟩, ⟨45, true, (367237/1000000)⟩, ⟨249, true, (74533/100000)⟩, ⟨679, true, (3637/25000)⟩, ⟨267, true, (82403/500000)⟩, ⟨17, true, (129021/1000000)⟩, ⟨579, true, (145253/1000000)⟩, ⟨479, true, (276253/1000000)⟩, ⟨367, true, (128189/1000000)⟩, ⟨237, true, (76027/500000)⟩, ⟨569, true, (73837/500000)⟩, ⟨378, true, (112873/500000)⟩, ⟨368, true, (641/5000)⟩, ⟨37, true, (78509/500000)⟩, ⟨456, true, (22977/200000)⟩, ⟨269, false, (573207/1000000)⟩, ⟨135, false, (688169/1000000)⟩, ⟨248, true, (144263/1000000)⟩, ⟨24, true, (114061/250000)⟩, ⟨256, true, (33663/200000)⟩, ⟨147, true, (168347/1000000)⟩, ⟨129, true, (31183/250000)⟩, ⟨359, true, (134259/500000)⟩, ⟨346, true, (25993/250000)⟩, ⟨234, true, (136749/1000000)⟩, ⟨139, true, (2437/8000)⟩, ⟨179, true, (949/8000)⟩, ⟨126, false, (56679/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨349, false, (762327862391/1000000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨49, false, (2414496169/3125000000)⟩, ⟨39, false, (174101027213/250000000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (571739/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 29, 31, 33, 34, 38, 39, 42, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 57, [6, 61, 42], ⟨16, true, (315021/1000000)⟩⟩, ⟨.polynomial 58, [11, 57, 51], ⟨239, true, (169027/500000)⟩⟩, ⟨.polynomial 59, [60, 22, 17], ⟨245, true, (1881/5000)⟩⟩, ⟨.polynomial 60, [61, 8, 50], ⟨247, true, (175403/500000)⟩⟩, ⟨.polynomial 61, [39, 60, 12], ⟨247, false, (493979/1000000)⟩⟩, ⟨.polynomial 61, [40, 1, 61], ⟨479, false, (209713/500000)⟩⟩, ⟨.polynomial 62, [63, 62, 13], ⟨259, true, (331253/1000000)⟩⟩, ⟨.polynomial 63, [31, 59, 22], ⟨345, true, (311857/1000000)⟩⟩]
def state71 : List Endpoint := [⟨345, true, (311857/1000000)⟩, ⟨259, true, (331253/1000000)⟩, ⟨479, false, (209713/500000)⟩, ⟨247, false, (493979/1000000)⟩, ⟨247, true, (175403/500000)⟩, ⟨245, true, (1881/5000)⟩, ⟨239, true, (169027/500000)⟩, ⟨16, true, (315021/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 64, [60, 21, 51], ⟨358, true, (1571/5000)⟩⟩, ⟨.polynomial 66, [60, 21, 50], ⟨138, true, (205873/500000)⟩⟩, ⟨.polynomial 7, [29, 32, 78, 13, 46], ⟨29, true, (75027/500000)⟩⟩, ⟨.polynomial 81, [36, 67, 9, 7, 46], ⟨237, true, (152113/1000000)⟩⟩, ⟨.polynomial 83, [72, 15, 10, 30, 46], ⟨234, true, (136793/1000000)⟩⟩, ⟨.polynomial 69, [73, 36, 11, 4, 43], ⟨235, true, (108359/500000)⟩⟩, ⟨.polynomial 12, [16, 72, 80, 11, 53], ⟨456, true, (14363/125000)⟩⟩, ⟨.polynomial 13, [16, 73, 81, 74, 54], ⟨146, true, (83799/500000)⟩⟩]
def state72 : List Endpoint := [⟨146, true, (83799/500000)⟩, ⟨456, true, (14363/125000)⟩, ⟨235, true, (108359/500000)⟩, ⟨234, true, (136793/1000000)⟩, ⟨237, true, (152113/1000000)⟩, ⟨29, true, (75027/500000)⟩, ⟨138, true, (205873/500000)⟩, ⟨358, true, (1571/5000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 14, [3, 0, 74, 71, 52], ⟨346, true, (103981/1000000)⟩⟩, ⟨.polynomial 71, [9, 61, 70, 65, 46], ⟨359, true, (268543/1000000)⟩⟩, ⟨.polynomial 15, [73, 62, 44, 67, 35], ⟨149, true, (180407/1000000)⟩⟩, ⟨.polynomial 72, [15, 46, 75, 40, 13], ⟨127, true, (27309/200000)⟩⟩, ⟨.polynomial 73, [9, 1, 82, 23, 57], ⟨129, true, (124749/1000000)⟩⟩, ⟨.polynomial 74, [5, 77, 63, 24, 68, 0, 37], ⟨147, true, (168357/1000000)⟩⟩, ⟨.polynomial 22, [41, 74, 80, 89, 88, 8, 55], ⟨26, true, (54059/200000)⟩⟩, ⟨.polynomial 75, [10, 34, 26, 75, 21, 8, 54], ⟨256, true, (168379/1000000)⟩⟩]
def state73 : List Endpoint := [⟨256, true, (168379/1000000)⟩, ⟨26, true, (54059/200000)⟩, ⟨147, true, (168357/1000000)⟩, ⟨129, true, (124749/1000000)⟩, ⟨127, true, (27309/200000)⟩, ⟨149, true, (180407/1000000)⟩, ⟨359, true, (268543/1000000)⟩, ⟨346, true, (103981/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 76, [43, 51, 25, 80, 92, 32, 60], ⟨79, true, (138039/1000000)⟩⟩, ⟨.polynomial 34, [2, 91, 83], ⟨24, true, (91259/200000)⟩⟩, ⟨.polynomial 36, [91, 32, 4], ⟨14, true, (195189/500000)⟩⟩, ⟨.polynomial 38, [92, 2, 35], ⟨49, true, (126823/250000)⟩⟩, ⟨.polynomial 40, [16, 84, 78], ⟨239, true, (338113/1000000)⟩⟩, ⟨.polynomial 41, [87, 5, 14], ⟨245, true, (376283/1000000)⟩⟩, ⟨.polynomial 77, [10, 35, 72], ⟨126, true, (394351/1000000)⟩⟩, ⟨.polynomial 44, [14, 83, 16], ⟨345, true, (62377/200000)⟩⟩]
def state74 : List Endpoint := [⟨345, true, (62377/200000)⟩, ⟨126, true, (394351/1000000)⟩, ⟨245, true, (376283/1000000)⟩, ⟨239, true, (338113/1000000)⟩, ⟨49, true, (126823/250000)⟩, ⟨14, true, (195189/500000)⟩, ⟨24, true, (91259/200000)⟩, ⟨79, true, (138039/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 78, [15, 41, 79], ⟨347, true, (32517/100000)⟩⟩, ⟨.polynomial 82, [78, 28], ⟨248, true, (72139/500000)⟩⟩, ⟨.polynomial 54, [2], ⟨135, false, (137623/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [74, 93, 101, 12, 24, 70], ⟨269, false, (573201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [75, 94, 102, 13, 38, 6], ⟨456, true, (114917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [76, 95, 103, 14, 10, 96], ⟨146, true, (167599/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [77, 96, 104, 15, 10, 41], ⟨469, true, (193603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [77, 89, 14, 53, 39, 91, 50], ⟨567, true, (135891/1000000)⟩⟩]
def state75 : List Endpoint := [⟨567, true, (135891/1000000)⟩, ⟨469, true, (193603/1000000)⟩, ⟨146, true, (167599/1000000)⟩, ⟨456, true, (114917/1000000)⟩, ⟨269, false, (573201/1000000)⟩, ⟨135, false, (137623/200000)⟩, ⟨248, true, (72139/500000)⟩, ⟨347, true, (32517/100000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨567, true, (135891/1000000)⟩, ⟨469, true, (193603/1000000)⟩, ⟨146, true, (167599/1000000)⟩, ⟨456, true, (114917/1000000)⟩, ⟨269, false, (573201/1000000)⟩, ⟨135, false, (137623/200000)⟩, ⟨248, true, (72139/500000)⟩, ⟨347, true, (32517/100000)⟩, ⟨126, true, (394351/1000000)⟩, ⟨245, true, (376283/1000000)⟩, ⟨239, true, (338113/1000000)⟩, ⟨24, true, (91259/200000)⟩, ⟨256, true, (168379/1000000)⟩, ⟨147, true, (168357/1000000)⟩, ⟨127, true, (27309/200000)⟩, ⟨149, true, (180407/1000000)⟩, ⟨359, true, (268543/1000000)⟩, ⟨346, true, (103981/1000000)⟩, ⟨234, true, (136793/1000000)⟩, ⟨138, true, (205873/500000)⟩, ⟨259, true, (331253/1000000)⟩, ⟨247, false, (493979/1000000)⟩, ⟨247, true, (175403/500000)⟩, ⟨16, true, (315021/1000000)⟩, ⟨249, true, (74533/100000)⟩, ⟨679, true, (3637/25000)⟩, ⟨267, true, (82403/500000)⟩, ⟨579, true, (145253/1000000)⟩, ⟨479, true, (276253/1000000)⟩, ⟨139, true, (2437/8000)⟩, ⟨179, true, (949/8000)⟩, ⟨126, false, (56679/100000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨134, false, (804320830621/1000000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 16, 18, 20, 21, 22, 23, 27, 30, 33, 35, 36, 39, 43, 44, 45, 47, 48, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [38, 2, 8, 57, 59, 53, 19], ⟨368, true, (128239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [22, 48, 27, 58, 21, 49, 28], ⟨569, true, (36923/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [39, 30, 57, 24, 20, 12], ⟨237, true, (152141/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [34, 45, 29, 17, 12, 52, 6], ⟨457, true, (36257/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [35, 46, 30, 18, 28, 19, 5], ⟨479, true, (276279/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [36, 47, 31, 19, 25, 49, 3], ⟨579, true, (36317/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [10, 31, 61, 32, 73, 29, 67], ⟨17, true, (64511/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [42, 10, 59, 24, 4, 29, 63], ⟨267, true, (164853/1000000)⟩⟩]
def state76 : List Endpoint := [⟨267, true, (164853/1000000)⟩, ⟨17, true, (64511/500000)⟩, ⟨579, true, (36317/250000)⟩, ⟨479, true, (276279/1000000)⟩, ⟨457, true, (36257/200000)⟩, ⟨237, true, (152141/1000000)⟩, ⟨569, true, (36923/250000)⟩, ⟨368, true, (128239/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [43, 11, 60, 25, 58, 3, 2], ⟨679, true, (14549/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [43, 22, 60, 16, 44, 41], ⟨457, false, (82329/250000)⟩⟩, ⟨.polynomial 55, [57, 1], ⟨249, true, (37267/50000)⟩⟩, ⟨.polynomial 2, [75, 74, 7], ⟨45, true, (73457/200000)⟩⟩, ⟨.polynomial 56, [76, 5, 25], ⟨14, true, (390379/1000000)⟩⟩, ⟨.polynomial 58, [10, 68, 63], ⟨239, true, (338141/1000000)⟩⟩, ⟨.polynomial 59, [71, 26, 17], ⟨245, true, (47037/125000)⟩⟩, ⟨.polynomial 60, [72, 7, 62], ⟨247, true, (350853/1000000)⟩⟩]
def state77 : List Endpoint := [⟨247, true, (350853/1000000)⟩, ⟨245, true, (47037/125000)⟩, ⟨239, true, (338141/1000000)⟩, ⟨14, true, (390379/1000000)⟩, ⟨45, true, (73457/200000)⟩, ⟨249, true, (37267/50000)⟩, ⟨457, false, (82329/250000)⟩, ⟨679, true, (14549/100000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨247, true, (350853/1000000)⟩, ⟨245, true, (47037/125000)⟩, ⟨239, true, (338141/1000000)⟩, ⟨14, true, (390379/1000000)⟩, ⟨45, true, (73457/200000)⟩, ⟨249, true, (37267/50000)⟩, ⟨457, false, (82329/250000)⟩, ⟨267, true, (164853/1000000)⟩, ⟨17, true, (64511/500000)⟩, ⟨479, true, (276279/1000000)⟩, ⟨368, true, (128239/1000000)⟩, ⟨567, true, (135891/1000000)⟩, ⟨146, true, (167599/1000000)⟩, ⟨135, false, (137623/200000)⟩, ⟨248, true, (72139/500000)⟩, ⟨24, true, (91259/200000)⟩, ⟨147, true, (168357/1000000)⟩, ⟨359, true, (268543/1000000)⟩, ⟨234, true, (136793/1000000)⟩, ⟨139, true, (2437/8000)⟩, ⟨179, true, (949/8000)⟩, ⟨126, false, (56679/100000)⟩, ⟨389, false, (302670151963/500000000000)⟩, ⟨345, false, (428261/1000000)⟩, ⟨289, false, (13488/15625)⟩, ⟨249, false, (13488/15625)⟩, ⟨124, false, (13143584493/15625000000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (195679169379/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (571739/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 15, 16, 18, 21, 22, 27, 29, 32, 34, 45, 46, 47, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 61, [25, 0, 40], ⟨479, false, (419379/1000000)⟩⟩, ⟨.polynomial 64, [39, 11, 32], ⟨358, true, (314239/1000000)⟩⟩, ⟨.polynomial 86, [13, 33, 30], ⟨578, true, (321891/1000000)⟩⟩, ⟨.polynomial 81, [21, 43, 5, 3, 28], ⟨237, true, (152171/1000000)⟩⟩, ⟨.polynomial 83, [47, 9, 6, 18, 28], ⟨234, true, (68407/500000)⟩⟩, ⟨.polynomial 69, [48, 22, 7, 3, 27], ⟨235, true, (216789/1000000)⟩⟩, ⟨.polynomial 12, [10, 47, 55, 7, 33], ⟨456, true, (57463/500000)⟩⟩, ⟨.polynomial 14, [2, 19, 48, 46, 33], ⟨346, true, (20797/200000)⟩⟩]
def state78 : List Endpoint := [⟨346, true, (20797/200000)⟩, ⟨456, true, (57463/500000)⟩, ⟨235, true, (216789/1000000)⟩, ⟨234, true, (68407/500000)⟩, ⟨237, true, (152171/1000000)⟩, ⟨578, true, (321891/1000000)⟩, ⟨358, true, (314239/1000000)⟩, ⟨479, false, (419379/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 15, [47, 40, 27, 44, 21], ⟨149, true, (180421/1000000)⟩⟩, ⟨.polynomial 87, [57, 6, 56, 42, 15], ⟨78, true, (169693/1000000)⟩⟩, ⟨.polynomial 72, [10, 30, 50, 26, 9], ⟨127, true, (2134/15625)⟩⟩, ⟨.polynomial 22, [26, 49, 52, 61, 60, 5, 34], ⟨26, true, (135161/500000)⟩⟩, ⟨.polynomial 76, [27, 32, 15, 52, 63, 21, 38], ⟨79, true, (138051/1000000)⟩⟩, ⟨.polynomial 34, [1, 62, 54], ⟨24, true, (228161/500000)⟩⟩, ⟨.polynomial 38, [62, 1, 23], ⟨49, true, (50733/100000)⟩⟩, ⟨.polynomial 88, [23, 5, 44], ⟨18, true, (78343/200000)⟩⟩]
def state79 : List Endpoint := [⟨18, true, (78343/200000)⟩, ⟨49, true, (50733/100000)⟩, ⟨24, true, (228161/500000)⟩, ⟨79, true, (138051/1000000)⟩, ⟨26, true, (135161/500000)⟩, ⟨127, true, (2134/15625)⟩, ⟨78, true, (169693/1000000)⟩, ⟨149, true, (180421/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨18, true, (78343/200000)⟩, ⟨49, true, (50733/100000)⟩, ⟨24, true, (228161/500000)⟩, ⟨26, true, (135161/500000)⟩, ⟨127, true, (2134/15625)⟩, ⟨149, true, (180421/1000000)⟩, ⟨346, true, (20797/200000)⟩, ⟨456, true, (57463/500000)⟩, ⟨237, true, (152171/1000000)⟩, ⟨358, true, (314239/1000000)⟩, ⟨247, true, (350853/1000000)⟩, ⟨249, true, (37267/50000)⟩, ⟨267, true, (164853/1000000)⟩, ⟨126, false, (56679/100000)⟩, ⟨24, false, (120342965623/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 4, 5, 7, 8, 9, 12, 14, 16, 21, 23, 37, 43, 45, 46, 47, 48, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 67] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 40, [8, 24, 21], ⟨239, true, (338171/1000000)⟩⟩, ⟨.polynomial 44, [7, 23, 8], ⟨345, true, (311911/1000000)⟩⟩, ⟨.polynomial 54, [0], ⟨135, false, (688089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [17, 28, 35, 6, 4, 14], ⟨469, true, (19361/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [17, 20, 16, 8, 15, 9, 0], ⟨479, true, (69073/250000)⟩⟩]
def state80 : List Endpoint := [⟨479, true, (69073/250000)⟩, ⟨469, true, (19361/100000)⟩, ⟨135, false, (688089/1000000)⟩, ⟨345, true, (311911/1000000)⟩, ⟨239, true, (338171/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-228161/500000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-78343/200000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-338171/1000000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-37267/50000),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-314239/1000000),[])]
def factor10 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor11 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((688089/1000000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-69073/250000),[])]
def factor23 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-350853/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨24, true, (228161/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((228161/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (78343/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((78343/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨239, true, (338171/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((338171/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (37267/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((37267/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (314239/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((314239/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (688089/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((688089/1000000):ℚ):ℝ) at he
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
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (69073/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((69073/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨247, true, (350853/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((350853/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((12367/50000),(56569/125000)), ((156563/1000000),(410071/1000000)), ((11709/20000),(741987/1000000)), ((11709/20000),(741987/1000000)), ((11709/20000),(741987/1000000)), ((131259/200000),(841349/1000000)), ((673593/1000000),(831663/1000000)), ((5171/12500),(600391/1000000)), ((248797/1000000),(234893/500000)), ((422861/1000000),(125237/200000)), ((55927/62500),1), ((158651/1000000),(2787/8000)), ((156563/1000000),(326077/1000000)), ((882891/1000000),1)]

def box0 : Box := [((104199/500000),(461067/1000000)), ((144323/1000000),(8597/20000)), ((571739/1000000),(768021/1000000)), ((571739/1000000),(768021/1000000)), ((571739/1000000),(768021/1000000)), ((39371/62500),(426391/500000)), ((661491/1000000),(852107/1000000)), ((97081/250000),(633503/1000000)), ((229309/1000000),(527519/1000000)), ((177949/500000),(82343/125000)), ((8817/10000),1), ((14911/100000),(379109/1000000)), ((144323/1000000),(84327/250000)), ((856997/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(104199/500000)⟩, ⟨1,1,true,(144323/1000000)⟩, ⟨2,11,false,(379109/1000000)⟩, ⟨3,0,false,(461067/1000000)⟩, ⟨4,12,true,(144323/1000000)⟩, ⟨5,11,true,(14911/100000)⟩, ⟨6,1,false,(8597/20000)⟩, ⟨7,12,false,(84327/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((104199/500000),(461067/1000000)), ((144323/1000000),(8597/20000)), ((571739/1000000),(377691/500000)), ((71883/125000),(768021/1000000)), ((571739/1000000),(754051/1000000)), ((638193/1000000),(847473/1000000)), ((661491/1000000),(849737/1000000)), ((97081/250000),(633503/1000000)), ((229309/1000000),(527519/1000000)), ((177949/500000),(82343/125000)), ((442989/500000),1), ((14911/100000),(379109/1000000)), ((144323/1000000),(84327/250000)), ((217763/250000),1)]
def cutGroup1 : List Cut := [⟨7,13,true,(217763/250000)⟩, ⟨8,5,true,(638193/1000000)⟩, ⟨9,2,false,(377691/500000)⟩, ⟨9,10,true,(442989/500000)⟩, ⟨10,3,true,(71883/125000)⟩, ⟨11,4,false,(754051/1000000)⟩, ⟨12,5,false,(847473/1000000)⟩, ⟨13,6,false,(849737/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((104199/500000),(461067/1000000)), ((144323/1000000),(8597/20000)), ((571739/1000000),(377691/500000)), ((71883/125000),(768021/1000000)), ((571739/1000000),(754051/1000000)), ((638193/1000000),(847473/1000000)), ((664739/1000000),(843227/1000000)), ((24797/62500),(125209/200000)), ((237323/1000000),(20049/40000)), ((385477/1000000),(82343/125000)), ((442989/500000),1), ((14911/100000),(379109/1000000)), ((144323/1000000),(84327/250000)), ((217763/250000),1)]
def cutGroup2 : List Cut := [⟨14,9,true,(183199/500000)⟩, ⟨15,7,false,(125209/200000)⟩, ⟨16,9,true,(385477/1000000)⟩, ⟨17,7,true,(24797/62500)⟩, ⟨18,8,true,(237323/1000000)⟩, ⟨19,6,true,(664739/1000000)⟩, ⟨20,8,false,(20049/40000)⟩, ⟨21,6,false,(843227/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((104199/500000),(461067/1000000)), ((72761/500000),(8597/20000)), ((71883/125000),(377691/500000)), ((71883/125000),(754051/1000000)), ((71883/125000),(754051/1000000)), ((638193/1000000),(847473/1000000)), ((664739/1000000),(843227/1000000)), ((24797/62500),(125209/200000)), ((237323/1000000),(20049/40000)), ((385477/1000000),(16083/25000)), ((442989/500000),1), ((76097/500000),(379109/1000000)), ((72761/500000),(84327/250000)), ((217763/250000),1)]
def cutGroup3 : List Cut := [⟨22,9,false,(130379/200000)⟩, ⟨23,9,false,(16083/25000)⟩, ⟨24,11,true,(76097/500000)⟩, ⟨25,12,true,(72761/500000)⟩, ⟨26,1,true,(72761/500000)⟩, ⟨27,3,false,(754051/1000000)⟩, ⟨27,4,true,(71883/125000)⟩, ⟨28,2,true,(71883/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((14491/62500),(227879/500000)), ((151067/1000000),(417211/1000000)), ((71883/125000),(377691/500000)), ((71883/125000),(754051/1000000)), ((71883/125000),(754051/1000000)), ((638193/1000000),(847473/1000000)), ((664739/1000000),(843227/1000000)), ((24797/62500),(125209/200000)), ((237323/1000000),(20049/40000)), ((385477/1000000),(16083/25000)), ((442989/500000),1), ((153893/1000000),(90197/250000)), ((151067/1000000),(331209/1000000)), ((217763/250000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(14491/62500)⟩, ⟨1,1,true,(151067/1000000)⟩, ⟨2,11,false,(90197/250000)⟩, ⟨3,0,false,(227879/500000)⟩, ⟨4,12,true,(151067/1000000)⟩, ⟨5,11,true,(153893/1000000)⟩, ⟨6,1,false,(417211/1000000)⟩, ⟨7,12,false,(331209/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((14491/62500),(227879/500000)), ((151067/1000000),(417211/1000000)), ((71883/125000),(374121/500000)), ((580593/1000000),(754051/1000000)), ((71883/125000),(748679/1000000)), ((65101/100000),(844381/1000000)), ((664739/1000000),(843227/1000000)), ((24797/62500),(125209/200000)), ((237323/1000000),(20049/40000)), ((77711/200000),(16083/25000)), ((889303/1000000),1), ((153893/1000000),(90197/250000)), ((151067/1000000),(331209/1000000)), ((219493/250000),1)]
def cutGroup5 : List Cut := [⟨7,13,true,(219493/250000)⟩, ⟨8,5,true,(65101/100000)⟩, ⟨9,2,false,(374121/500000)⟩, ⟨9,10,true,(889303/1000000)⟩, ⟨10,3,true,(580593/1000000)⟩, ⟨11,4,false,(748679/1000000)⟩, ⟨12,5,false,(844381/1000000)⟩, ⟨14,9,true,(77711/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((14491/62500),(227879/500000)), ((151067/1000000),(417211/1000000)), ((71883/125000),(374121/500000)), ((580593/1000000),(754051/1000000)), ((71883/125000),(748679/1000000)), ((65101/100000),(844381/1000000)), ((20877/31250),(167333/200000)), ((101543/250000),(609351/1000000)), ((244067/1000000),(121313/250000)), ((407619/1000000),(79169/125000)), ((889303/1000000),1), ((153893/1000000),(90197/250000)), ((151067/1000000),(331209/1000000)), ((219493/250000),1)]
def cutGroup6 : List Cut := [⟨15,7,false,(609351/1000000)⟩, ⟨16,9,true,(407619/1000000)⟩, ⟨17,7,true,(101543/250000)⟩, ⟨18,8,true,(244067/1000000)⟩, ⟨19,6,true,(20877/31250)⟩, ⟨20,8,false,(121313/250000)⟩, ⟨21,6,false,(167333/200000)⟩, ⟨23,9,false,(79169/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((14491/62500),(227879/500000)), ((75929/500000),(417211/1000000)), ((580593/1000000),(374121/500000)), ((580593/1000000),(374121/500000)), ((580593/1000000),(374121/500000)), ((65101/100000),(844267/1000000)), ((20877/31250),(167333/200000)), ((101543/250000),(609351/1000000)), ((244067/1000000),(121313/250000)), ((407619/1000000),(79169/125000)), ((889303/1000000),1), ((155733/1000000),(90197/250000)), ((75929/500000),(331209/1000000)), ((219493/250000),1)]
def cutGroup7 : List Cut := [⟨29,4,false,(374121/500000)⟩, ⟨24,11,true,(155733/1000000)⟩, ⟨30,5,false,(844267/1000000)⟩, ⟨25,12,true,(75929/500000)⟩, ⟨26,1,true,(75929/500000)⟩, ⟨27,3,false,(374121/500000)⟩, ⟨27,4,true,(580593/1000000)⟩, ⟨28,2,true,(580593/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((12367/50000),(56569/125000)), ((155797/1000000),(410071/1000000)), ((580593/1000000),(374121/500000)), ((580593/1000000),(374121/500000)), ((580593/1000000),(374121/500000)), ((65101/100000),(844267/1000000)), ((20877/31250),(167333/200000)), ((101543/250000),(609351/1000000)), ((244067/1000000),(121313/250000)), ((407619/1000000),(79169/125000)), ((889303/1000000),1), ((9811/62500),(2787/8000)), ((155797/1000000),(326077/1000000)), ((219493/250000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(12367/50000)⟩, ⟨1,1,true,(155797/1000000)⟩, ⟨2,11,false,(2787/8000)⟩, ⟨3,0,false,(56569/125000)⟩, ⟨4,12,true,(155797/1000000)⟩, ⟨5,11,true,(9811/62500)⟩, ⟨6,1,false,(410071/1000000)⟩, ⟨7,12,false,(326077/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((12367/50000),(56569/125000)), ((155797/1000000),(410071/1000000)), ((580593/1000000),(741987/1000000)), ((11709/20000),(374121/500000)), ((580593/1000000),(372193/500000)), ((131259/200000),(210499/250000)), ((20877/31250),(167333/200000)), ((101543/250000),(600391/1000000)), ((244067/1000000),(121313/250000)), ((407619/1000000),(79169/125000)), ((55927/62500),1), ((9811/62500),(2787/8000)), ((155797/1000000),(326077/1000000)), ((882891/1000000),1)]
def cutGroup9 : List Cut := [⟨7,13,true,(882891/1000000)⟩, ⟨8,5,true,(131259/200000)⟩, ⟨9,2,false,(741987/1000000)⟩, ⟨9,10,true,(55927/62500)⟩, ⟨10,3,true,(11709/20000)⟩, ⟨11,4,false,(372193/500000)⟩, ⟨12,5,false,(210499/250000)⟩, ⟨15,7,false,(600391/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((12367/50000),(56569/125000)), ((155797/1000000),(410071/1000000)), ((580593/1000000),(741987/1000000)), ((11709/20000),(374121/500000)), ((580593/1000000),(372193/500000)), ((131259/200000),(210499/250000)), ((673593/1000000),(831663/1000000)), ((5171/12500),(600391/1000000)), ((248797/1000000),(234893/500000)), ((422861/1000000),(125237/200000)), ((55927/62500),1), ((9811/62500),(2787/8000)), ((155797/1000000),(326077/1000000)), ((882891/1000000),1)]
def cutGroup10 : List Cut := [⟨16,9,true,(422861/1000000)⟩, ⟨17,7,true,(5171/12500)⟩, ⟨18,8,true,(248797/1000000)⟩, ⟨19,6,true,(673593/1000000)⟩, ⟨20,8,false,(94623/200000)⟩, ⟨21,6,false,(831663/1000000)⟩, ⟨31,8,false,(234893/500000)⟩, ⟨23,9,false,(125237/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨29,4,false,(741987/1000000)⟩, ⟨24,11,true,(158651/1000000)⟩, ⟨30,5,false,(841349/1000000)⟩, ⟨25,12,true,(156563/1000000)⟩, ⟨26,1,true,(156563/1000000)⟩, ⟨27,3,false,(741987/1000000)⟩, ⟨27,4,true,(11709/20000)⟩, ⟨28,2,true,(11709/20000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS hFPR hHPR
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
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
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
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
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  exact coordinate_bounds p hbox hs hstate80


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (1,8,7) false, Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) true, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) true :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-13199512281/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-90563243927/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-30208305053/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-17295270541/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-31062304789/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-34258634227/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-7543062901/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1341595437/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-133703920011/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2877864189/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-7229/62500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-129574561/1250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-187342667/5000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-123349976179/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-19102118633/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((18665271803/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((11846902117/20000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,8,7) false) := by
    apply Bracket.fact_intro (1,8,7) false
    change sarea (W 1) (W 8) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (1,8,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (4,1,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
          [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((18555803213/31250000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (1,8,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨135, false, (741987/1000000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨348, false, (604554847/2500000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨128, false, (382083755819/500000000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨245, false, (11846902117/20000000000)⟩, ⟨18, false, (594009/1000000)⟩, ⟨58, false, (818466085043/1000000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨14, false, (594009/1000000)⟩, ⟨45, false, (1109427001/2000000000)⟩, ⟨38, false, (7831231507/20000000000)⟩, ⟨35, false, (741987/1000000)⟩, ⟨34, false, (133461801469/200000000000)⟩, ⟨12, false, (243585864639/1000000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (103647785157/1000000000000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (247935064143/1000000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (1302191611/7812500000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (26954287599/250000000000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (259373/1000000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (138228063633/1000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (85912910727/250000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (2053512711/20000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (13199512281/50000000000)⟩, ⟨35, true, (11709/20000)⟩, ⟨26, true, (4816229551/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (4511708069/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((4511708069/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (9380546931/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((9380546931/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (5527373717/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((5527373717/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (8291/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((8291/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (741987/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((741987/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (732778578469/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((732778578469/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (604554847/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((604554847/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (7831775171/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((7831775171/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (8291/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((8291/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (843437/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((843437/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (382083755819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((382083755819/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (843437/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((843437/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (412896293597/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((412896293597/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (11846902117/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((11846902117/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (594009/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((594009/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (818466085043/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((818466085043/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (69972448407/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((69972448407/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (594009/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((594009/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (1109427001/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((1109427001/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (7831231507/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((7831231507/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (741987/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((741987/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (133461801469/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((133461801469/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (243585864639/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((243585864639/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (114248179977/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((114248179977/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,9) false (103647785157/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 9 true
              [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12])] ((-103647785157/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (247935064143/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-247935064143/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (1302191611/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-1302191611/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (2168224829/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-2168224829/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,7,8) false (26954287599/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 8 true
              [(1,[8, 11]), (-1,[2, 11]), (-1,[9, 10]), (1,[2, 9])] ((-26954287599/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (259373/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-259373/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (11709/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-11709/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (138228063633/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-138228063633/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (85912910727/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-85912910727/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (2053512711/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-2053512711/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,6) true (13199512281/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-13199512281/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (11709/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-11709/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (4816229551/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-4816229551/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,5,1,7,9⟩
def clause : Clause := [[(-1,[135, 379]), (1,[357, 139]), (-1,[359, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (-1,[137, 158]), (1,[138, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 2 3 7 9
def clause : Clause := [[(1,[237, 49]), (-1,[379, 24]), (-1,[279, 34]), (-1,[239, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 3 1 7 8
def clause : Clause := [[(-1,[137, 48]), (-1,[178, 34]), (1,[378, 14]), (-1,[138, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(-1,[45, 178]), (1,[457, 18]), (-1,[57, 148]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 2 1 6
def clause : Clause := [[(-1,[12, 679]), (1,[126, 79]), (-1,[16, 279]), (-1,[26, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 4 2 1 7 9
def clause : Clause := [[(1,[127, 49]), (-1,[179, 24]), (-1,[279, 14]), (-1,[129, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 8 2 4 1 7
def clause : Clause := [[(1,[124, 378]), (-1,[147, 238]), (-1,[127, 348]), (-1,[247, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(-1,[246, 479]), (1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,0,2,3,1⟩
def clause : Clause := [[(-1,[24, 134]), (1,[34, 124]), (-1,[14, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 7 0 2 4 1
def clause : Clause := [[(-1,[24, 137]), (1,[124, 37]), (-1,[14, 237]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 8 0 2 4 1
def clause : Clause := [[(-1,[24, 138]), (1,[124, 38]), (-1,[14, 238]), (1,[12, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,2,4,9)
def clause : Clause := [[(-1,[24]), (-1,[49]), (1,[29]), (1,[249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (-1,[136, 467]), (1,[367, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (3,5,1,8)
def clause : Clause := [[(1,[135]), (-1,[138]), (1,[358]), (-1,[158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(-1,[234, 168]), (-1,[348, 126]), (1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (1,[267, 468]), (-1,[268, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.1
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.2
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C74.terms (by simpa [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [74, 70, 57], ⟨24, true, (378649/1000000)⟩⟩, ⟨.polynomial 1, [73, 71, 50], ⟨34, true, (44999/100000)⟩⟩, ⟨.polynomial 2, [71, 69, 40], ⟨45, true, (8817/25000)⟩⟩, ⟨.polynomial 3, [15, 60, 39], ⟨126, false, (639793/1000000)⟩⟩, ⟨.polynomial 4, [47, 45, 30], ⟨138, true, (293817/1000000)⟩⟩, ⟨.polynomial 5, [37, 35, 32], ⟨158, true, (86787/200000)⟩⟩, ⟨.polynomial 6, [4, 73, 79, 75, 24], ⟨37, true, (34719/200000)⟩⟩, ⟨.polynomial 7, [83, 65, 82, 69, 30], ⟨123, true, (129701/1000000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (129701/1000000)⟩, ⟨37, true, (34719/200000)⟩, ⟨158, true, (86787/200000)⟩, ⟨138, true, (293817/1000000)⟩, ⟨126, false, (639793/1000000)⟩, ⟨45, true, (8817/25000)⟩, ⟨34, true, (44999/100000)⟩, ⟨24, true, (378649/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [7, 60, 83, 63, 20], ⟨29, true, (141539/1000000)⟩⟩, ⟨.polynomial 9, [67, 60, 65, 61, 20], ⟨127, true, (61123/500000)⟩⟩, ⟨.polynomial 10, [86, 55, 83, 71, 29], ⟨235, true, (41063/200000)⟩⟩, ⟨.polynomial 11, [3, 59, 72, 61, 13], ⟨234, true, (13859/100000)⟩⟩, ⟨.polynomial 12, [62, 58, 61, 59, 20], ⟨136, true, (287031/1000000)⟩⟩, ⟨.polynomial 13, [60, 53, 57, 56, 14], ⟨357, true, (167513/1000000)⟩⟩, ⟨.polynomial 14, [11, 71, 84, 73, 37], ⟨456, true, (22673/200000)⟩⟩, ⟨.polynomial 15, [86, 72, 85, 73, 38], ⟨146, true, (158407/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (158407/1000000)⟩, ⟨456, true, (22673/200000)⟩, ⟨357, true, (167513/1000000)⟩, ⟨136, true, (287031/1000000)⟩, ⟨234, true, (13859/100000)⟩, ⟨235, true, (41063/200000)⟩, ⟨127, true, (61123/500000)⟩, ⟨29, true, (141539/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [4, 0, 73, 66, 28], ⟨346, true, (52371/500000)⟩⟩, ⟨.polynomial 17, [67, 48, 59, 56, 21], ⟨149, true, (84257/500000)⟩⟩, ⟨.polynomial 18, [68, 44, 61, 53, 20], ⟨147, true, (16371/100000)⟩⟩, ⟨.polynomial 19, [66, 45, 62, 13, 21], ⟨157, true, (34303/200000)⟩⟩, ⟨.polynomial 20, [15, 51, 62, 14, 24], ⟨189, true, (199993/1000000)⟩⟩, ⟨.polynomial 21, [61, 20, 72, 19, 81, 90, 37], ⟨237, true, (29443/200000)⟩⟩, ⟨.polynomial 22, [9, 91, 50, 20, 65, 92, 39], ⟨367, true, (2599/20000)⟩⟩, ⟨.polynomial 23, [66, 91, 49, 21, 18, 92, 40], ⟨378, true, (80067/500000)⟩⟩]
def state2 : List Endpoint := [⟨378, true, (80067/500000)⟩, ⟨367, true, (2599/20000)⟩, ⟨237, true, (29443/200000)⟩, ⟨189, true, (199993/1000000)⟩, ⟨157, true, (34303/200000)⟩, ⟨147, true, (16371/100000)⟩, ⟨149, true, (84257/500000)⟩, ⟨346, true, (52371/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [23, 70, 81, 97, 94, 13, 32], ⟨26, true, (52469/200000)⟩⟩, ⟨.polynomial 25, [83, 71, 9, 14, 82, 72, 33], ⟨126, true, (73097/200000)⟩⟩, ⟨.polynomial 26, [83, 12, 60, 15, 82, 72, 34], ⟨267, true, (14623/100000)⟩⟩, ⟨.polynomial 27, [15, 56, 82, 73, 87, 12, 32], ⟨256, true, (37711/250000)⟩⟩, ⟨.polynomial 28, [25, 54, 95, 63, 97, 22, 42], ⟨457, true, (41709/250000)⟩⟩, ⟨.polynomial 29, [85, 8, 80, 64, 84, 55, 39], ⟨479, true, (191433/1000000)⟩⟩, ⟨.polynomial 30, [84, 9, 81, 24, 83, 56, 40], ⟨579, true, (1736/15625)⟩⟩, ⟨.polynomial 31, [13, 4, 83, 65, 86, 59, 43], ⟨679, true, (30891/250000)⟩⟩]
def state3 : List Endpoint := [⟨679, true, (30891/250000)⟩, ⟨579, true, (1736/15625)⟩, ⟨479, true, (191433/1000000)⟩, ⟨457, true, (41709/250000)⟩, ⟨256, true, (37711/250000)⟩, ⟨267, true, (14623/100000)⟩, ⟨126, true, (73097/200000)⟩, ⟨26, true, (52469/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [107, 0, 98, 83, 7, 57, 28], ⟨79, true, (1933/20000)⟩⟩, ⟨.polynomial 33, [8, 103, 90], ⟨24, true, (89669/200000)⟩⟩, ⟨.polynomial 34, [103, 101, 5], ⟨45, true, (88209/250000)⟩⟩, ⟨.polynomial 35, [104, 100, 16], ⟨14, true, (34971/100000)⟩⟩, ⟨.polynomial 36, [105, 3, 6], ⟨49, true, (381083/1000000)⟩⟩, ⟨.polynomial 37, [15, 88, 77], ⟨239, true, (66643/200000)⟩⟩, ⟨.polynomial 38, [95, 10, 23], ⟨245, true, (357209/1000000)⟩⟩, ⟨.polynomial 39, [96, 12, 73], ⟨247, true, (33223/100000)⟩⟩]
def state4 : List Endpoint := [⟨247, true, (33223/100000)⟩, ⟨245, true, (357209/1000000)⟩, ⟨239, true, (66643/200000)⟩, ⟨49, true, (381083/1000000)⟩, ⟨14, true, (34971/100000)⟩, ⟨45, true, (88209/250000)⟩, ⟨24, true, (89669/200000)⟩, ⟨79, true, (1933/20000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨247, true, (33223/100000)⟩, ⟨245, true, (357209/1000000)⟩, ⟨239, true, (66643/200000)⟩, ⟨49, true, (381083/1000000)⟩, ⟨14, true, (34971/100000)⟩, ⟨45, true, (88209/250000)⟩, ⟨24, true, (89669/200000)⟩, ⟨679, true, (30891/250000)⟩, ⟨579, true, (1736/15625)⟩, ⟨457, true, (41709/250000)⟩, ⟨256, true, (37711/250000)⟩, ⟨267, true, (14623/100000)⟩, ⟨126, true, (73097/200000)⟩, ⟨26, true, (52469/200000)⟩, ⟨378, true, (80067/500000)⟩, ⟨367, true, (2599/20000)⟩, ⟨237, true, (29443/200000)⟩, ⟨157, true, (34303/200000)⟩, ⟨147, true, (16371/100000)⟩, ⟨149, true, (84257/500000)⟩, ⟨346, true, (52371/500000)⟩, ⟨146, true, (158407/1000000)⟩, ⟨456, true, (22673/200000)⟩, ⟨234, true, (13859/100000)⟩, ⟨127, true, (61123/500000)⟩, ⟨29, true, (141539/1000000)⟩, ⟨37, true, (34719/200000)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨348, false, (604554847/2500000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨245, false, (11846902117/20000000000)⟩, ⟨58, false, (818466085043/1000000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨14, false, (594009/1000000)⟩, ⟨45, false, (1109427001/2000000000)⟩, ⟨35, false, (741987/1000000)⟩, ⟨34, false, (133461801469/200000000000)⟩, ⟨12, false, (243585864639/1000000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (259373/1000000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (138228063633/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (13199512281/50000000000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 28, 30, 31, 33, 40, 41, 42, 43, 45, 46, 47, 48, 49, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 73, 74, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 97, 98, 101, 103, 104, 105, 106, 107, 109, 110, 112, 113, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [68, 66, 8], ⟨259, true, (18569/62500)⟩⟩, ⟨.polynomial 41, [21, 63, 23], ⟨345, true, (311107/1000000)⟩⟩, ⟨.polynomial 42, [22, 17, 56], ⟨347, true, (81923/250000)⟩⟩, ⟨.polynomial 43, [62, 18, 53], ⟨136, true, (6319/20000)⟩⟩, ⟨.polynomial 44, [63, 18, 52], ⟨138, true, (173067/500000)⟩⟩, ⟨.polynomial 45, [26, 58, 54], ⟨148, true, (344407/1000000)⟩⟩, ⟨.polynomial 46, [8, 34], ⟨123, true, (180441/1000000)⟩⟩, ⟨.polynomial 47, [4, 41], ⟨357, true, (194901/1000000)⟩⟩]
def state5 : List Endpoint := [⟨357, true, (194901/1000000)⟩, ⟨123, true, (180441/1000000)⟩, ⟨148, true, (344407/1000000)⟩, ⟨138, true, (173067/500000)⟩, ⟨136, true, (6319/20000)⟩, ⟨347, true, (81923/250000)⟩, ⟨345, true, (311107/1000000)⟩, ⟨259, true, (18569/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [73], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 49, [7], ⟨135, false, (688893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [56, 80, 89, 23, 55, 51], ⟨16, false, (440253/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [57, 81, 90, 24, 93, 48], ⟨126, false, (541769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [58, 82, 91, 25, 37, 48], ⟨269, false, (272883/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [59, 83, 92, 26, 18, 14], ⟨456, true, (115597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [60, 84, 93, 27, 18, 85], ⟨146, true, (169919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [61, 85, 94, 28, 18, 84], ⟨469, true, (175027/1000000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (175027/1000000)⟩, ⟨146, true, (169919/1000000)⟩, ⟨456, true, (115597/1000000)⟩, ⟨269, false, (272883/500000)⟩, ⟨126, false, (541769/1000000)⟩, ⟨16, false, (440253/1000000)⟩, ⟨135, false, (688893/1000000)⟩, ⟨145, false, (153/500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 8, 93, 42, 90, 74, 68], ⟨179, true, (116313/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [59, 26, 94, 95, 63, 55], ⟨247, false, (486689/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, true⟩, [60, 27, 95, 96, 62, 52], ⟨347, false, (16033/31250)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [8, 69, 92, 94, 24, 75, 5], ⟨457, true, (93547/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [9, 70, 93, 95, 23, 39, 4], ⟨479, true, (214793/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [59, 7, 31, 91, 93, 85, 82], ⟨368, true, (61101/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [59, 7, 34, 92, 45, 87], ⟨346, true, (53337/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 41, 47, 23, 95, 87, 18], ⟨378, true, (194839/1000000)⟩⟩]
def state7 : List Endpoint := [⟨378, true, (194839/1000000)⟩, ⟨346, true, (53337/500000)⟩, ⟨368, true, (61101/500000)⟩, ⟨479, true, (214793/1000000)⟩, ⟨457, true, (93547/500000)⟩, ⟨347, false, (16033/31250)⟩, ⟨247, false, (486689/1000000)⟩, ⟨179, true, (116313/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [61, 42, 48, 24, 23, 79, 76], ⟨579, true, (66731/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [7, 79, 36, 95, 24, 80, 0], ⟨569, true, (139733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [62, 5, 92, 26, 97, 93], ⟨127, true, (13097/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [15, 77, 38, 0, 96, 46, 11], ⟨479, true, (260293/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 78, 39, 1, 27, 80, 2], ⟨579, true, (139333/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [16, 36, 95, 40, 111, 105, 103], ⟨17, true, (62347/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [64, 16, 92, 7, 46, 30, 98], ⟨267, true, (80893/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 1,9, true⟩, [65, 17, 93, 8, 89, 50, 83], ⟨169, true, (80903/500000)⟩⟩]
def state8 : List Endpoint := [⟨169, true, (80903/500000)⟩, ⟨267, true, (80893/500000)⟩, ⟨17, true, (62347/500000)⟩, ⟨579, true, (139333/1000000)⟩, ⟨479, true, (260293/1000000)⟩, ⟨127, true, (13097/100000)⟩, ⟨569, true, (139733/1000000)⟩, ⟨579, true, (66731/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨169, true, (80903/500000)⟩, ⟨267, true, (80893/500000)⟩, ⟨17, true, (62347/500000)⟩, ⟨579, true, (139333/1000000)⟩, ⟨479, true, (260293/1000000)⟩, ⟨569, true, (139733/1000000)⟩, ⟨378, true, (194839/1000000)⟩, ⟨346, true, (53337/500000)⟩, ⟨368, true, (61101/500000)⟩, ⟨457, true, (93547/500000)⟩, ⟨347, false, (16033/31250)⟩, ⟨179, true, (116313/1000000)⟩, ⟨456, true, (115597/1000000)⟩, ⟨269, false, (272883/500000)⟩, ⟨126, false, (541769/1000000)⟩, ⟨135, false, (688893/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨357, true, (194901/1000000)⟩, ⟨123, true, (180441/1000000)⟩, ⟨148, true, (344407/1000000)⟩, ⟨136, true, (6319/20000)⟩, ⟨239, true, (66643/200000)⟩, ⟨24, true, (89669/200000)⟩, ⟨256, true, (37711/250000)⟩, ⟨367, true, (2599/20000)⟩, ⟨157, true, (34303/200000)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨348, false, (604554847/2500000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨245, false, (11846902117/20000000000)⟩, ⟨58, false, (818466085043/1000000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨14, false, (594009/1000000)⟩, ⟨45, false, (1109427001/2000000000)⟩, ⟨35, false, (741987/1000000)⟩, ⟨12, false, (243585864639/1000000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (259373/1000000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (138228063633/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (13199512281/50000000000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 13, 15, 18, 19, 20, 22, 23, 24, 25, 26, 28, 34, 38, 42, 47, 49, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 109, 110, 111, 112, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [33, 12, 58, 7, 55, 4, 3], ⟨679, true, (142453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [11, 53, 25, 8, 60, 55, 26], ⟨156, true, (258023/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,4, true⟩, [30, 48, 8, 58, 34, 62], ⟨347, false, (251993/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [31, 49, 9, 59, 64, 22], ⟨147, true, (34943/200000)⟩⟩, ⟨.polynomial 50, [56, 3], ⟨249, true, (742303/1000000)⟩⟩, ⟨.polynomial 1, [78, 77, 12], ⟨34, true, (28979/62500)⟩⟩, ⟨.polynomial 2, [77, 76, 15], ⟨45, true, (186547/500000)⟩⟩, ⟨.polynomial 51, [78, 9, 3], ⟨14, true, (392409/1000000)⟩⟩]
def state9 : List Endpoint := [⟨14, true, (392409/1000000)⟩, ⟨45, true, (186547/500000)⟩, ⟨34, true, (28979/62500)⟩, ⟨249, true, (742303/1000000)⟩, ⟨147, true, (34943/200000)⟩, ⟨347, false, (251993/500000)⟩, ⟨156, true, (258023/1000000)⟩, ⟨679, true, (142453/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [10, 76, 56], ⟨16, true, (155347/500000)⟩⟩, ⟨.polynomial 53, [74, 32, 21], ⟨245, true, (359441/1000000)⟩⟩, ⟨.polynomial 54, [75, 11, 62], ⟨247, true, (173893/500000)⟩⟩, ⟨.polynomial 55, [75, 73, 14], ⟨259, true, (325333/1000000)⟩⟩, ⟨.polynomial 56, [19, 70, 24], ⟨345, true, (315271/1000000)⟩⟩, ⟨.polynomial 57, [71, 21, 62], ⟨358, true, (154101/500000)⟩⟩, ⟨.polynomial 4, [70, 20, 60], ⟨138, true, (380839/1000000)⟩⟩, ⟨.polynomial 58, [71, 70, 26], ⟨139, true, (302313/1000000)⟩⟩]
def state10 : List Endpoint := [⟨139, true, (302313/1000000)⟩, ⟨138, true, (380839/1000000)⟩, ⟨358, true, (154101/500000)⟩, ⟨345, true, (315271/1000000)⟩, ⟨259, true, (325333/1000000)⟩, ⟨247, true, (173893/500000)⟩, ⟨245, true, (359441/1000000)⟩, ⟨16, true, (155347/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [14, 65, 63], ⟨158, true, (444023/1000000)⟩⟩, ⟨.polynomial 6, [11, 87, 91, 88, 58], ⟨37, true, (10993/62500)⟩⟩, ⟨.polynomial 8, [40, 81, 93, 13, 54], ⟨29, true, (31729/200000)⟩⟩, ⟨.polynomial 11, [37, 79, 86, 80, 47], ⟨234, true, (147127/1000000)⟩⟩, ⟨.polynomial 59, [87, 77, 41, 6, 46], ⟨235, true, (224871/1000000)⟩⟩, ⟨.polynomial 14, [14, 86, 93, 11, 65], ⟨456, true, (119259/1000000)⟩⟩, ⟨.polynomial 15, [14, 87, 94, 88, 66], ⟨146, true, (176871/1000000)⟩⟩, ⟨.polynomial 16, [3, 0, 88, 84, 59], ⟨346, true, (109669/1000000)⟩⟩]
def state11 : List Endpoint := [⟨346, true, (109669/1000000)⟩, ⟨146, true, (176871/1000000)⟩, ⟨456, true, (119259/1000000)⟩, ⟨235, true, (224871/1000000)⟩, ⟨234, true, (147127/1000000)⟩, ⟨29, true, (31729/200000)⟩, ⟨37, true, (10993/62500)⟩, ⟨158, true, (444023/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [11, 74, 83, 77, 40], ⟨359, true, (68437/250000)⟩⟩, ⟨.polynomial 17, [86, 75, 9, 79, 40], ⟨149, true, (188839/1000000)⟩⟩, ⟨.polynomial 19, [85, 72, 82, 9, 54], ⟨157, true, (43303/250000)⟩⟩, ⟨.polynomial 61, [8, 1, 96, 22, 66], ⟨129, true, (141473/1000000)⟩⟩, ⟨.polynomial 21, [83, 50, 90, 22, 49, 99, 67], ⟨237, true, (82751/500000)⟩⟩, ⟨.polynomial 62, [40, 51, 91, 21, 1, 100, 68], ⟨127, true, (36371/250000)⟩⟩, ⟨.polynomial 22, [50, 101, 78, 24, 86, 102, 70], ⟨367, true, (136619/1000000)⟩⟩, ⟨.polynomial 63, [8, 93, 79, 26, 83, 3, 44], ⟨147, true, (180737/1000000)⟩⟩]
def state12 : List Endpoint := [⟨147, true, (180737/1000000)⟩, ⟨367, true, (136619/1000000)⟩, ⟨127, true, (36371/250000)⟩, ⟨237, true, (82751/500000)⟩, ⟨129, true, (141473/1000000)⟩, ⟨157, true, (43303/250000)⟩, ⟨149, true, (188839/1000000)⟩, ⟨359, true, (68437/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [54, 90, 97, 106, 104, 11, 65], ⟨26, true, (4412/15625)⟩⟩, ⟨.polynomial 26, [98, 50, 85, 12, 22, 91, 66], ⟨267, true, (172193/1000000)⟩⟩, ⟨.polynomial 64, [2, 101, 4, 94, 23, 19, 70], ⟨378, true, (19713/100000)⟩⟩, ⟨.polynomial 27, [15, 40, 30, 93, 56, 13, 65], ⟨256, true, (88247/500000)⟩⟩, ⟨.polynomial 65, [25, 36, 98, 13, 31, 84, 50], ⟨479, true, (52331/200000)⟩⟩, ⟨.polynomial 32, [112, 36, 28, 99, 4, 48, 51], ⟨79, true, (138409/1000000)⟩⟩, ⟨.polynomial 33, [5, 110, 103], ⟨24, true, (29273/62500)⟩⟩, ⟨.polynomial 35, [110, 41, 7], ⟨14, true, (398431/1000000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (398431/1000000)⟩, ⟨24, true, (29273/62500)⟩, ⟨79, true, (138409/1000000)⟩, ⟨479, true, (52331/200000)⟩, ⟨256, true, (88247/500000)⟩, ⟨378, true, (19713/100000)⟩, ⟨267, true, (172193/1000000)⟩, ⟨26, true, (4412/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨14, true, (398431/1000000)⟩, ⟨24, true, (29273/62500)⟩, ⟨79, true, (138409/1000000)⟩, ⟨479, true, (52331/200000)⟩, ⟨256, true, (88247/500000)⟩, ⟨378, true, (19713/100000)⟩, ⟨267, true, (172193/1000000)⟩, ⟨26, true, (4412/15625)⟩, ⟨147, true, (180737/1000000)⟩, ⟨367, true, (136619/1000000)⟩, ⟨127, true, (36371/250000)⟩, ⟨237, true, (82751/500000)⟩, ⟨129, true, (141473/1000000)⟩, ⟨157, true, (43303/250000)⟩, ⟨149, true, (188839/1000000)⟩, ⟨359, true, (68437/250000)⟩, ⟨346, true, (109669/1000000)⟩, ⟨456, true, (119259/1000000)⟩, ⟨234, true, (147127/1000000)⟩, ⟨29, true, (31729/200000)⟩, ⟨37, true, (10993/62500)⟩, ⟨139, true, (302313/1000000)⟩, ⟨358, true, (154101/500000)⟩, ⟨259, true, (325333/1000000)⟩, ⟨16, true, (155347/500000)⟩, ⟨45, true, (186547/500000)⟩, ⟨249, true, (742303/1000000)⟩, ⟨347, false, (251993/500000)⟩, ⟨679, true, (142453/1000000)⟩, ⟨457, true, (93547/500000)⟩, ⟨126, false, (541769/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨348, false, (604554847/2500000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨245, false, (11846902117/20000000000)⟩, ⟨58, false, (818466085043/1000000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨14, false, (594009/1000000)⟩, ⟨45, false, (1109427001/2000000000)⟩, ⟨35, false, (741987/1000000)⟩, ⟨12, false, (243585864639/1000000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (13199512281/50000000000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 26, 28, 31, 33, 35, 37, 39, 49, 54, 56, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [75, 2, 3], ⟨49, true, (61633/125000)⟩⟩, ⟨.polynomial 37, [12, 68, 62], ⟨239, true, (175751/500000)⟩⟩, ⟨.polynomial 38, [71, 6, 19], ⟨245, true, (388753/1000000)⟩⟩, ⟨.polynomial 39, [72, 9, 61], ⟨247, true, (358193/1000000)⟩⟩, ⟨.polynomial 66, [14, 10, 58], ⟨126, true, (410677/1000000)⟩⟩, ⟨.polynomial 41, [21, 68, 22], ⟨345, true, (40241/125000)⟩⟩, ⟨.polynomial 42, [22, 15, 64], ⟨347, true, (42411/125000)⟩⟩, ⟨.polynomial 43, [69, 16, 61], ⟨136, true, (322619/1000000)⟩⟩]
def state14 : List Endpoint := [⟨136, true, (322619/1000000)⟩, ⟨347, true, (42411/125000)⟩, ⟨345, true, (40241/125000)⟩, ⟨126, true, (410677/1000000)⟩, ⟨247, true, (358193/1000000)⟩, ⟨245, true, (388753/1000000)⟩, ⟨239, true, (175751/500000)⟩, ⟨49, true, (61633/125000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [70, 13, 60], ⟨138, true, (38313/100000)⟩⟩, ⟨.polynomial 46, [7, 42], ⟨123, true, (23793/125000)⟩⟩, ⟨.polynomial 47, [3, 49], ⟨357, true, (100899/500000)⟩⟩, ⟨.polynomial 49, [5], ⟨135, false, (84759/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [62, 81, 88, 19, 31, 53], ⟨269, false, (542981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [63, 82, 89, 20, 38, 10], ⟨456, true, (124031/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [64, 83, 90, 21, 14, 84], ⟨146, true, (177851/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [65, 84, 91, 22, 14, 41], ⟨469, true, (100561/500000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (100561/500000)⟩, ⟨146, true, (177851/1000000)⟩, ⟨456, true, (124031/1000000)⟩, ⟨269, false, (542981/1000000)⟩, ⟨135, false, (84759/125000)⟩, ⟨357, true, (100899/500000)⟩, ⟨123, true, (23793/125000)⟩, ⟨138, true, (38313/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 5, 90, 36, 89, 37, 72], ⟨179, true, (23847/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [64, 46, 91, 92, 67, 60], ⟨247, false, (242959/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [61, 4, 22, 87, 89, 83, 40], ⟨368, true, (126787/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [61, 4, 14, 88, 37, 85], ⟨346, true, (27461/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 28, 30, 16, 91, 85, 11], ⟨378, true, (43769/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 29, 31, 17, 44, 80, 77], ⟨579, true, (143849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [4, 80, 28, 91, 45, 81, 0], ⟨569, true, (73599/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [53, 77, 29, 33, 20, 83, 9], ⟨457, true, (39793/200000)⟩⟩]
def state16 : List Endpoint := [⟨457, true, (39793/200000)⟩, ⟨569, true, (73599/500000)⟩, ⟨579, true, (143849/1000000)⟩, ⟨378, true, (43769/200000)⟩, ⟨346, true, (27461/250000)⟩, ⟨368, true, (126787/1000000)⟩, ⟨247, false, (242959/500000)⟩, ⟨179, true, (23847/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [54, 78, 30, 34, 50, 38, 8], ⟨479, true, (35893/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [55, 79, 31, 35, 48, 81, 2], ⟨579, true, (36859/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [13, 54, 93, 32, 105, 50, 99], ⟨17, true, (26057/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [66, 13, 90, 7, 38, 23, 95], ⟨267, true, (34837/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [67, 14, 91, 8, 89, 3, 2], ⟨679, true, (75489/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [56, 87, 38, 9, 93, 89, 42], ⟨156, true, (261103/1000000)⟩⟩, ⟨.polynomial 50, [88, 1], ⟨249, true, (187707/250000)⟩⟩, ⟨.polynomial 1, [108, 107, 11], ⟨34, true, (233417/500000)⟩⟩]
def state17 : List Endpoint := [⟨34, true, (233417/500000)⟩, ⟨249, true, (187707/250000)⟩, ⟨156, true, (261103/1000000)⟩, ⟨679, true, (75489/500000)⟩, ⟨267, true, (34837/200000)⟩, ⟨17, true, (26057/200000)⟩, ⟨579, true, (36859/250000)⟩, ⟨479, true, (35893/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨34, true, (233417/500000)⟩, ⟨249, true, (187707/250000)⟩, ⟨156, true, (261103/1000000)⟩, ⟨679, true, (75489/500000)⟩, ⟨267, true, (34837/200000)⟩, ⟨17, true, (26057/200000)⟩, ⟨579, true, (36859/250000)⟩, ⟨479, true, (35893/125000)⟩, ⟨457, true, (39793/200000)⟩, ⟨569, true, (73599/500000)⟩, ⟨378, true, (43769/200000)⟩, ⟨346, true, (27461/250000)⟩, ⟨368, true, (126787/1000000)⟩, ⟨179, true, (23847/200000)⟩, ⟨456, true, (124031/1000000)⟩, ⟨269, false, (542981/1000000)⟩, ⟨135, false, (84759/125000)⟩, ⟨357, true, (100899/500000)⟩, ⟨123, true, (23793/125000)⟩, ⟨136, true, (322619/1000000)⟩, ⟨239, true, (175751/500000)⟩, ⟨24, true, (29273/62500)⟩, ⟨256, true, (88247/500000)⟩, ⟨147, true, (180737/1000000)⟩, ⟨129, true, (141473/1000000)⟩, ⟨359, true, (68437/250000)⟩, ⟨347, false, (251993/500000)⟩, ⟨126, false, (541769/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨348, false, (604554847/2500000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨58, false, (818466085043/1000000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨14, false, (594009/1000000)⟩, ⟨45, false, (1109427001/2000000000)⟩, ⟨35, false, (741987/1000000)⟩, ⟨12, false, (243585864639/1000000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 18, 19, 20, 21, 22, 24, 30, 33, 36, 40, 44, 47, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 2, [71, 70, 8], ⟨45, true, (76993/200000)⟩⟩, ⟨.polynomial 51, [72, 6, 24], ⟨14, true, (202011/500000)⟩⟩, ⟨.polynomial 52, [7, 70, 52], ⟨16, true, (63257/200000)⟩⟩, ⟨.polynomial 53, [68, 25, 17], ⟨245, true, (15741/40000)⟩⟩, ⟨.polynomial 54, [69, 8, 58], ⟨247, true, (72037/200000)⟩⟩, ⟨.polynomial 67, [43, 68, 12], ⟨247, false, (463293/1000000)⟩⟩, ⟨.polynomial 67, [44, 1, 69], ⟨479, false, (97563/250000)⟩⟩, ⟨.polynomial 55, [71, 70, 13], ⟨259, true, (83359/250000)⟩⟩]
def state18 : List Endpoint := [⟨259, true, (83359/250000)⟩, ⟨479, false, (97563/250000)⟩, ⟨247, false, (463293/1000000)⟩, ⟨247, true, (72037/200000)⟩, ⟨245, true, (15741/40000)⟩, ⟨16, true, (63257/200000)⟩, ⟨14, true, (202011/500000)⟩, ⟨45, true, (76993/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [19, 67, 22], ⟨345, true, (523/1600)⟩⟩, ⟨.polynomial 57, [68, 21, 60], ⟨358, true, (312787/1000000)⟩⟩, ⟨.polynomial 4, [68, 20, 58], ⟨138, true, (80969/200000)⟩⟩, ⟨.polynomial 58, [69, 68, 24], ⟨139, true, (61047/200000)⟩⟩, ⟨.polynomial 5, [14, 63, 61], ⟨158, true, (447103/1000000)⟩⟩, ⟨.polynomial 6, [13, 83, 86, 84, 56], ⟨37, true, (176419/1000000)⟩⟩, ⟨.polynomial 8, [35, 38, 88, 15, 53], ⟨29, true, (164797/1000000)⟩⟩, ⟨.polynomial 11, [33, 76, 82, 77, 46], ⟨234, true, (148793/1000000)⟩⟩]
def state19 : List Endpoint := [⟨234, true, (148793/1000000)⟩, ⟨29, true, (164797/1000000)⟩, ⟨37, true, (176419/1000000)⟩, ⟨158, true, (447103/1000000)⟩, ⟨139, true, (61047/200000)⟩, ⟨138, true, (80969/200000)⟩, ⟨358, true, (312787/1000000)⟩, ⟨345, true, (523/1600)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 59, [83, 41, 36, 6, 45], ⟨235, true, (240093/1000000)⟩⟩, ⟨.polynomial 14, [16, 82, 89, 13, 63], ⟨456, true, (6337/50000)⟩⟩, ⟨.polynomial 15, [16, 83, 90, 84, 64], ⟨146, true, (178761/1000000)⟩⟩, ⟨.polynomial 16, [3, 0, 84, 81, 58], ⟨346, true, (110367/1000000)⟩⟩, ⟨.polynomial 68, [85, 27, 21, 74, 14], ⟨469, true, (208359/1000000)⟩⟩, ⟨.polynomial 60, [12, 73, 81, 76, 49], ⟨359, true, (11091/40000)⟩⟩, ⟨.polynomial 17, [84, 74, 10, 78, 38], ⟨149, true, (192787/1000000)⟩⟩, ⟨.polynomial 19, [83, 71, 81, 10, 54], ⟨157, true, (17373/100000)⟩⟩]
def state20 : List Endpoint := [⟨157, true, (17373/100000)⟩, ⟨149, true, (192787/1000000)⟩, ⟨359, true, (11091/40000)⟩, ⟨469, true, (208359/1000000)⟩, ⟨346, true, (110367/1000000)⟩, ⟨146, true, (178761/1000000)⟩, ⟨456, true, (6337/50000)⟩, ⟨235, true, (240093/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 69, [19, 37, 87, 47, 17], ⟨127, true, (153119/1000000)⟩⟩, ⟨.polynomial 61, [10, 2, 94, 26, 66], ⟨129, true, (36299/250000)⟩⟩, ⟨.polynomial 21, [83, 47, 89, 26, 46, 97, 67], ⟨237, true, (34203/200000)⟩⟩, ⟨.polynomial 22, [46, 98, 77, 27, 85, 99, 69], ⟨367, true, (138159/1000000)⟩⟩, ⟨.polynomial 63, [9, 91, 78, 29, 82, 2, 43], ⟨147, true, (36817/200000)⟩⟩, ⟨.polynomial 24, [50, 88, 94, 102, 101, 12, 65], ⟨26, true, (11611/40000)⟩⟩, ⟨.polynomial 26, [95, 47, 84, 13, 25, 89, 66], ⟨267, true, (179937/1000000)⟩⟩, ⟨.polynomial 27, [15, 40, 32, 90, 51, 13, 64], ⟨256, true, (92987/500000)⟩⟩]
def state21 : List Endpoint := [⟨256, true, (92987/500000)⟩, ⟨267, true, (179937/1000000)⟩, ⟨26, true, (11611/40000)⟩, ⟨147, true, (36817/200000)⟩, ⟨367, true, (138159/1000000)⟩, ⟨237, true, (34203/200000)⟩, ⟨129, true, (36299/250000)⟩, ⟨127, true, (153119/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 70, [23, 82, 88, 4, 92, 86, 67], ⟨567, true, (29317/200000)⟩⟩, ⟨.polynomial 33, [3, 105, 98], ⟨24, true, (19051/40000)⟩⟩, ⟨.polynomial 35, [105, 39, 5], ⟨14, true, (40737/100000)⟩⟩, ⟨.polynomial 37, [8, 98, 92], ⟨239, true, (71403/200000)⟩⟩, ⟨.polynomial 38, [101, 4, 18], ⟨245, true, (202857/500000)⟩⟩, ⟨.polynomial 71, [32, 12, 8], ⟨124, true, (697389/1000000)⟩⟩, ⟨.polynomial 39, [103, 7, 92], ⟨247, true, (365937/1000000)⟩⟩, ⟨.polynomial 72, [0, 77, 102], ⟨479, false, (769/2000)⟩⟩]
def state22 : List Endpoint := [⟨479, false, (769/2000)⟩, ⟨247, true, (365937/1000000)⟩, ⟨124, true, (697389/1000000)⟩, ⟨245, true, (202857/500000)⟩, ⟨239, true, (71403/200000)⟩, ⟨14, true, (40737/100000)⟩, ⟨24, true, (19051/40000)⟩, ⟨567, true, (29317/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨479, false, (769/2000)⟩, ⟨247, true, (365937/1000000)⟩, ⟨124, true, (697389/1000000)⟩, ⟨245, true, (202857/500000)⟩, ⟨239, true, (71403/200000)⟩, ⟨14, true, (40737/100000)⟩, ⟨24, true, (19051/40000)⟩, ⟨567, true, (29317/200000)⟩, ⟨256, true, (92987/500000)⟩, ⟨267, true, (179937/1000000)⟩, ⟨26, true, (11611/40000)⟩, ⟨147, true, (36817/200000)⟩, ⟨367, true, (138159/1000000)⟩, ⟨129, true, (36299/250000)⟩, ⟨127, true, (153119/1000000)⟩, ⟨157, true, (17373/100000)⟩, ⟨149, true, (192787/1000000)⟩, ⟨359, true, (11091/40000)⟩, ⟨469, true, (208359/1000000)⟩, ⟨346, true, (110367/1000000)⟩, ⟨456, true, (6337/50000)⟩, ⟨234, true, (148793/1000000)⟩, ⟨29, true, (164797/1000000)⟩, ⟨37, true, (176419/1000000)⟩, ⟨139, true, (61047/200000)⟩, ⟨138, true, (80969/200000)⟩, ⟨259, true, (83359/250000)⟩, ⟨247, false, (463293/1000000)⟩, ⟨16, true, (63257/200000)⟩, ⟨45, true, (76993/200000)⟩, ⟨249, true, (187707/250000)⟩, ⟨679, true, (75489/500000)⟩, ⟨579, true, (36859/250000)⟩, ⟨479, true, (35893/125000)⟩, ⟨347, false, (251993/500000)⟩, ⟨126, false, (541769/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨348, false, (604554847/2500000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨58, false, (818466085043/1000000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨45, false, (1109427001/2000000000)⟩, ⟨35, false, (741987/1000000)⟩, ⟨12, false, (243585864639/1000000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 29, 32, 34, 37, 39, 41, 43, 46, 47, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [14, 9, 57], ⟨126, true, (53257/125000)⟩⟩, ⟨.polynomial 41, [20, 67, 21], ⟨345, true, (330107/1000000)⟩⟩, ⟨.polynomial 42, [21, 14, 63], ⟨347, true, (170763/500000)⟩⟩, ⟨.polynomial 46, [7, 41], ⟨123, true, (193329/1000000)⟩⟩, ⟨.polynomial 73, [9, 54], ⟨15, true, (46619/250000)⟩⟩, ⟨.polynomial 47, [2, 49], ⟨357, true, (203129/1000000)⟩⟩, ⟨.polynomial 74, [1], ⟨13, true, (46619/250000)⟩⟩, ⟨.polynomial 49, [5], ⟨135, false, (669893/1000000)⟩⟩]
def state23 : List Endpoint := [⟨135, false, (669893/1000000)⟩, ⟨13, true, (46619/250000)⟩, ⟨357, true, (203129/1000000)⟩, ⟨15, true, (46619/250000)⟩, ⟨123, true, (193329/1000000)⟩, ⟨347, true, (170763/500000)⟩, ⟨345, true, (330107/1000000)⟩, ⟨126, true, (53257/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [61, 80, 86, 18, 30, 54], ⟨269, false, (541979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [62, 81, 87, 19, 2, 5, 52], ⟨136, false, (14573/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [63, 82, 88, 20, 39, 13], ⟨456, true, (5149/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [64, 83, 89, 21, 16, 13], ⟨146, true, (89929/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 6, 88, 35, 87, 36, 71], ⟨179, true, (119601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [60, 1, 12, 85, 34, 82], ⟨346, true, (27641/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 2, 13, 86, 87, 82, 39], ⟨368, true, (128119/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 26, 29, 16, 88, 83, 40], ⟨378, true, (231189/1000000)⟩⟩]
def state24 : List Endpoint := [⟨378, true, (231189/1000000)⟩, ⟨368, true, (128119/1000000)⟩, ⟨346, true, (27641/250000)⟩, ⟨179, true, (119601/1000000)⟩, ⟨146, true, (89929/500000)⟩, ⟨456, true, (5149/40000)⟩, ⟨136, false, (14573/31250)⟩, ⟨269, false, (541979/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [43, 77, 25, 88, 42, 78, 48], ⟨569, true, (152191/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [63, 50, 87, 18, 38, 21], ⟨237, true, (85651/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,1, false⟩, [53, 75, 27, 32, 14, 8], ⟨137, false, (39643/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [54, 76, 28, 33, 22, 82, 8], ⟨457, true, (51383/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [55, 77, 29, 34, 50, 36, 38], ⟨479, true, (292981/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [56, 78, 30, 35, 47, 80, 4], ⟨579, true, (75501/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [13, 53, 92, 31, 102, 50, 97], ⟨17, true, (65657/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [67, 12, 89, 9, 87, 2, 1], ⟨679, true, (153333/1000000)⟩⟩]
def state25 : List Endpoint := [⟨679, true, (153333/1000000)⟩, ⟨17, true, (65657/500000)⟩, ⟨579, true, (75501/500000)⟩, ⟨479, true, (292981/1000000)⟩, ⟨457, true, (51383/250000)⟩, ⟨137, false, (39643/200000)⟩, ⟨237, true, (85651/500000)⟩, ⟨569, true, (152191/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [67, 35, 89, 21, 68, 60], ⟨457, false, (79497/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [59, 86, 37, 11, 92, 88, 40], ⟨156, true, (261517/1000000)⟩⟩, ⟨.polynomial 50, [87, 2], ⟨249, true, (753183/1000000)⟩⟩, ⟨.polynomial 2, [104, 103, 7], ⟨45, true, (97883/250000)⟩⟩, ⟨.polynomial 51, [105, 5, 39], ⟨14, true, (408399/1000000)⟩⟩, ⟨.polynomial 52, [6, 103, 86], ⟨16, true, (158657/500000)⟩⟩, ⟨.polynomial 75, [12, 100, 94], ⟨239, true, (178651/500000)⟩⟩, ⟨.polynomial 53, [103, 39, 20], ⟨245, true, (407699/1000000)⟩⟩]
def state26 : List Endpoint := [⟨245, true, (407699/1000000)⟩, ⟨239, true, (178651/500000)⟩, ⟨16, true, (158657/500000)⟩, ⟨14, true, (408399/1000000)⟩, ⟨45, true, (97883/250000)⟩, ⟨249, true, (753183/1000000)⟩, ⟨156, true, (261517/1000000)⟩, ⟨457, false, (79497/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨245, true, (407699/1000000)⟩, ⟨239, true, (178651/500000)⟩, ⟨16, true, (158657/500000)⟩, ⟨14, true, (408399/1000000)⟩, ⟨45, true, (97883/250000)⟩, ⟨249, true, (753183/1000000)⟩, ⟨156, true, (261517/1000000)⟩, ⟨457, false, (79497/250000)⟩, ⟨679, true, (153333/1000000)⟩, ⟨17, true, (65657/500000)⟩, ⟨579, true, (75501/500000)⟩, ⟨479, true, (292981/1000000)⟩, ⟨137, false, (39643/200000)⟩, ⟨569, true, (152191/1000000)⟩, ⟨378, true, (231189/1000000)⟩, ⟨368, true, (128119/1000000)⟩, ⟨346, true, (27641/250000)⟩, ⟨179, true, (119601/1000000)⟩, ⟨456, true, (5149/40000)⟩, ⟨269, false, (541979/1000000)⟩, ⟨135, false, (669893/1000000)⟩, ⟨357, true, (203129/1000000)⟩, ⟨123, true, (193329/1000000)⟩, ⟨479, false, (769/2000)⟩, ⟨247, true, (365937/1000000)⟩, ⟨24, true, (19051/40000)⟩, ⟨567, true, (29317/200000)⟩, ⟨147, true, (36817/200000)⟩, ⟨367, true, (138159/1000000)⟩, ⟨129, true, (36299/250000)⟩, ⟨127, true, (153119/1000000)⟩, ⟨359, true, (11091/40000)⟩, ⟨347, false, (251993/500000)⟩, ⟨126, false, (541769/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨348, false, (604554847/2500000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨58, false, (818466085043/1000000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨35, false, (741987/1000000)⟩, ⟨12, false, (243585864639/1000000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24, 26, 28, 32, 33, 38, 39, 43, 44, 45, 46, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 76, [24, 30, 27], ⟨124, true, (703141/1000000)⟩⟩, ⟨.polynomial 67, [45, 68, 12], ⟨247, false, (28591/62500)⟩⟩, ⟨.polynomial 55, [70, 69, 12], ⟨259, true, (168501/500000)⟩⟩, ⟨.polynomial 56, [19, 66, 21], ⟨345, true, (332289/1000000)⟩⟩, ⟨.polynomial 77, [20, 32, 62], ⟨347, true, (341723/1000000)⟩⟩, ⟨.polynomial 57, [68, 20, 60], ⟨358, true, (314119/1000000)⟩⟩, ⟨.polynomial 4, [68, 20, 58], ⟨138, true, (417189/1000000)⟩⟩, ⟨.polynomial 58, [69, 68, 24], ⟨139, true, (305601/1000000)⟩⟩]
def state27 : List Endpoint := [⟨139, true, (305601/1000000)⟩, ⟨138, true, (417189/1000000)⟩, ⟨358, true, (314119/1000000)⟩, ⟨347, true, (341723/1000000)⟩, ⟨345, true, (332289/1000000)⟩, ⟨259, true, (168501/500000)⟩, ⟨247, false, (28591/62500)⟩, ⟨124, true, (703141/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 5, [14, 63, 61], ⟨158, true, (447517/1000000)⟩⟩, ⟨.polynomial 8, [34, 38, 86, 14, 54], ⟨29, true, (42141/250000)⟩⟩, ⟨.polynomial 11, [32, 75, 80, 76, 47], ⟨234, true, (9331/62500)⟩⟩, ⟨.polynomial 59, [81, 42, 12, 5, 46], ⟨235, true, (48947/200000)⟩⟩, ⟨.polynomial 78, [37, 78, 15, 1, 57], ⟨34, true, (237049/500000)⟩⟩, ⟨.polynomial 14, [17, 82, 88, 13, 63], ⟨456, true, (130117/1000000)⟩⟩, ⟨.polynomial 15, [17, 83, 89, 13, 64], ⟨146, true, (90481/500000)⟩⟩, ⟨.polynomial 16, [4, 0, 84, 81, 60], ⟨346, true, (110873/1000000)⟩⟩]
def state28 : List Endpoint := [⟨346, true, (110873/1000000)⟩, ⟨146, true, (90481/500000)⟩, ⟨456, true, (130117/1000000)⟩, ⟨34, true, (237049/500000)⟩, ⟨235, true, (48947/200000)⟩, ⟨234, true, (9331/62500)⟩, ⟨29, true, (42141/250000)⟩, ⟨158, true, (447517/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [12, 72, 80, 75, 50], ⟨359, true, (6973/25000)⟩⟩, ⟨.polynomial 17, [83, 73, 9, 77, 37], ⟨149, true, (195259/1000000)⟩⟩, ⟨.polynomial 19, [82, 70, 80, 9, 55], ⟨157, true, (869/5000)⟩⟩, ⟨.polynomial 69, [43, 36, 86, 46, 42], ⟨127, true, (158351/1000000)⟩⟩, ⟨.polynomial 61, [10, 2, 92, 25, 67], ⟨129, true, (147143/1000000)⟩⟩, ⟨.polynomial 21, [82, 46, 88, 8, 22, 95, 68], ⟨237, true, (86901/500000)⟩⟩, ⟨.polynomial 63, [7, 89, 76, 27, 80, 1, 41], ⟨147, true, (185541/1000000)⟩⟩, ⟨.polynomial 24, [48, 86, 92, 99, 98, 11, 65], ⟨26, true, (29309/100000)⟩⟩]
def state29 : List Endpoint := [⟨26, true, (29309/100000)⟩, ⟨147, true, (185541/1000000)⟩, ⟨237, true, (86901/500000)⟩, ⟨129, true, (147143/1000000)⟩, ⟨127, true, (158351/1000000)⟩, ⟨157, true, (869/5000)⟩, ⟨149, true, (195259/1000000)⟩, ⟨359, true, (6973/25000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 26, [93, 45, 82, 12, 48, 87, 66], ⟨267, true, (182567/1000000)⟩⟩, ⟨.polynomial 79, [50, 87, 28, 3, 102, 20, 70], ⟨37, true, (44519/250000)⟩⟩, ⟨.polynomial 80, [51, 19, 29, 96, 75, 66, 71], ⟨38, true, (53819/250000)⟩⟩, ⟨.polynomial 27, [16, 40, 32, 90, 28, 13, 66], ⟨256, true, (190041/1000000)⟩⟩, ⟨.polynomial 81, [104, 79, 22, 99, 1, 54, 74], ⟨367, true, (14077/100000)⟩⟩, ⟨.polynomial 70, [25, 83, 89, 0, 93, 87, 70], ⟨567, true, (2959/20000)⟩⟩, ⟨.polynomial 82, [34, 81, 103, 87, 104, 85, 37], ⟨68, true, (168907/1000000)⟩⟩, ⟨.polynomial 83, [56, 48, 34, 98, 108, 42, 76], ⟨79, true, (2312/15625)⟩⟩]
def state30 : List Endpoint := [⟨79, true, (2312/15625)⟩, ⟨68, true, (168907/1000000)⟩, ⟨567, true, (2959/20000)⟩, ⟨367, true, (14077/100000)⟩, ⟨256, true, (190041/1000000)⟩, ⟨38, true, (53819/250000)⟩, ⟨37, true, (44519/250000)⟩, ⟨267, true, (182567/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨79, true, (2312/15625)⟩, ⟨68, true, (168907/1000000)⟩, ⟨567, true, (2959/20000)⟩, ⟨367, true, (14077/100000)⟩, ⟨256, true, (190041/1000000)⟩, ⟨37, true, (44519/250000)⟩, ⟨267, true, (182567/1000000)⟩, ⟨26, true, (29309/100000)⟩, ⟨147, true, (185541/1000000)⟩, ⟨237, true, (86901/500000)⟩, ⟨129, true, (147143/1000000)⟩, ⟨127, true, (158351/1000000)⟩, ⟨157, true, (869/5000)⟩, ⟨149, true, (195259/1000000)⟩, ⟨359, true, (6973/25000)⟩, ⟨346, true, (110873/1000000)⟩, ⟨456, true, (130117/1000000)⟩, ⟨234, true, (9331/62500)⟩, ⟨139, true, (305601/1000000)⟩, ⟨138, true, (417189/1000000)⟩, ⟨259, true, (168501/500000)⟩, ⟨247, false, (28591/62500)⟩, ⟨16, true, (158657/500000)⟩, ⟨45, true, (97883/250000)⟩, ⟨679, true, (153333/1000000)⟩, ⟨17, true, (65657/500000)⟩, ⟨579, true, (75501/500000)⟩, ⟨479, true, (292981/1000000)⟩, ⟨137, false, (39643/200000)⟩, ⟨247, true, (365937/1000000)⟩, ⟨347, false, (251993/500000)⟩, ⟨126, false, (541769/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨348, false, (604554847/2500000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨58, false, (818466085043/1000000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨35, false, (741987/1000000)⟩, ⟨12, false, (243585864639/1000000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 24, 25, 29, 30, 34, 36, 40, 41, 42, 43, 44, 56, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 33, [7, 73, 67], ⟨24, true, (47909/100000)⟩⟩, ⟨.polynomial 35, [73, 26, 9], ⟨14, true, (81971/200000)⟩⟩, ⟨.polynomial 84, [75, 3, 57], ⟨48, true, (354907/1000000)⟩⟩, ⟨.polynomial 37, [12, 68, 62], ⟨239, true, (179901/500000)⟩⟩, ⟨.polynomial 38, [71, 8, 20], ⟨245, true, (206579/500000)⟩⟩, ⟨.polynomial 71, [34, 16, 13], ⟨124, true, (709829/1000000)⟩⟩, ⟨.polynomial 39, [73, 12, 62], ⟨247, true, (368567/1000000)⟩⟩, ⟨.polynomial 72, [0, 49, 34], ⟨279, false, (181889/1000000)⟩⟩]
def state31 : List Endpoint := [⟨279, false, (181889/1000000)⟩, ⟨247, true, (368567/1000000)⟩, ⟨124, true, (709829/1000000)⟩, ⟨245, true, (206579/500000)⟩, ⟨239, true, (179901/500000)⟩, ⟨48, true, (354907/1000000)⟩, ⟨14, true, (81971/200000)⟩, ⟨24, true, (47909/100000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 72, [1, 73, 35], ⟨249, true, (188637/250000)⟩⟩, ⟨.polynomial 72, [2, 51, 74], ⟨479, false, (38187/100000)⟩⟩, ⟨.polynomial 66, [21, 16, 62], ⟨126, true, (216959/500000)⟩⟩, ⟨.polynomial 41, [26, 72, 27], ⟨345, true, (33399/100000)⟩⟩, ⟨.polynomial 42, [27, 15, 68], ⟨347, true, (344643/1000000)⟩⟩, ⟨.polynomial 85, [10, 61], ⟨248, true, (156727/1000000)⟩⟩, ⟨.polynomial 46, [10, 48], ⟨123, true, (194839/1000000)⟩⟩, ⟨.polynomial 47, [2, 55], ⟨357, true, (204983/1000000)⟩⟩]
def state32 : List Endpoint := [⟨357, true, (204983/1000000)⟩, ⟨123, true, (194839/1000000)⟩, ⟨248, true, (156727/1000000)⟩, ⟨347, true, (344643/1000000)⟩, ⟨345, true, (33399/100000)⟩, ⟨126, true, (216959/500000)⟩, ⟨479, false, (38187/100000)⟩, ⟨249, true, (188637/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 49, [4], ⟨135, false, (66601/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [65, 84, 90, 24, 40, 12], ⟨456, true, (65503/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [66, 85, 91, 25, 16, 12], ⟨146, true, (11393/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 3, 90, 24, 89, 37, 73], ⟨179, true, (119647/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [63, 1, 9, 87, 37, 84], ⟨346, true, (111113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 2, 10, 88, 89, 84, 40], ⟨368, true, (129509/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 30, 33, 15, 90, 85, 41], ⟨378, true, (237691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, false⟩, [44, 79, 29, 90, 65, 15], ⟨269, false, (537477/1000000)⟩⟩]
def state33 : List Endpoint := [⟨269, false, (537477/1000000)⟩, ⟨378, true, (237691/1000000)⟩, ⟨368, true, (129509/1000000)⟩, ⟨346, true, (111113/1000000)⟩, ⟨179, true, (119647/1000000)⟩, ⟨146, true, (11393/62500)⟩, ⟨456, true, (65503/500000)⟩, ⟨135, false, (66601/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,1, false⟩, [45, 80, 30, 91, 9, 63, 52], ⟨136, false, (465427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [46, 81, 31, 92, 16, 52], ⟨469, true, (1331/6250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [47, 82, 32, 93, 46, 83, 52], ⟨569, true, (38599/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,1, false⟩, [58, 79, 33, 38, 12, 2], ⟨137, false, (39049/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [59, 80, 34, 39, 23, 86, 10], ⟨457, true, (104179/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [60, 81, 35, 40, 20, 42, 3], ⟨479, true, (7411/25000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [61, 82, 36, 41, 50, 84, 3], ⟨579, true, (15283/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [7, 55, 96, 37, 106, 53, 101], ⟨17, true, (131813/1000000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (131813/1000000)⟩, ⟨579, true, (15283/100000)⟩, ⟨479, true, (7411/25000)⟩, ⟨457, true, (104179/500000)⟩, ⟨137, false, (39049/200000)⟩, ⟨569, true, (38599/250000)⟩, ⟨469, true, (1331/6250)⟩, ⟨136, false, (465427/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [72, 14, 93, 11, 28, 23, 52], ⟨269, true, (437879/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [73, 15, 94, 12, 92, 3, 2], ⟨679, true, (38669/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [73, 42, 94, 21, 74, 66], ⟨457, false, (79389/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [65, 91, 38, 14, 97, 93, 47], ⟨156, true, (130889/500000)⟩⟩, ⟨.polynomial 2, [108, 107, 7], ⟨45, true, (197179/500000)⟩⟩, ⟨.polynomial 51, [109, 5, 45], ⟨14, true, (205177/500000)⟩⟩, ⟨.polynomial 86, [110, 38, 8], ⟨49, true, (8397/15625)⟩⟩, ⟨.polynomial 52, [7, 108, 91], ⟨16, true, (317813/1000000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (317813/1000000)⟩, ⟨49, true, (8397/15625)⟩, ⟨14, true, (205177/500000)⟩, ⟨45, true, (197179/500000)⟩, ⟨156, true, (130889/500000)⟩, ⟨457, false, (79389/250000)⟩, ⟨679, true, (38669/250000)⟩, ⟨269, true, (437879/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨16, true, (317813/1000000)⟩, ⟨49, true, (8397/15625)⟩, ⟨14, true, (205177/500000)⟩, ⟨45, true, (197179/500000)⟩, ⟨156, true, (130889/500000)⟩, ⟨457, false, (79389/250000)⟩, ⟨679, true, (38669/250000)⟩, ⟨269, true, (437879/1000000)⟩, ⟨17, true, (131813/1000000)⟩, ⟨579, true, (15283/100000)⟩, ⟨479, true, (7411/25000)⟩, ⟨137, false, (39049/200000)⟩, ⟨569, true, (38599/250000)⟩, ⟨269, false, (537477/1000000)⟩, ⟨378, true, (237691/1000000)⟩, ⟨368, true, (129509/1000000)⟩, ⟨346, true, (111113/1000000)⟩, ⟨179, true, (119647/1000000)⟩, ⟨456, true, (65503/500000)⟩, ⟨135, false, (66601/100000)⟩, ⟨357, true, (204983/1000000)⟩, ⟨248, true, (156727/1000000)⟩, ⟨479, false, (38187/100000)⟩, ⟨247, true, (368567/1000000)⟩, ⟨239, true, (179901/500000)⟩, ⟨24, true, (47909/100000)⟩, ⟨567, true, (2959/20000)⟩, ⟨367, true, (14077/100000)⟩, ⟨256, true, (190041/1000000)⟩, ⟨147, true, (185541/1000000)⟩, ⟨129, true, (147143/1000000)⟩, ⟨127, true, (158351/1000000)⟩, ⟨359, true, (6973/25000)⟩, ⟨126, false, (541769/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨348, false, (604554847/2500000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨58, false, (818466085043/1000000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨35, false, (741987/1000000)⟩, ⟨12, false, (243585864639/1000000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 19, 20, 22, 23, 24, 26, 30, 33, 36, 39, 42, 43, 44, 48, 50, 51, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 53, [69, 28, 18], ⟨245, true, (414047/1000000)⟩⟩, ⟨.polynomial 76, [24, 32, 30], ⟨124, true, (712459/1000000)⟩⟩, ⟨.polynomial 67, [25, 69, 12], ⟨249, true, (758007/1000000)⟩⟩, ⟨.polynomial 67, [47, 70, 13], ⟨247, false, (453997/1000000)⟩⟩, ⟨.polynomial 55, [72, 71, 13], ⟨259, true, (33883/100000)⟩⟩, ⟨.polynomial 56, [21, 68, 23], ⟨345, true, (335119/1000000)⟩⟩, ⟨.polynomial 77, [22, 33, 64], ⟨347, true, (344883/1000000)⟩⟩, ⟨.polynomial 57, [70, 22, 62], ⟨358, true, (315509/1000000)⟩⟩]
def state36 : List Endpoint := [⟨358, true, (315509/1000000)⟩, ⟨347, true, (344883/1000000)⟩, ⟨345, true, (335119/1000000)⟩, ⟨259, true, (33883/100000)⟩, ⟨247, false, (453997/1000000)⟩, ⟨249, true, (758007/1000000)⟩, ⟨124, true, (712459/1000000)⟩, ⟨245, true, (414047/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 4, [70, 22, 60], ⟨138, true, (423691/1000000)⟩⟩, ⟨.polynomial 58, [71, 70, 26], ⟨139, true, (305647/1000000)⟩⟩, ⟨.polynomial 5, [14, 65, 63], ⟨158, true, (223889/500000)⟩⟩, ⟨.polynomial 8, [36, 41, 88, 8, 56], ⟨29, true, (42683/250000)⟩⟩, ⟨.polynomial 87, [82, 9, 36, 33, 55], ⟨234, true, (75219/500000)⟩⟩, ⟨.polynomial 59, [83, 45, 37, 5, 48], ⟨235, true, (123643/500000)⟩⟩, ⟨.polynomial 78, [39, 80, 16, 1, 59], ⟨34, true, (95477/200000)⟩⟩, ⟨.polynomial 14, [18, 84, 90, 14, 65], ⟨456, true, (131611/1000000)⟩⟩]
def state37 : List Endpoint := [⟨456, true, (131611/1000000)⟩, ⟨34, true, (95477/200000)⟩, ⟨235, true, (123643/500000)⟩, ⟨234, true, (75219/500000)⟩, ⟨29, true, (42683/250000)⟩, ⟨158, true, (223889/500000)⟩, ⟨139, true, (305647/1000000)⟩, ⟨138, true, (423691/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 15, [18, 85, 91, 14, 66], ⟨146, true, (182797/1000000)⟩⟩, ⟨.polynomial 16, [4, 0, 86, 83, 62], ⟨346, true, (55729/500000)⟩⟩, ⟨.polynomial 88, [16, 76, 87, 47, 14], ⟨146, true, (11497/62500)⟩⟩, ⟨.polynomial 60, [13, 75, 83, 78, 53], ⟨359, true, (13989/50000)⟩⟩, ⟨.polynomial 17, [86, 76, 10, 80, 39], ⟨149, true, (196413/1000000)⟩⟩, ⟨.polynomial 19, [85, 73, 83, 10, 58], ⟨157, true, (43461/250000)⟩⟩, ⟨.polynomial 69, [45, 39, 89, 51, 44], ⟨127, true, (32133/200000)⟩⟩, ⟨.polynomial 61, [11, 2, 95, 20, 70], ⟨129, true, (14867/100000)⟩⟩]
def state38 : List Endpoint := [⟨129, true, (14867/100000)⟩, ⟨127, true, (32133/200000)⟩, ⟨157, true, (43461/250000)⟩, ⟨149, true, (196413/1000000)⟩, ⟨359, true, (13989/50000)⟩, ⟨146, true, (11497/62500)⟩, ⟨346, true, (55729/500000)⟩, ⟨146, true, (182797/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 21, [85, 49, 91, 9, 48, 98, 71], ⟨237, true, (34989/200000)⟩⟩, ⟨.polynomial 63, [6, 92, 79, 22, 83, 1, 38], ⟨147, true, (23589/125000)⟩⟩, ⟨.polynomial 24, [51, 89, 95, 102, 101, 12, 68], ⟨26, true, (147147/500000)⟩⟩, ⟨.polynomial 26, [96, 47, 85, 13, 50, 90, 69], ⟨267, true, (92073/500000)⟩⟩, ⟨.polynomial 79, [53, 90, 30, 3, 105, 21, 73], ⟨37, true, (11233/62500)⟩⟩, ⟨.polynomial 80, [54, 20, 31, 99, 78, 69, 74], ⟨38, true, (22069/100000)⟩⟩, ⟨.polynomial 27, [17, 42, 27, 93, 54, 14, 69], ⟨256, true, (192521/1000000)⟩⟩, ⟨.polynomial 81, [107, 82, 23, 102, 1, 57, 77], ⟨367, true, (71133/500000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (71133/500000)⟩, ⟨256, true, (192521/1000000)⟩, ⟨38, true, (22069/100000)⟩, ⟨37, true, (11233/62500)⟩, ⟨267, true, (92073/500000)⟩, ⟨26, true, (147147/500000)⟩, ⟨147, true, (23589/125000)⟩, ⟨237, true, (34989/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨367, true, (71133/500000)⟩, ⟨256, true, (192521/1000000)⟩, ⟨37, true, (11233/62500)⟩, ⟨267, true, (92073/500000)⟩, ⟨26, true, (147147/500000)⟩, ⟨147, true, (23589/125000)⟩, ⟨237, true, (34989/200000)⟩, ⟨127, true, (32133/200000)⟩, ⟨157, true, (43461/250000)⟩, ⟨149, true, (196413/1000000)⟩, ⟨359, true, (13989/50000)⟩, ⟨346, true, (55729/500000)⟩, ⟨456, true, (131611/1000000)⟩, ⟨234, true, (75219/500000)⟩, ⟨139, true, (305647/1000000)⟩, ⟨138, true, (423691/1000000)⟩, ⟨259, true, (33883/100000)⟩, ⟨247, false, (453997/1000000)⟩, ⟨16, true, (317813/1000000)⟩, ⟨49, true, (8397/15625)⟩, ⟨14, true, (205177/500000)⟩, ⟨45, true, (197179/500000)⟩, ⟨457, false, (79389/250000)⟩, ⟨679, true, (38669/250000)⟩, ⟨269, true, (437879/1000000)⟩, ⟨17, true, (131813/1000000)⟩, ⟨579, true, (15283/100000)⟩, ⟨479, true, (7411/25000)⟩, ⟨137, false, (39049/200000)⟩, ⟨179, true, (119647/1000000)⟩, ⟨247, true, (368567/1000000)⟩, ⟨24, true, (47909/100000)⟩, ⟨126, false, (541769/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨35, false, (741987/1000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 16, 19, 22, 23, 27, 28, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 49, 55, 57, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 82, [21, 47, 69, 53, 70, 51, 22], ⟨68, true, (42491/250000)⟩⟩, ⟨.polynomial 83, [32, 30, 21, 64, 74, 28, 44], ⟨79, true, (37253/250000)⟩⟩, ⟨.polynomial 33, [6, 73, 67], ⟨24, true, (240147/500000)⟩⟩, ⟨.polynomial 89, [0, 22, 45], ⟨29, true, (34853/200000)⟩⟩, ⟨.polynomial 35, [74, 29, 9], ⟨14, true, (16541/40000)⟩⟩, ⟨.polynomial 84, [76, 4, 58], ⟨48, true, (88991/250000)⟩⟩, ⟨.polynomial 37, [12, 69, 63], ⟨239, true, (72189/200000)⟩⟩, ⟨.polynomial 38, [72, 8, 19], ⟨245, true, (104283/250000)⟩⟩]
def state40 : List Endpoint := [⟨245, true, (104283/250000)⟩, ⟨239, true, (72189/200000)⟩, ⟨48, true, (88991/250000)⟩, ⟨14, true, (16541/40000)⟩, ⟨29, true, (34853/200000)⟩, ⟨24, true, (240147/500000)⟩, ⟨79, true, (37253/250000)⟩, ⟨68, true, (42491/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 71, [38, 15, 13], ⟨124, true, (89743/125000)⟩⟩, ⟨.polynomial 39, [74, 12, 63], ⟨247, true, (185073/500000)⟩⟩, ⟨.polynomial 72, [0, 52, 37], ⟨279, false, (176851/1000000)⟩⟩, ⟨.polynomial 72, [1, 74, 38], ⟨249, true, (379793/500000)⟩⟩, ⟨.polynomial 72, [2, 54, 75], ⟨479, false, (380291/1000000)⟩⟩, ⟨.polynomial 66, [20, 16, 63], ⟨126, true, (437811/1000000)⟩⟩, ⟨.polynomial 66, [46, 17, 64], ⟨127, false, (264623/1000000)⟩⟩, ⟨.polynomial 41, [26, 74, 27], ⟨345, true, (336069/1000000)⟩⟩]
def state41 : List Endpoint := [⟨345, true, (336069/1000000)⟩, ⟨127, false, (264623/1000000)⟩, ⟨126, true, (437811/1000000)⟩, ⟨479, false, (380291/1000000)⟩, ⟨249, true, (379793/500000)⟩, ⟨279, false, (176851/1000000)⟩, ⟨247, true, (185073/500000)⟩, ⟨124, true, (89743/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 90, [55, 74, 21], ⟨347, false, (250733/500000)⟩⟩, ⟨.polynomial 42, [28, 17, 71], ⟨347, true, (86681/250000)⟩⟩, ⟨.polynomial 43, [76, 18, 68], ⟨136, true, (164133/500000)⟩⟩, ⟨.polynomial 85, [13, 65], ⟨248, true, (78597/500000)⟩⟩, ⟨.polynomial 46, [13, 55], ⟨123, true, (97729/500000)⟩⟩, ⟨.polynomial 47, [3, 61], ⟨357, true, (206221/1000000)⟩⟩, ⟨.polynomial 49, [6], ⟨135, false, (663931/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [69, 88, 94, 27, 44, 15], ⟨456, true, (132113/1000000)⟩⟩]
def state42 : List Endpoint := [⟨456, true, (132113/1000000)⟩, ⟨135, false, (663931/1000000)⟩, ⟨357, true, (206221/1000000)⟩, ⟨123, true, (97729/500000)⟩, ⟨248, true, (78597/500000)⟩, ⟨136, true, (164133/500000)⟩, ⟨347, true, (86681/250000)⟩, ⟨347, false, (250733/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [70, 89, 95, 28, 19, 15], ⟨146, true, (184207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 3, 94, 27, 93, 39, 77], ⟨179, true, (29913/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [69, 1, 12, 91, 39, 88], ⟨346, true, (22343/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 2, 13, 92, 93, 88, 42], ⟨368, true, (65121/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [71, 33, 35, 18, 94, 89, 43], ⟨378, true, (120613/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, false⟩, [46, 83, 32, 94, 72, 14], ⟨126, false, (270839/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, false⟩, [47, 84, 33, 95, 72, 19], ⟨269, false, (267057/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, false⟩, [48, 85, 34, 96, 10, 70, 59], ⟨136, false, (462271/1000000)⟩⟩]
def state43 : List Endpoint := [⟨136, false, (462271/1000000)⟩, ⟨269, false, (267057/500000)⟩, ⟨126, false, (270839/500000)⟩, ⟨378, true, (120613/500000)⟩, ⟨368, true, (65121/500000)⟩, ⟨346, true, (22343/200000)⟩, ⟨179, true, (29913/250000)⟩, ⟨146, true, (184207/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [49, 86, 35, 97, 23, 37], ⟨146, true, (7429/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [50, 87, 36, 98, 21, 60], ⟨469, true, (216323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [51, 88, 37, 99, 50, 89, 60], ⟨569, true, (155613/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [77, 1, 59, 100, 78, 44], ⟨146, false, (284363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [78, 63, 99, 26, 49, 29], ⟨237, true, (17499/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,1, false⟩, [7, 87, 40, 44, 16, 5], ⟨137, false, (48049/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [8, 88, 41, 45, 30, 94, 14], ⟨457, true, (52461/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [9, 89, 42, 46, 27, 48, 5], ⟨479, true, (4672/15625)⟩⟩]
def state44 : List Endpoint := [⟨479, true, (4672/15625)⟩, ⟨457, true, (52461/250000)⟩, ⟨137, false, (48049/250000)⟩, ⟨237, true, (17499/100000)⟩, ⟨146, false, (284363/1000000)⟩, ⟨569, true, (155613/1000000)⟩, ⟨469, true, (216323/1000000)⟩, ⟨146, true, (7429/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨479, true, (4672/15625)⟩, ⟨457, true, (52461/250000)⟩, ⟨137, false, (48049/250000)⟩, ⟨237, true, (17499/100000)⟩, ⟨146, false, (284363/1000000)⟩, ⟨569, true, (155613/1000000)⟩, ⟨146, true, (7429/40000)⟩, ⟨269, false, (267057/500000)⟩, ⟨126, false, (270839/500000)⟩, ⟨378, true, (120613/500000)⟩, ⟨368, true, (65121/500000)⟩, ⟨346, true, (22343/200000)⟩, ⟨179, true, (29913/250000)⟩, ⟨456, true, (132113/1000000)⟩, ⟨135, false, (663931/1000000)⟩, ⟨357, true, (206221/1000000)⟩, ⟨248, true, (78597/500000)⟩, ⟨136, true, (164133/500000)⟩, ⟨347, true, (86681/250000)⟩, ⟨347, false, (250733/500000)⟩, ⟨479, false, (380291/1000000)⟩, ⟨249, true, (379793/500000)⟩, ⟨247, true, (185073/500000)⟩, ⟨239, true, (72189/200000)⟩, ⟨29, true, (34853/200000)⟩, ⟨24, true, (240147/500000)⟩, ⟨79, true, (37253/250000)⟩, ⟨367, true, (71133/500000)⟩, ⟨256, true, (192521/1000000)⟩, ⟨267, true, (92073/500000)⟩, ⟨147, true, (23589/125000)⟩, ⟨127, true, (32133/200000)⟩, ⟨157, true, (43461/250000)⟩, ⟨359, true, (13989/50000)⟩, ⟨259, true, (33883/100000)⟩, ⟨16, true, (317813/1000000)⟩, ⟨679, true, (38669/250000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨35, false, (741987/1000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 27, 28, 30, 33, 36, 37, 38, 40, 41, 43, 45, 47, 48, 50, 56, 58, 63, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [8, 54, 29, 31, 34, 56, 5], ⟨579, true, (153777/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [8, 37, 68, 30, 78, 36, 73], ⟨17, true, (8259/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [46, 15, 65, 13, 25, 23, 36], ⟨269, true, (44027/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [47, 16, 66, 14, 64, 3, 2], ⟨679, true, (77797/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [47, 34, 66, 22, 48, 41], ⟨457, false, (317267/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [24, 63, 32, 16, 69, 65, 37], ⟨156, true, (262371/1000000)⟩⟩, ⟨.polynomial 2, [80, 79, 7], ⟨45, true, (98961/250000)⟩⟩, ⟨.polynomial 51, [81, 5, 37], ⟨14, true, (12933/31250)⟩⟩]
def state45 : List Endpoint := [⟨14, true, (12933/31250)⟩, ⟨45, true, (98961/250000)⟩, ⟨156, true, (262371/1000000)⟩, ⟨457, false, (317267/1000000)⟩, ⟨679, true, (77797/500000)⟩, ⟨269, true, (44027/100000)⟩, ⟨17, true, (8259/62500)⟩, ⟨579, true, (153777/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 86, [82, 34, 8], ⟨49, true, (27051/50000)⟩⟩, ⟨.polynomial 52, [7, 80, 63], ⟨16, true, (4971/15625)⟩⟩, ⟨.polynomial 75, [13, 77, 71], ⟨239, true, (36099/100000)⟩⟩, ⟨.polynomial 53, [80, 39, 24], ⟨245, true, (208817/500000)⟩⟩, ⟨.polynomial 76, [34, 43, 42], ⟨124, true, (719523/1000000)⟩⟩, ⟨.polynomial 67, [35, 80, 13], ⟨249, true, (381077/500000)⟩⟩, ⟨.polynomial 67, [60, 81, 14], ⟨247, false, (451429/1000000)⟩⟩, ⟨.polynomial 55, [83, 82, 14], ⟨259, true, (339777/1000000)⟩⟩]
def state46 : List Endpoint := [⟨259, true, (339777/1000000)⟩, ⟨247, false, (451429/1000000)⟩, ⟨249, true, (381077/500000)⟩, ⟨124, true, (719523/1000000)⟩, ⟨245, true, (208817/500000)⟩, ⟨239, true, (36099/100000)⟩, ⟨16, true, (4971/15625)⟩, ⟨49, true, (27051/50000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 56, [27, 79, 29], ⟨345, true, (84207/250000)⟩⟩, ⟨.polynomial 77, [28, 44, 75], ⟨347, true, (346981/1000000)⟩⟩, ⟨.polynomial 57, [81, 28, 73], ⟨358, true, (158121/500000)⟩⟩, ⟨.polynomial 4, [81, 28, 71], ⟨138, true, (213613/500000)⟩⟩, ⟨.polynomial 58, [82, 81, 32], ⟨139, true, (76413/250000)⟩⟩, ⟨.polynomial 5, [15, 76, 74], ⟨158, true, (448371/1000000)⟩⟩, ⟨.polynomial 87, [92, 8, 11, 38, 67], ⟨234, true, (37829/250000)⟩⟩, ⟨.polynomial 59, [93, 56, 12, 4, 61], ⟨235, true, (248561/1000000)⟩⟩]
def state47 : List Endpoint := [⟨235, true, (248561/1000000)⟩, ⟨234, true, (37829/250000)⟩, ⟨158, true, (448371/1000000)⟩, ⟨139, true, (76413/250000)⟩, ⟨138, true, (213613/500000)⟩, ⟨358, true, (158121/500000)⟩, ⟨347, true, (346981/1000000)⟩, ⟨345, true, (84207/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 78, [49, 90, 16, 1, 71], ⟨34, true, (19179/40000)⟩⟩, ⟨.polynomial 14, [18, 94, 100, 13, 75], ⟨456, true, (132437/1000000)⟩⟩, ⟨.polynomial 16, [3, 32, 95, 92, 73], ⟨346, true, (112189/1000000)⟩⟩, ⟨.polynomial 88, [14, 85, 96, 57, 12], ⟨146, true, (187107/1000000)⟩⟩, ⟨.polynomial 60, [11, 84, 92, 87, 65], ⟨359, true, (2803/10000)⟩⟩, ⟨.polynomial 17, [95, 85, 8, 89, 43], ⟨149, true, (197029/1000000)⟩⟩, ⟨.polynomial 19, [94, 82, 92, 8, 70], ⟨157, true, (21743/125000)⟩⟩, ⟨.polynomial 91, [4, 85, 48, 89, 35], ⟨367, true, (144049/1000000)⟩⟩]
def state48 : List Endpoint := [⟨367, true, (144049/1000000)⟩, ⟨157, true, (21743/125000)⟩, ⟨149, true, (197029/1000000)⟩, ⟨359, true, (2803/10000)⟩, ⟨146, true, (187107/1000000)⟩, ⟨346, true, (112189/1000000)⟩, ⟨456, true, (132437/1000000)⟩, ⟨34, true, (19179/40000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨367, true, (144049/1000000)⟩, ⟨157, true, (21743/125000)⟩, ⟨149, true, (197029/1000000)⟩, ⟨359, true, (2803/10000)⟩, ⟨146, true, (187107/1000000)⟩, ⟨346, true, (112189/1000000)⟩, ⟨456, true, (132437/1000000)⟩, ⟨34, true, (19179/40000)⟩, ⟨235, true, (248561/1000000)⟩, ⟨234, true, (37829/250000)⟩, ⟨139, true, (76413/250000)⟩, ⟨138, true, (213613/500000)⟩, ⟨347, true, (346981/1000000)⟩, ⟨259, true, (339777/1000000)⟩, ⟨247, false, (451429/1000000)⟩, ⟨249, true, (381077/500000)⟩, ⟨239, true, (36099/100000)⟩, ⟨16, true, (4971/15625)⟩, ⟨49, true, (27051/50000)⟩, ⟨14, true, (12933/31250)⟩, ⟨45, true, (98961/250000)⟩, ⟨457, false, (317267/1000000)⟩, ⟨679, true, (77797/500000)⟩, ⟨269, true, (44027/100000)⟩, ⟨579, true, (153777/1000000)⟩, ⟨479, true, (4672/15625)⟩, ⟨137, false, (48049/250000)⟩, ⟨569, true, (155613/1000000)⟩, ⟨269, false, (267057/500000)⟩, ⟨179, true, (29913/250000)⟩, ⟨357, true, (206221/1000000)⟩, ⟨479, false, (380291/1000000)⟩, ⟨247, true, (185073/500000)⟩, ⟨29, true, (34853/200000)⟩, ⟨24, true, (240147/500000)⟩, ⟨147, true, (23589/125000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨35, false, (741987/1000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 21, 22, 23, 24, 25, 27, 28, 29, 31, 32, 34, 37, 39, 44, 47, 52, 54, 56, 57, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 69, [32, 29, 66, 35, 31], ⟨127, true, (162609/1000000)⟩⟩, ⟨.polynomial 61, [34, 3, 72, 16, 48], ⟨129, true, (150367/1000000)⟩⟩, ⟨.polynomial 21, [62, 36, 68, 9, 18, 75, 49], ⟨237, true, (175541/1000000)⟩⟩, ⟨.polynomial 63, [7, 69, 56, 18, 60, 1, 31], ⟨147, true, (191467/1000000)⟩⟩, ⟨.polynomial 24, [38, 66, 72, 79, 78, 12, 47], ⟨26, true, (5897/20000)⟩⟩, ⟨.polynomial 26, [73, 35, 62, 13, 37, 67, 48], ⟨267, true, (23133/125000)⟩⟩, ⟨.polynomial 79, [40, 67, 25, 3, 82, 18, 52], ⟨37, true, (181141/1000000)⟩⟩, ⟨.polynomial 27, [16, 34, 22, 69, 23, 13, 48], ⟨256, true, (24263/125000)⟩⟩]
def state49 : List Endpoint := [⟨256, true, (24263/125000)⟩, ⟨37, true, (181141/1000000)⟩, ⟨267, true, (23133/125000)⟩, ⟨26, true, (5897/20000)⟩, ⟨147, true, (191467/1000000)⟩, ⟨237, true, (175541/1000000)⟩, ⟨129, true, (150367/1000000)⟩, ⟨127, true, (162609/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 82, [28, 58, 80, 64, 81, 62, 29], ⟨68, true, (34111/200000)⟩⟩, ⟨.polynomial 83, [43, 38, 28, 75, 85, 34, 55], ⟨79, true, (149873/1000000)⟩⟩, ⟨.polynomial 33, [5, 84, 78], ⟨24, true, (9617/20000)⟩⟩, ⟨.polynomial 89, [0, 29, 56], ⟨29, true, (178433/1000000)⟩⟩, ⟨.polynomial 84, [86, 3, 68], ⟨48, true, (71311/200000)⟩⟩, ⟨.polynomial 37, [10, 79, 73], ⟨239, true, (361541/1000000)⟩⟩, ⟨.polynomial 38, [82, 6, 20], ⟨245, true, (419541/1000000)⟩⟩, ⟨.polynomial 71, [47, 14, 11], ⟨124, true, (362111/500000)⟩⟩]
def state50 : List Endpoint := [⟨124, true, (362111/500000)⟩, ⟨245, true, (419541/1000000)⟩, ⟨239, true, (361541/1000000)⟩, ⟨48, true, (71311/200000)⟩, ⟨29, true, (178433/1000000)⟩, ⟨24, true, (9617/20000)⟩, ⟨79, true, (149873/1000000)⟩, ⟨68, true, (34111/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 39, [84, 10, 73], ⟨247, true, (46383/125000)⟩⟩, ⟨.polynomial 72, [0, 62, 42], ⟨279, false, (34673/200000)⟩⟩, ⟨.polynomial 72, [1, 84, 43], ⟨249, true, (11923/15625)⟩⟩, ⟨.polynomial 72, [2, 64, 85], ⟨479, false, (379373/1000000)⟩⟩, ⟨.polynomial 66, [19, 14, 73], ⟨126, true, (440673/1000000)⟩⟩, ⟨.polynomial 41, [26, 83, 27], ⟨345, true, (168813/500000)⟩⟩, ⟨.polynomial 90, [64, 83, 18], ⟨347, false, (498711/1000000)⟩⟩, ⟨.polynomial 42, [28, 23, 80], ⟨347, true, (174619/500000)⟩⟩]
def state51 : List Endpoint := [⟨347, true, (174619/500000)⟩, ⟨347, false, (498711/1000000)⟩, ⟨345, true, (168813/500000)⟩, ⟨126, true, (440673/1000000)⟩, ⟨479, false, (379373/1000000)⟩, ⟨249, true, (11923/15625)⟩, ⟨279, false, (34673/200000)⟩, ⟨247, true, (46383/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 43, [85, 24, 77], ⟨136, true, (330049/1000000)⟩⟩, ⟨.polynomial 85, [12, 74], ⟨248, true, (31491/200000)⟩⟩, ⟨.polynomial 46, [12, 64], ⟨123, true, (9789/50000)⟩⟩, ⟨.polynomial 47, [3, 70], ⟨357, true, (51929/250000)⟩⟩, ⟨.polynomial 49, [6], ⟨135, false, (331187/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [78, 97, 103, 24, 49, 14], ⟨456, true, (132747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 2, 102, 23, 101, 40, 85], ⟨179, true, (119653/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [77, 35, 10, 99, 40, 96], ⟨346, true, (56221/500000)⟩⟩]
def state52 : List Endpoint := [⟨346, true, (56221/500000)⟩, ⟨179, true, (119653/1000000)⟩, ⟨456, true, (132747/1000000)⟩, ⟨135, false, (331187/500000)⟩, ⟨357, true, (51929/250000)⟩, ⟨123, true, (9789/50000)⟩, ⟨248, true, (31491/200000)⟩, ⟨136, true, (330049/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 36, 11, 100, 101, 96, 43], ⟨368, true, (1633/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [79, 29, 32, 16, 79], ⟨127, false, (131631/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [80, 30, 33, 17, 103, 98, 45], ⟨378, true, (121591/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, false⟩, [49, 92, 29, 103, 81, 1], ⟨126, false, (539781/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, false⟩, [50, 93, 30, 104, 81, 18], ⟨269, false, (132909/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, false⟩, [51, 94, 31, 105, 10, 79, 63], ⟨136, false, (459751/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [52, 95, 32, 106, 22, 34], ⟨146, true, (188643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [53, 96, 33, 107, 20, 64], ⟨469, true, (218801/1000000)⟩⟩]
def state53 : List Endpoint := [⟨469, true, (218801/1000000)⟩, ⟨146, true, (188643/1000000)⟩, ⟨136, false, (459751/1000000)⟩, ⟨269, false, (132909/250000)⟩, ⟨126, false, (539781/1000000)⟩, ⟨378, true, (121591/500000)⟩, ⟨127, false, (131631/500000)⟩, ⟨368, true, (1633/12500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨469, true, (218801/1000000)⟩, ⟨146, true, (188643/1000000)⟩, ⟨136, false, (459751/1000000)⟩, ⟨269, false, (132909/250000)⟩, ⟨126, false, (539781/1000000)⟩, ⟨378, true, (121591/500000)⟩, ⟨368, true, (1633/12500)⟩, ⟨346, true, (56221/500000)⟩, ⟨179, true, (119653/1000000)⟩, ⟨456, true, (132747/1000000)⟩, ⟨135, false, (331187/500000)⟩, ⟨357, true, (51929/250000)⟩, ⟨123, true, (9789/50000)⟩, ⟨248, true, (31491/200000)⟩, ⟨136, true, (330049/1000000)⟩, ⟨347, false, (498711/1000000)⟩, ⟨479, false, (379373/1000000)⟩, ⟨249, true, (11923/15625)⟩, ⟨247, true, (46383/125000)⟩, ⟨245, true, (419541/1000000)⟩, ⟨239, true, (361541/1000000)⟩, ⟨29, true, (178433/1000000)⟩, ⟨24, true, (9617/20000)⟩, ⟨79, true, (149873/1000000)⟩, ⟨256, true, (24263/125000)⟩, ⟨267, true, (23133/125000)⟩, ⟨147, true, (191467/1000000)⟩, ⟨127, true, (162609/1000000)⟩, ⟨367, true, (144049/1000000)⟩, ⟨157, true, (21743/125000)⟩, ⟨149, true, (197029/1000000)⟩, ⟨359, true, (2803/10000)⟩, ⟨234, true, (37829/250000)⟩, ⟨259, true, (339777/1000000)⟩, ⟨247, false, (451429/1000000)⟩, ⟨16, true, (4971/15625)⟩, ⟨679, true, (77797/500000)⟩, ⟨269, true, (44027/100000)⟩, ⟨579, true, (153777/1000000)⟩, ⟨479, true, (4672/15625)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 23, 25, 26, 28, 29, 30, 32, 34, 36, 39, 40, 41, 42, 43, 49, 53, 54, 57, 62, 63, 64, 65, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [34, 60, 25, 71, 33, 61, 38], ⟨569, true, (156359/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [50, 1, 38, 72, 51, 31], ⟨146, false, (140977/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [51, 41, 71, 20, 34, 22], ⟨237, true, (175741/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,1, false⟩, [7, 59, 28, 30, 15, 5], ⟨137, false, (189183/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [8, 60, 29, 31, 23, 66, 13], ⟨457, true, (26373/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [9, 61, 30, 32, 22, 35, 5], ⟨479, true, (37639/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [10, 62, 31, 33, 39, 64, 5], ⟨579, true, (38651/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [10, 43, 76, 32, 86, 42, 81], ⟨17, true, (4137/31250)⟩⟩]
def state54 : List Endpoint := [⟨17, true, (4137/31250)⟩, ⟨579, true, (38651/250000)⟩, ⟨479, true, (37639/125000)⟩, ⟨457, true, (26373/125000)⟩, ⟨137, false, (189183/1000000)⟩, ⟨237, true, (175741/1000000)⟩, ⟨146, false, (140977/500000)⟩, ⟨569, true, (156359/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [55, 17, 73, 15, 28, 25, 41], ⟨269, true, (110427/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [56, 18, 74, 16, 72, 3, 2], ⟨679, true, (156397/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [25, 70, 38, 17, 76, 72, 39], ⟨156, true, (263067/1000000)⟩⟩, ⟨.polynomial 2, [87, 86, 6], ⟨45, true, (49623/125000)⟩⟩, ⟨.polynomial 51, [88, 4, 38], ⟨14, true, (416851/1000000)⟩⟩, ⟨.polynomial 86, [89, 36, 7], ⟨49, true, (108797/200000)⟩⟩, ⟨.polynomial 52, [6, 87, 70], ⟨16, true, (19899/62500)⟩⟩, ⟨.polynomial 75, [12, 84, 78], ⟨239, true, (361741/1000000)⟩⟩]
def state55 : List Endpoint := [⟨239, true, (361741/1000000)⟩, ⟨16, true, (19899/62500)⟩, ⟨49, true, (108797/200000)⟩, ⟨14, true, (416851/1000000)⟩, ⟨45, true, (49623/125000)⟩, ⟨156, true, (263067/1000000)⟩, ⟨679, true, (156397/1000000)⟩, ⟨269, true, (110427/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 53, [87, 40, 25], ⟨245, true, (419851/1000000)⟩⟩, ⟨.polynomial 76, [35, 44, 43], ⟨124, true, (36257/50000)⟩⟩, ⟨.polynomial 67, [36, 87, 12], ⟨249, true, (95647/125000)⟩⟩, ⟨.polynomial 67, [68, 88, 13], ⟨247, false, (17973/40000)⟩⟩, ⟨.polynomial 55, [90, 89, 13], ⟨259, true, (85151/250000)⟩⟩, ⟨.polynomial 56, [28, 86, 30], ⟨345, true, (338189/1000000)⟩⟩, ⟨.polynomial 77, [29, 50, 82], ⟨347, true, (349491/1000000)⟩⟩, ⟨.polynomial 57, [88, 29, 80], ⟨358, true, (1979/6250)⟩⟩]
def state56 : List Endpoint := [⟨358, true, (1979/6250)⟩, ⟨347, true, (349491/1000000)⟩, ⟨345, true, (338189/1000000)⟩, ⟨259, true, (85151/250000)⟩, ⟨247, false, (17973/40000)⟩, ⟨249, true, (95647/125000)⟩, ⟨124, true, (36257/50000)⟩, ⟨245, true, (419851/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 4, [88, 29, 78], ⟨138, true, (214591/500000)⟩⟩, ⟨.polynomial 58, [89, 88, 33], ⟨139, true, (305653/1000000)⟩⟩, ⟨.polynomial 92, [27, 85, 81], ⟨148, true, (374643/1000000)⟩⟩, ⟨.polynomial 5, [16, 84, 82], ⟨158, true, (449067/1000000)⟩⟩, ⟨.polynomial 87, [100, 9, 12, 41, 76], ⟨234, true, (151901/1000000)⟩⟩, ⟨.polynomial 59, [101, 60, 13, 5, 70], ⟨235, true, (249323/1000000)⟩⟩, ⟨.polynomial 14, [18, 101, 107, 13, 82], ⟨456, true, (132983/1000000)⟩⟩, ⟨.polynomial 16, [2, 32, 102, 99, 81], ⟨346, true, (112857/1000000)⟩⟩]
def state57 : List Endpoint := [⟨346, true, (112857/1000000)⟩, ⟨456, true, (132983/1000000)⟩, ⟨235, true, (249323/1000000)⟩, ⟨234, true, (151901/1000000)⟩, ⟨158, true, (449067/1000000)⟩, ⟨148, true, (374643/1000000)⟩, ⟨139, true, (305653/1000000)⟩, ⟨138, true, (214591/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨346, true, (112857/1000000)⟩, ⟨456, true, (132983/1000000)⟩, ⟨235, true, (249323/1000000)⟩, ⟨234, true, (151901/1000000)⟩, ⟨158, true, (449067/1000000)⟩, ⟨148, true, (374643/1000000)⟩, ⟨139, true, (305653/1000000)⟩, ⟨138, true, (214591/500000)⟩, ⟨347, true, (349491/1000000)⟩, ⟨345, true, (338189/1000000)⟩, ⟨259, true, (85151/250000)⟩, ⟨247, false, (17973/40000)⟩, ⟨249, true, (95647/125000)⟩, ⟨124, true, (36257/50000)⟩, ⟨239, true, (361741/1000000)⟩, ⟨16, true, (19899/62500)⟩, ⟨49, true, (108797/200000)⟩, ⟨14, true, (416851/1000000)⟩, ⟨45, true, (49623/125000)⟩, ⟨679, true, (156397/1000000)⟩, ⟨269, true, (110427/250000)⟩, ⟨579, true, (38651/250000)⟩, ⟨479, true, (37639/125000)⟩, ⟨137, false, (189183/1000000)⟩, ⟨146, false, (140977/500000)⟩, ⟨569, true, (156359/1000000)⟩, ⟨269, false, (132909/250000)⟩, ⟨179, true, (119653/1000000)⟩, ⟨135, false, (331187/500000)⟩, ⟨357, true, (51929/250000)⟩, ⟨136, true, (330049/1000000)⟩, ⟨479, false, (379373/1000000)⟩, ⟨247, true, (46383/125000)⟩, ⟨29, true, (178433/1000000)⟩, ⟨24, true, (9617/20000)⟩, ⟨147, true, (191467/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 25, 26, 28, 30, 31, 35, 40, 42, 43, 46, 48, 50, 53, 54, 58, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 93, [3, 5, 13, 63, 42], ⟨248, true, (39693/250000)⟩⟩, ⟨.polynomial 88, [14, 57, 68, 36, 12], ⟨146, true, (47429/250000)⟩⟩, ⟨.polynomial 60, [11, 56, 64, 59, 38], ⟨359, true, (280713/1000000)⟩⟩, ⟨.polynomial 17, [67, 57, 9, 61, 31], ⟨149, true, (197493/1000000)⟩⟩, ⟨.polynomial 19, [66, 54, 64, 8, 43], ⟨157, true, (174061/1000000)⟩⟩, ⟨.polynomial 91, [5, 57, 35, 61, 29], ⟨367, true, (18261/125000)⟩⟩, ⟨.polynomial 94, [38, 65, 71, 14, 37], ⟨237, true, (176637/1000000)⟩⟩, ⟨.polynomial 69, [39, 34, 72, 42, 38], ⟨127, true, (2562/15625)⟩⟩]
def state58 : List Endpoint := [⟨127, true, (2562/15625)⟩, ⟨237, true, (176637/1000000)⟩, ⟨367, true, (18261/125000)⟩, ⟨157, true, (174061/1000000)⟩, ⟨149, true, (197493/1000000)⟩, ⟨359, true, (280713/1000000)⟩, ⟨146, true, (47429/250000)⟩, ⟨248, true, (39693/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 61, [41, 4, 78, 20, 55], ⟨129, true, (7603/50000)⟩⟩, ⟨.polynomial 63, [7, 74, 61, 21, 65, 0, 35], ⟨147, true, (193641/1000000)⟩⟩, ⟨.polynomial 24, [44, 71, 77, 84, 83, 12, 53], ⟨26, true, (147573/500000)⟩⟩, ⟨.polynomial 26, [78, 40, 67, 13, 43, 72, 54], ⟨267, true, (11611/62500)⟩⟩, ⟨.polynomial 27, [15, 37, 24, 73, 26, 13, 53], ⟨256, true, (195171/1000000)⟩⟩, ⟨.polynomial 83, [47, 40, 30, 78, 88, 35, 59], ⟨79, true, (2352/15625)⟩⟩, ⟨.polynomial 33, [3, 87, 81], ⟨24, true, (240573/500000)⟩⟩, ⟨.polynomial 89, [0, 31, 60], ⟨29, true, (90847/500000)⟩⟩]
def state59 : List Endpoint := [⟨29, true, (90847/500000)⟩, ⟨24, true, (240573/500000)⟩, ⟨79, true, (2352/15625)⟩, ⟨256, true, (195171/1000000)⟩, ⟨267, true, (11611/62500)⟩, ⟨26, true, (147573/500000)⟩, ⟨147, true, (193641/1000000)⟩, ⟨129, true, (7603/50000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 37, [9, 81, 75], ⟨239, true, (362637/1000000)⟩⟩, ⟨.polynomial 38, [84, 4, 18], ⟨245, true, (210577/500000)⟩⟩, ⟨.polynomial 71, [50, 10, 8], ⟨124, true, (728673/1000000)⟩⟩, ⟨.polynomial 39, [86, 7, 75], ⟨247, true, (5809/15625)⟩⟩, ⟨.polynomial 72, [0, 65, 42], ⟨279, false, (170549/1000000)⟩⟩, ⟨.polynomial 72, [1, 86, 43], ⟨249, true, (11967/15625)⟩⟩, ⟨.polynomial 72, [2, 67, 87], ⟨479, false, (378661/1000000)⟩⟩, ⟨.polynomial 66, [15, 11, 75], ⟨126, true, (55343/125000)⟩⟩]
def state60 : List Endpoint := [⟨126, true, (55343/125000)⟩, ⟨479, false, (378661/1000000)⟩, ⟨249, true, (11967/15625)⟩, ⟨279, false, (170549/1000000)⟩, ⟨247, true, (5809/15625)⟩, ⟨124, true, (728673/1000000)⟩, ⟨245, true, (210577/500000)⟩, ⟨239, true, (362637/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 41, [24, 85, 25], ⟨345, true, (8471/25000)⟩⟩, ⟨.polynomial 90, [67, 85, 15], ⟨347, false, (496537/1000000)⟩⟩, ⟨.polynomial 42, [26, 20, 82], ⟨347, true, (70389/200000)⟩⟩, ⟨.polynomial 43, [87, 21, 79], ⟨136, true, (41511/125000)⟩⟩, ⟨.polynomial 46, [11, 66], ⟨123, true, (98187/500000)⟩⟩, ⟨.polynomial 47, [2, 72], ⟨357, true, (104663/500000)⟩⟩, ⟨.polynomial 49, [5], ⟨135, false, (16529/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [79, 98, 104, 20, 49, 13], ⟨456, true, (26639/200000)⟩⟩]
def state61 : List Endpoint := [⟨456, true, (26639/200000)⟩, ⟨135, false, (16529/25000)⟩, ⟨357, true, (104663/500000)⟩, ⟨123, true, (98187/500000)⟩, ⟨136, true, (41511/125000)⟩, ⟨347, true, (70389/200000)⟩, ⟨347, false, (496537/1000000)⟩, ⟨345, true, (8471/25000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [78, 30, 8, 99, 35, 96], ⟨346, true, (22611/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [79, 31, 9, 100, 101, 96, 40], ⟨368, true, (6543/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [80, 24, 26, 14, 80], ⟨127, false, (32547/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [81, 25, 27, 15, 103, 98, 42], ⟨378, true, (4887/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, false⟩, [47, 92, 24, 103, 82, 1], ⟨126, false, (107569/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, false⟩, [48, 93, 25, 104, 82, 16], ⟨269, false, (529593/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, false⟩, [49, 94, 26, 105, 9, 80, 61], ⟨136, false, (45749/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [50, 95, 27, 106, 20, 29], ⟨146, true, (190897/1000000)⟩⟩]
def state62 : List Endpoint := [⟨146, true, (190897/1000000)⟩, ⟨136, false, (45749/100000)⟩, ⟨269, false, (529593/1000000)⟩, ⟨126, false, (107569/200000)⟩, ⟨378, true, (4887/20000)⟩, ⟨127, false, (32547/125000)⟩, ⟨368, true, (6543/50000)⟩, ⟨346, true, (22611/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨146, true, (190897/1000000)⟩, ⟨136, false, (45749/100000)⟩, ⟨269, false, (529593/1000000)⟩, ⟨126, false, (107569/200000)⟩, ⟨378, true, (4887/20000)⟩, ⟨368, true, (6543/50000)⟩, ⟨346, true, (22611/200000)⟩, ⟨456, true, (26639/200000)⟩, ⟨135, false, (16529/25000)⟩, ⟨357, true, (104663/500000)⟩, ⟨123, true, (98187/500000)⟩, ⟨136, true, (41511/125000)⟩, ⟨347, false, (496537/1000000)⟩, ⟨479, false, (378661/1000000)⟩, ⟨249, true, (11967/15625)⟩, ⟨247, true, (5809/15625)⟩, ⟨245, true, (210577/500000)⟩, ⟨239, true, (362637/1000000)⟩, ⟨29, true, (90847/500000)⟩, ⟨24, true, (240573/500000)⟩, ⟨79, true, (2352/15625)⟩, ⟨256, true, (195171/1000000)⟩, ⟨267, true, (11611/62500)⟩, ⟨147, true, (193641/1000000)⟩, ⟨127, true, (2562/15625)⟩, ⟨367, true, (18261/125000)⟩, ⟨157, true, (174061/1000000)⟩, ⟨149, true, (197493/1000000)⟩, ⟨359, true, (280713/1000000)⟩, ⟨248, true, (39693/250000)⟩, ⟨139, true, (305653/1000000)⟩, ⟨259, true, (85151/250000)⟩, ⟨247, false, (17973/40000)⟩, ⟨16, true, (19899/62500)⟩, ⟨679, true, (156397/1000000)⟩, ⟨269, true, (110427/250000)⟩, ⟨579, true, (38651/250000)⟩, ⟨479, true, (37639/125000)⟩, ⟨179, true, (119653/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 35, 36, 37, 39, 46, 50, 51, 55, 59, 60, 61, 62, 67, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [32, 59, 22, 70, 14, 37], ⟨469, true, (55211/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [33, 60, 23, 71, 32, 61, 37], ⟨569, true, (78499/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [50, 1, 37, 72, 51, 29], ⟨146, false, (56099/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,1, false⟩, [6, 58, 25, 27, 13, 4], ⟨137, false, (186409/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [7, 59, 26, 28, 20, 65, 11], ⟨457, true, (6621/31250)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [8, 60, 27, 29, 19, 32, 4], ⟨479, true, (151447/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [9, 61, 28, 30, 37, 63, 4], ⟨579, true, (38831/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [9, 41, 75, 29, 85, 40, 80], ⟨17, true, (66289/500000)⟩⟩]
def state63 : List Endpoint := [⟨17, true, (66289/500000)⟩, ⟨579, true, (38831/250000)⟩, ⟨479, true, (151447/500000)⟩, ⟨457, true, (6621/31250)⟩, ⟨137, false, (186409/1000000)⟩, ⟨146, false, (56099/200000)⟩, ⟨569, true, (78499/500000)⟩, ⟨469, true, (55211/250000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [54, 15, 72, 14, 25, 22, 39], ⟨269, true, (443091/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [55, 16, 73, 15, 71, 3, 2], ⟨679, true, (39271/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [22, 69, 35, 16, 75, 71, 36], ⟨156, true, (131847/500000)⟩⟩, ⟨.polynomial 2, [86, 85, 6], ⟨45, true, (24867/62500)⟩⟩, ⟨.polynomial 86, [87, 32, 6], ⟨49, true, (273211/500000)⟩⟩, ⟨.polynomial 52, [5, 85, 68], ⟨16, true, (159289/500000)⟩⟩, ⟨.polynomial 53, [84, 35, 21], ⟨245, true, (210683/500000)⟩⟩, ⟨.polynomial 76, [30, 39, 38], ⟨124, true, (145877/200000)⟩⟩]
def state64 : List Endpoint := [⟨124, true, (145877/200000)⟩, ⟨245, true, (210683/500000)⟩, ⟨16, true, (159289/500000)⟩, ⟨49, true, (273211/500000)⟩, ⟨45, true, (24867/62500)⟩, ⟨156, true, (131847/500000)⟩, ⟨679, true, (39271/250000)⟩, ⟨269, true, (443091/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 67, [31, 84, 10], ⟨249, true, (76767/100000)⟩⟩, ⟨.polynomial 67, [65, 85, 11], ⟨247, false, (447543/1000000)⟩⟩, ⟨.polynomial 55, [87, 86, 11], ⟨259, true, (85331/250000)⟩⟩, ⟨.polynomial 56, [25, 83, 26], ⟨345, true, (1357/4000)⟩⟩, ⟨.polynomial 77, [26, 45, 79], ⟨347, true, (352143/1000000)⟩⟩, ⟨.polynomial 57, [85, 26, 77], ⟨358, true, (15843/50000)⟩⟩, ⟨.polynomial 4, [85, 26, 75], ⟨138, true, (8607/20000)⟩⟩, ⟨.polynomial 92, [23, 81, 77], ⟨148, true, (376897/1000000)⟩⟩]
def state65 : List Endpoint := [⟨148, true, (376897/1000000)⟩, ⟨138, true, (8607/20000)⟩, ⟨358, true, (15843/50000)⟩, ⟨347, true, (352143/1000000)⟩, ⟨345, true, (1357/4000)⟩, ⟨259, true, (85331/250000)⟩, ⟨247, false, (447543/1000000)⟩, ⟨249, true, (76767/100000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 5, [13, 80, 78], ⟨158, true, (224847/500000)⟩⟩, ⟨.polynomial 87, [96, 8, 42, 54, 72], ⟨234, true, (152909/1000000)⟩⟩, ⟨.polynomial 59, [97, 54, 43, 4, 66], ⟨235, true, (62509/250000)⟩⟩, ⟨.polynomial 14, [15, 97, 103, 12, 78], ⟨456, true, (66687/500000)⟩⟩, ⟨.polynomial 16, [2, 28, 98, 95, 77], ⟨346, true, (22701/200000)⟩⟩, ⟨.polynomial 93, [3, 5, 13, 95, 74], ⟨248, true, (80099/500000)⟩⟩, ⟨.polynomial 88, [14, 89, 100, 53, 12], ⟨146, true, (38361/200000)⟩⟩, ⟨.polynomial 60, [11, 88, 96, 91, 70], ⟨359, true, (70259/250000)⟩⟩]
def state66 : List Endpoint := [⟨359, true, (70259/250000)⟩, ⟨146, true, (38361/200000)⟩, ⟨248, true, (80099/500000)⟩, ⟨346, true, (22701/200000)⟩, ⟨456, true, (66687/500000)⟩, ⟨235, true, (62509/250000)⟩, ⟨234, true, (152909/1000000)⟩, ⟨158, true, (224847/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨359, true, (70259/250000)⟩, ⟨146, true, (38361/200000)⟩, ⟨248, true, (80099/500000)⟩, ⟨346, true, (22701/200000)⟩, ⟨456, true, (66687/500000)⟩, ⟨235, true, (62509/250000)⟩, ⟨234, true, (152909/1000000)⟩, ⟨158, true, (224847/500000)⟩, ⟨138, true, (8607/20000)⟩, ⟨347, true, (352143/1000000)⟩, ⟨345, true, (1357/4000)⟩, ⟨259, true, (85331/250000)⟩, ⟨247, false, (447543/1000000)⟩, ⟨249, true, (76767/100000)⟩, ⟨16, true, (159289/500000)⟩, ⟨49, true, (273211/500000)⟩, ⟨45, true, (24867/62500)⟩, ⟨679, true, (39271/250000)⟩, ⟨269, true, (443091/1000000)⟩, ⟨579, true, (38831/250000)⟩, ⟨479, true, (151447/500000)⟩, ⟨137, false, (186409/1000000)⟩, ⟨146, false, (56099/200000)⟩, ⟨569, true, (78499/500000)⟩, ⟨269, false, (529593/1000000)⟩, ⟨135, false, (16529/25000)⟩, ⟨357, true, (104663/500000)⟩, ⟨136, true, (41511/125000)⟩, ⟨479, false, (378661/1000000)⟩, ⟨247, true, (5809/15625)⟩, ⟨239, true, (362637/1000000)⟩, ⟨29, true, (90847/500000)⟩, ⟨24, true, (240573/500000)⟩, ⟨147, true, (193641/1000000)⟩, ⟨139, true, (305653/1000000)⟩, ⟨179, true, (119653/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨139, false, (9380546931/20000000000)⟩, ⟨138, false, (5527373717/10000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 18, 19, 20, 22, 23, 25, 26, 28, 29, 30, 34, 40, 41, 43, 45, 47, 49, 50, 51, 55, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 17, [64, 54, 34, 58, 25], ⟨149, true, (39571/200000)⟩⟩, ⟨.polynomial 19, [63, 51, 61, 8, 40], ⟨157, true, (87083/500000)⟩⟩, ⟨.polynomial 91, [5, 54, 29, 58, 24], ⟨367, true, (147739/1000000)⟩⟩, ⟨.polynomial 94, [32, 62, 68, 12, 31], ⟨237, true, (44449/250000)⟩⟩, ⟨.polynomial 69, [33, 39, 69, 37, 32], ⟨127, true, (41259/250000)⟩⟩, ⟨.polynomial 61, [36, 4, 75, 18, 52], ⟨129, true, (76703/500000)⟩⟩, ⟨.polynomial 63, [7, 71, 58, 19, 62, 0, 30], ⟨147, true, (195429/1000000)⟩⟩, ⟨.polynomial 24, [39, 68, 74, 81, 80, 12, 50], ⟨26, true, (73843/250000)⟩⟩]
def state67 : List Endpoint := [⟨26, true, (73843/250000)⟩, ⟨147, true, (195429/1000000)⟩, ⟨129, true, (76703/500000)⟩, ⟨127, true, (41259/250000)⟩, ⟨237, true, (44449/250000)⟩, ⟨367, true, (147739/1000000)⟩, ⟨157, true, (87083/500000)⟩, ⟨149, true, (39571/200000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 26, [75, 34, 64, 13, 37, 69, 51], ⟨267, true, (186457/1000000)⟩⟩, ⟨.polynomial 27, [15, 32, 22, 70, 39, 13, 50], ⟨256, true, (196193/1000000)⟩⟩, ⟨.polynomial 70, [20, 62, 68, 7, 72, 66, 52], ⟨567, true, (75353/500000)⟩⟩, ⟨.polynomial 33, [3, 84, 78], ⟨24, true, (120343/250000)⟩⟩, ⟨.polynomial 89, [0, 27, 57], ⟨29, true, (184357/1000000)⟩⟩, ⟨.polynomial 37, [9, 78, 72], ⟨239, true, (90949/250000)⟩⟩, ⟨.polynomial 38, [81, 4, 18], ⟨245, true, (422567/1000000)⟩⟩, ⟨.polynomial 71, [44, 10, 8], ⟨124, true, (732241/1000000)⟩⟩]
def state68 : List Endpoint := [⟨124, true, (732241/1000000)⟩, ⟨245, true, (422567/1000000)⟩, ⟨239, true, (90949/250000)⟩, ⟨29, true, (184357/1000000)⟩, ⟨24, true, (120343/250000)⟩, ⟨567, true, (75353/500000)⟩, ⟨256, true, (196193/1000000)⟩, ⟨267, true, (186457/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 39, [83, 7, 72], ⟨247, true, (372457/1000000)⟩⟩, ⟨.polynomial 72, [0, 62, 37], ⟨279, false, (84043/500000)⟩⟩, ⟨.polynomial 72, [1, 83, 38], ⟨249, true, (768351/1000000)⟩⟩, ⟨.polynomial 72, [2, 64, 84], ⟨479, false, (18899/50000)⟩⟩, ⟨.polynomial 66, [15, 11, 72], ⟨126, true, (444493/1000000)⟩⟩, ⟨.polynomial 41, [24, 82, 25], ⟨345, true, (339879/1000000)⟩⟩, ⟨.polynomial 42, [25, 19, 78], ⟨347, true, (88561/250000)⟩⟩, ⟨.polynomial 95, [48, 63, 31], ⟨158, false, (8067/12500)⟩⟩]
def state69 : List Endpoint := [⟨158, false, (8067/12500)⟩, ⟨347, true, (88561/250000)⟩, ⟨345, true, (339879/1000000)⟩, ⟨126, true, (444493/1000000)⟩, ⟨479, false, (18899/50000)⟩, ⟨249, true, (768351/1000000)⟩, ⟨279, false, (84043/500000)⟩, ⟨247, true, (372457/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 43, [84, 21, 76], ⟨136, true, (333739/1000000)⟩⟩, ⟨.polynomial 46, [11, 63], ⟨123, true, (197001/1000000)⟩⟩, ⟨.polynomial 47, [3, 69], ⟨357, true, (210693/1000000)⟩⟩, ⟨.polynomial 49, [5], ⟨135, false, (660121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [76, 95, 101, 20, 44, 13], ⟨456, true, (13357/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [75, 30, 8, 96, 35, 93], ⟨346, true, (113673/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 31, 9, 97, 98, 93, 38], ⟨368, true, (8187/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [77, 24, 26, 14, 77], ⟨127, false, (257907/1000000)⟩⟩]
def state70 : List Endpoint := [⟨127, false, (257907/1000000)⟩, ⟨368, true, (8187/62500)⟩, ⟨346, true, (113673/1000000)⟩, ⟨456, true, (13357/100000)⟩, ⟨135, false, (660121/1000000)⟩, ⟨357, true, (210693/1000000)⟩, ⟨123, true, (197001/1000000)⟩, ⟨136, true, (333739/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [78, 25, 27, 15, 100, 95, 40], ⟨378, true, (122577/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, false⟩, [45, 89, 24, 100, 79, 1], ⟨126, false, (107237/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, false⟩, [46, 90, 25, 101, 79, 16], ⟨269, false, (527831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, false⟩, [47, 91, 26, 102, 9, 77, 56], ⟨136, false, (227743/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [48, 92, 27, 103, 20, 29], ⟨146, true, (19277/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [49, 93, 28, 104, 18, 57], ⟨469, true, (111303/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [50, 94, 29, 105, 49, 95, 57], ⟨569, true, (157553/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [84, 1, 57, 106, 85, 38], ⟨146, false, (279101/1000000)⟩⟩]
def state71 : List Endpoint := [⟨146, false, (279101/1000000)⟩, ⟨569, true, (157553/1000000)⟩, ⟨469, true, (111303/500000)⟩, ⟨146, true, (19277/100000)⟩, ⟨136, false, (227743/500000)⟩, ⟨269, false, (527831/1000000)⟩, ⟨126, false, (107237/200000)⟩, ⟨378, true, (122577/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨146, false, (279101/1000000)⟩, ⟨569, true, (157553/1000000)⟩, ⟨469, true, (111303/500000)⟩, ⟨146, true, (19277/100000)⟩, ⟨136, false, (227743/500000)⟩, ⟨269, false, (527831/1000000)⟩, ⟨126, false, (107237/200000)⟩, ⟨378, true, (122577/500000)⟩, ⟨368, true, (8187/62500)⟩, ⟨346, true, (113673/1000000)⟩, ⟨456, true, (13357/100000)⟩, ⟨135, false, (660121/1000000)⟩, ⟨357, true, (210693/1000000)⟩, ⟨136, true, (333739/1000000)⟩, ⟨158, false, (8067/12500)⟩, ⟨126, true, (444493/1000000)⟩, ⟨479, false, (18899/50000)⟩, ⟨249, true, (768351/1000000)⟩, ⟨247, true, (372457/1000000)⟩, ⟨245, true, (422567/1000000)⟩, ⟨239, true, (90949/250000)⟩, ⟨29, true, (184357/1000000)⟩, ⟨24, true, (120343/250000)⟩, ⟨567, true, (75353/500000)⟩, ⟨256, true, (196193/1000000)⟩, ⟨267, true, (186457/1000000)⟩, ⟨147, true, (195429/1000000)⟩, ⟨127, true, (41259/250000)⟩, ⟨237, true, (44449/250000)⟩, ⟨367, true, (147739/1000000)⟩, ⟨157, true, (87083/500000)⟩, ⟨149, true, (39571/200000)⟩, ⟨359, true, (70259/250000)⟩, ⟨248, true, (80099/500000)⟩, ⟨235, true, (62509/250000)⟩, ⟨259, true, (85331/250000)⟩, ⟨16, true, (159289/500000)⟩, ⟨679, true, (39271/250000)⟩, ⟨139, true, (305653/1000000)⟩, ⟨179, true, (119653/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨358, false, (8291/20000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 36, 37, 38, 39, 40, 42, 45, 51, 54, 57, 74, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [6, 54, 25, 27, 19, 60, 10], ⟨457, true, (106323/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [7, 55, 26, 28, 18, 32, 3], ⟨479, true, (38053/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [8, 56, 27, 29, 37, 58, 3], ⟨579, true, (7797/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [8, 40, 70, 28, 80, 39, 75], ⟨17, true, (26549/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [49, 14, 67, 13, 65, 2, 1], ⟨679, true, (157689/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [16, 35, 67, 17, 47, 19], ⟨578, false, (493543/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [0, 57, 61, 29, 40, 34, 76], ⟨236, true, (138569/1000000)⟩⟩, ⟨.polynomial 2, [81, 80, 6], ⟨45, true, (199323/500000)⟩⟩]
def state72 : List Endpoint := [⟨45, true, (199323/500000)⟩, ⟨236, true, (138569/1000000)⟩, ⟨578, false, (493543/1000000)⟩, ⟨679, true, (157689/1000000)⟩, ⟨17, true, (26549/200000)⟩, ⟨579, true, (7797/50000)⟩, ⟨479, true, (38053/125000)⟩, ⟨457, true, (106323/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 52, [4, 79, 62], ⟨16, true, (63749/200000)⟩⟩, ⟨.polynomial 53, [78, 33, 19], ⟨245, true, (422763/1000000)⟩⟩, ⟨.polynomial 76, [28, 37, 36], ⟨124, true, (366461/500000)⟩⟩, ⟨.polynomial 67, [29, 78, 9], ⟨249, true, (769881/1000000)⟩⟩, ⟨.polynomial 67, [59, 79, 10], ⟨247, false, (446013/1000000)⟩⟩, ⟨.polynomial 55, [81, 80, 10], ⟨259, true, (17097/50000)⟩⟩, ⟨.polynomial 56, [23, 77, 24], ⟨345, true, (340243/1000000)⟩⟩, ⟨.polynomial 77, [24, 44, 73], ⟨347, true, (88603/250000)⟩⟩]
def state73 : List Endpoint := [⟨347, true, (88603/250000)⟩, ⟨345, true, (340243/1000000)⟩, ⟨259, true, (17097/50000)⟩, ⟨247, false, (446013/1000000)⟩, ⟨249, true, (769881/1000000)⟩, ⟨124, true, (366461/500000)⟩, ⟨245, true, (422763/1000000)⟩, ⟨16, true, (63749/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 57, [79, 24, 71], ⟨358, true, (4953/15625)⟩⟩, ⟨.polynomial 4, [79, 24, 69], ⟨138, true, (215577/500000)⟩⟩, ⟨.polynomial 92, [21, 75, 71], ⟨148, true, (37877/100000)⟩⟩, ⟨.polynomial 87, [89, 7, 39, 52, 65], ⟨234, true, (76993/500000)⟩⟩, ⟨.polynomial 59, [90, 52, 40, 3, 61], ⟨235, true, (125413/500000)⟩⟩, ⟨.polynomial 14, [13, 90, 96, 11, 71], ⟨456, true, (4179/31250)⟩⟩, ⟨.polynomial 16, [2, 25, 91, 88, 70], ⟨346, true, (114103/1000000)⟩⟩, ⟨.polynomial 88, [12, 81, 92, 49, 10], ⟨146, true, (96787/500000)⟩⟩]
def state74 : List Endpoint := [⟨146, true, (96787/500000)⟩, ⟨346, true, (114103/1000000)⟩, ⟨456, true, (4179/31250)⟩, ⟨235, true, (125413/500000)⟩, ⟨234, true, (76993/500000)⟩, ⟨148, true, (37877/100000)⟩, ⟨138, true, (215577/500000)⟩, ⟨358, true, (4953/15625)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨146, true, (96787/500000)⟩, ⟨346, true, (114103/1000000)⟩, ⟨456, true, (4179/31250)⟩, ⟨235, true, (125413/500000)⟩, ⟨234, true, (76993/500000)⟩, ⟨148, true, (37877/100000)⟩, ⟨138, true, (215577/500000)⟩, ⟨347, true, (88603/250000)⟩, ⟨345, true, (340243/1000000)⟩, ⟨259, true, (17097/50000)⟩, ⟨247, false, (446013/1000000)⟩, ⟨249, true, (769881/1000000)⟩, ⟨16, true, (63749/200000)⟩, ⟨45, true, (199323/500000)⟩, ⟨236, true, (138569/1000000)⟩, ⟨679, true, (157689/1000000)⟩, ⟨579, true, (7797/50000)⟩, ⟨479, true, (38053/125000)⟩, ⟨146, false, (279101/1000000)⟩, ⟨569, true, (157553/1000000)⟩, ⟨136, false, (227743/500000)⟩, ⟨269, false, (527831/1000000)⟩, ⟨135, false, (660121/1000000)⟩, ⟨357, true, (210693/1000000)⟩, ⟨136, true, (333739/1000000)⟩, ⟨126, true, (444493/1000000)⟩, ⟨479, false, (18899/50000)⟩, ⟨247, true, (372457/1000000)⟩, ⟨239, true, (90949/250000)⟩, ⟨29, true, (184357/1000000)⟩, ⟨24, true, (120343/250000)⟩, ⟨147, true, (195429/1000000)⟩, ⟨139, true, (305653/1000000)⟩, ⟨179, true, (119653/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨349, false, (732778578469/1000000000000)⟩, ⟨134, false, (7831775171/10000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨49, false, (69972448407/100000000000)⟩, ⟨24, false, (114248179977/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11709/20000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (11709/20000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 16, 17, 19, 21, 22, 24, 25, 28, 29, 35, 36, 37, 39, 40, 42, 44, 45, 46, 50, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 60, [8, 49, 55, 51, 34], ⟨359, true, (140669/500000)⟩⟩, ⟨.polynomial 17, [58, 50, 33, 53, 23], ⟨149, true, (198167/1000000)⟩⟩, ⟨.polynomial 91, [3, 49, 26, 52, 20], ⟨367, true, (74613/500000)⟩⟩, ⟨.polynomial 94, [30, 56, 61, 10, 29], ⟨237, true, (89421/500000)⟩⟩, ⟨.polynomial 69, [31, 37, 62, 35, 30], ⟨127, true, (41497/250000)⟩⟩, ⟨.polynomial 61, [34, 3, 67, 16, 47], ⟨129, true, (30907/200000)⟩⟩, ⟨.polynomial 96, [11, 20, 12, 65, 62, 31, 43], ⟨268, true, (42749/250000)⟩⟩, ⟨.polynomial 63, [7, 65, 54, 18, 57, 1, 28], ⟨147, true, (196981/1000000)⟩⟩]
def state75 : List Endpoint := [⟨147, true, (196981/1000000)⟩, ⟨268, true, (42749/250000)⟩, ⟨129, true, (30907/200000)⟩, ⟨127, true, (41497/250000)⟩, ⟨237, true, (89421/500000)⟩, ⟨367, true, (74613/500000)⟩, ⟨149, true, (198167/1000000)⟩, ⟨359, true, (140669/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 24, [38, 62, 67, 74, 73, 11, 46], ⟨26, true, (739/2500)⟩⟩, ⟨.polynomial 26, [68, 32, 59, 12, 36, 63, 47], ⟨267, true, (187093/1000000)⟩⟩, ⟨.polynomial 27, [14, 29, 21, 64, 38, 12, 46], ⟨256, true, (197207/1000000)⟩⟩, ⟨.polynomial 97, [15, 57, 67, 36, 71, 11, 31], ⟨248, true, (161719/1000000)⟩⟩, ⟨.polynomial 37, [8, 70, 65], ⟨239, true, (182421/500000)⟩⟩, ⟨.polynomial 38, [72, 2, 15], ⟨245, true, (84787/200000)⟩⟩, ⟨.polynomial 39, [73, 24, 64], ⟨267, false, (260013/1000000)⟩⟩, ⟨.polynomial 39, [74, 5, 65], ⟨247, true, (373093/1000000)⟩⟩]
def state76 : List Endpoint := [⟨247, true, (373093/1000000)⟩, ⟨267, false, (260013/1000000)⟩, ⟨245, true, (84787/200000)⟩, ⟨239, true, (182421/500000)⟩, ⟨248, true, (161719/1000000)⟩, ⟨256, true, (197207/1000000)⟩, ⟨267, true, (187093/1000000)⟩, ⟨26, true, (739/2500)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 72, [0, 56, 33], ⟨279, false, (1037/6250)⟩⟩, ⟨.polynomial 72, [1, 75, 34], ⟨249, true, (770517/1000000)⟩⟩, ⟨.polynomial 72, [2, 58, 76], ⟨479, false, (5896/15625)⟩⟩, ⟨.polynomial 66, [14, 9, 66], ⟨126, true, (446081/1000000)⟩⟩, ⟨.polynomial 42, [21, 17, 70], ⟨347, true, (356329/1000000)⟩⟩, ⟨.polynomial 47, [0, 59], ⟨357, true, (211933/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [65, 81, 87, 13, 35, 8], ⟨456, true, (133919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [64, 23, 3, 82, 27, 80], ⟨346, true, (114253/1000000)⟩⟩]
def state77 : List Endpoint := [⟨346, true, (114253/1000000)⟩, ⟨456, true, (133919/1000000)⟩, ⟨357, true, (211933/1000000)⟩, ⟨347, true, (356329/1000000)⟩, ⟨126, true, (446081/1000000)⟩, ⟨479, false, (5896/15625)⟩, ⟨249, true, (770517/1000000)⟩, ⟨279, false, (1037/6250)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨346, true, (114253/1000000)⟩, ⟨456, true, (133919/1000000)⟩, ⟨357, true, (211933/1000000)⟩, ⟨126, true, (446081/1000000)⟩, ⟨479, false, (5896/15625)⟩, ⟨249, true, (770517/1000000)⟩, ⟨279, false, (1037/6250)⟩, ⟨247, true, (373093/1000000)⟩, ⟨267, false, (260013/1000000)⟩, ⟨245, true, (84787/200000)⟩, ⟨239, true, (182421/500000)⟩, ⟨248, true, (161719/1000000)⟩, ⟨267, true, (187093/1000000)⟩, ⟨147, true, (196981/1000000)⟩, ⟨268, true, (42749/250000)⟩, ⟨127, true, (41497/250000)⟩, ⟨367, true, (74613/500000)⟩, ⟨149, true, (198167/1000000)⟩, ⟨359, true, (140669/500000)⟩, ⟨146, true, (96787/500000)⟩, ⟨138, true, (215577/500000)⟩, ⟨259, true, (17097/50000)⟩, ⟨247, false, (446013/1000000)⟩, ⟨16, true, (63749/200000)⟩, ⟨679, true, (157689/1000000)⟩, ⟨579, true, (7797/50000)⟩, ⟨479, true, (38053/125000)⟩, ⟨139, true, (305653/1000000)⟩, ⟨179, true, (119653/1000000)⟩, ⟨389, false, (4511708069/8000000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨289, false, (843437/1000000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2168224829/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 21, 22, 23, 24, 30, 33, 34, 36, 39, 40, 41, 56, 57, 59, 62, 63, 64, 65, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [33, 19, 3, 47, 48, 44, 20], ⟨368, true, (65541/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [34, 14, 16, 8, 34], ⟨127, false, (255719/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, false⟩, [24, 41, 14, 49, 35, 0], ⟨126, false, (106947/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, false⟩, [25, 42, 15, 50, 35, 9], ⟨269, false, (526297/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, false⟩, [26, 43, 16, 51, 9, 30], ⟨469, true, (11207/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [27, 44, 17, 52, 26, 45, 30], ⟨569, true, (158031/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [3, 42, 18, 21, 15, 47, 7], ⟨457, true, (53341/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [4, 43, 19, 22, 12, 24, 2], ⟨479, true, (305771/1000000)⟩⟩]
def state78 : List Endpoint := [⟨479, true, (305771/1000000)⟩, ⟨457, true, (53341/250000)⟩, ⟨569, true, (158031/1000000)⟩, ⟨469, true, (11207/50000)⟩, ⟨269, false, (526297/1000000)⟩, ⟨126, false, (106947/200000)⟩, ⟨127, false, (255719/1000000)⟩, ⟨368, true, (65541/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 44, 20, 23, 29, 46, 2], ⟨579, true, (156481/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [5, 33, 55, 21, 63, 32, 59], ⟨17, true, (13289/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [40, 11, 53, 10, 52, 2, 1], ⟨679, true, (39557/250000)⟩⟩, ⟨.polynomial 2, [63, 62, 4], ⟨45, true, (99841/250000)⟩⟩, ⟨.polynomial 52, [2, 61, 48], ⟨16, true, (31889/100000)⟩⟩, ⟨.polynomial 76, [20, 28, 26], ⟨124, true, (368031/500000)⟩⟩, ⟨.polynomial 67, [21, 60, 6], ⟨249, true, (96483/125000)⟩⟩, ⟨.polynomial 67, [47, 61, 7], ⟨247, false, (222333/500000)⟩⟩]
def state79 : List Endpoint := [⟨247, false, (222333/500000)⟩, ⟨249, true, (96483/125000)⟩, ⟨124, true, (368031/500000)⟩, ⟨16, true, (31889/100000)⟩, ⟨45, true, (99841/250000)⟩, ⟨679, true, (39557/250000)⟩, ⟨17, true, (13289/100000)⟩, ⟨579, true, (156481/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 77, [16, 32, 55], ⟨347, true, (356479/1000000)⟩⟩, ⟨.polynomial 57, [60, 16, 54], ⟨358, true, (158541/500000)⟩⟩, ⟨.polynomial 87, [66, 3, 28, 29, 49], ⟨234, true, (77531/500000)⟩⟩, ⟨.polynomial 59, [67, 37, 29, 1, 48], ⟨235, true, (125761/500000)⟩⟩, ⟨.polynomial 88, [6, 59, 67, 33, 4], ⟨146, true, (195141/1000000)⟩⟩, ⟨.polynomial 98, [68, 55, 35, 60, 29], ⟨468, true, (11803/125000)⟩⟩, ⟨.polynomial 94, [29, 64, 68, 5, 26], ⟨237, true, (179809/1000000)⟩⟩, ⟨.polynomial 69, [30, 51, 69, 36, 27], ⟨127, true, (41713/250000)⟩⟩]
def state80 : List Endpoint := [⟨127, true, (41713/250000)⟩, ⟨237, true, (179809/1000000)⟩, ⟨468, true, (11803/125000)⟩, ⟨146, true, (195141/1000000)⟩, ⟨235, true, (125761/500000)⟩, ⟨234, true, (77531/500000)⟩, ⟨358, true, (158541/500000)⟩, ⟨347, true, (356479/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨127, true, (41713/250000)⟩, ⟨237, true, (179809/1000000)⟩, ⟨468, true, (11803/125000)⟩, ⟨146, true, (195141/1000000)⟩, ⟨235, true, (125761/500000)⟩, ⟨234, true, (77531/500000)⟩, ⟨247, false, (222333/500000)⟩, ⟨16, true, (31889/100000)⟩, ⟨45, true, (99841/250000)⟩, ⟨679, true, (39557/250000)⟩, ⟨479, true, (305771/1000000)⟩, ⟨357, true, (211933/1000000)⟩, ⟨247, true, (373093/1000000)⟩, ⟨139, true, (305653/1000000)⟩, ⟨345, false, (8291/20000)⟩, ⟨249, false, (843437/1000000)⟩, ⟨124, false, (412896293597/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 8, 11, 12, 13, 16, 26, 31, 51, 54, 56, 57, 58, 59, 60, 63, 66, 67, 69, 70, 71, 74, 76, 77, 78] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 26, [25, 11, 20, 4, 12, 22, 14], ⟨267, true, (18767/100000)⟩⟩, ⟨.polynomial 37, [2, 25, 22], ⟨239, true, (365809/1000000)⟩⟩, ⟨.polynomial 39, [27, 1, 22], ⟨247, true, (37367/100000)⟩⟩, ⟨.polynomial 72, [0, 18, 13], ⟨279, false, (40999/250000)⟩⟩, ⟨.polynomial 66, [4, 3, 23], ⟨126, true, (223761/500000)⟩⟩, ⟨.polynomial 99, [25, 7, 22], ⟨478, true, (35053/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [22, 9, 1, 31, 11, 29], ⟨346, true, (114799/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, false⟩, [13, 27, 6, 32, 22, 3], ⟨269, false, (262467/500000)⟩⟩]
def state81 : List Endpoint := [⟨269, false, (262467/500000)⟩, ⟨346, true, (114799/1000000)⟩, ⟨478, true, (35053/125000)⟩, ⟨126, true, (223761/500000)⟩, ⟨279, false, (40999/250000)⟩, ⟨247, true, (37367/100000)⟩, ⟨239, true, (365809/1000000)⟩, ⟨267, true, (18767/100000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [0, 17, 32, 7, 37, 15, 34], ⟨17, true, (133019/1000000)⟩⟩]
def state82 : List Endpoint := [⟨17, true, (133019/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[8]), (1,[6]), ((-62/251),[])]
def factor2 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation3
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(2,6,7)]), (1,[(5,6,7)])]
end CoordinateRelation3
def factor3 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[1, 9]), (-1,[1, 7]), (-1,[6]), (-1,[4, 9]), (1,[4, 7]), (1,[8])]
namespace CoordinateRelation4
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
end CoordinateRelation4
def factor4 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (1,[3, 4]), (-1,[2, 3])]
def factor5 : Polynomial := [((150159/250000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor6 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-18767/100000),[])]
def factor7 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-31889/100000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-133019/1000000),[])]
def factor11 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-365809/1000000),[])]
def factor12 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-305653/1000000),[])]
def factor15 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-35053/125000),[])]
def factor18 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-114799/1000000),[])]
def factor20 : Polynomial := [(-1,[0]), ((56569/125000),[])]
def factor21 : Polynomial := [(-1,[1]), ((410071/1000000),[])]
def factor22 : Polynomial := [(1,[3]), ((-11709/20000),[])]
def factor23 : Polynomial := [(1,[4]), ((-11709/20000),[])]
def factor24 : Polynomial := [(1,[1]), ((-156563/1000000),[])]
def factor25 : Polynomial := [(1,[7]), ((-5171/12500),[])]
def factor26 : Polynomial := [(-1,[6]), ((831663/1000000),[])]
def factor27 : Polynomial := [(-1,[13]), (1,[])]
def factor28 : Polynomial := [(1,[2]), ((-11709/20000),[])]
def factor29 : Polynomial := [(-1,[7]), ((600391/1000000),[])]
def factor30 : Polynomial := [(-1,[2]), ((741987/1000000),[])]
def factor31 : Polynomial := [(-1,[9]), ((125237/200000),[])]
def factor32 : Polynomial := [(1,[8]), ((-248797/1000000),[])]
def factor33 : Polynomial := [(-1,[10]), (1,[])]
def factor34 : Polynomial := [(-1,[4]), ((741987/1000000),[])]
def factor35 : Polynomial := [(-1,[5]), ((841349/1000000),[])]
def factor36 : Polynomial := [(1,[5]), ((-131259/200000),[])]
def factor37 : Polynomial := [(1,[12]), ((-156563/1000000),[])]
def factor38 : Polynomial := [(-1,[11]), ((2787/8000),[])]
def factor39 : Polynomial := [(-1,[8]), ((234893/500000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39], [(22,[20, 21]), (100,[21, 22]), (22,[20, 23]), (77,[24, 25]), (60,[20, 26]), (16,[21, 27]), (45,[28, 29]), (4,[30, 31]), (22,[28, 27]), (21,[22, 23]), (38,[22, 32]), (5,[22, 33]), (25,[34, 35]), (24,[23, 25]), (22,[34, 31]), (14,[36, 33]), (25,[35, 37]), (19,[32, 38]), (19,[31, 33]), (4,[39, 27]), (4,[31, 37]), (24,[0]), (3,[1, 35]), (24,[2]), (22,[3]), (2,[4]), (1,[5]), (22,[6]), (57,[7]), (11,[8]), (3,[9]), (11,[10]), (16,[11]), (78,[12]), (47,[13]), (2,[14]), (4,[15]), (22,[16]), (5,[17]), (14,[18]), (2,[19])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t7
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.ha_separation.2 (Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel))
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation3.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 1) (k := 4) (l := 5) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 2)
          (c := 4) (d := 5) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (2,5,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (2,5,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 5) (W 6) (W 7)-sarea (W 2) (W 6) (W 7))
      norm_num [CoordinateRelation3.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation3.terms) hs (by decide +kernel) hr
    unfold factor3
    norm_num [CoordinateRelation3.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation4.terms (by
      have h := p.upper_area.2
      norm_num [CoordinateRelation4.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation4.terms) hs (by decide +kernel) hr
    unfold factor4
    norm_num [CoordinateRelation4.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨45, true, (99841/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((99841/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (18767/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((18767/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (31889/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((31889/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (133019/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((133019/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (365809/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((365809/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (305653/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((305653/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (35053/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((35053/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (114799/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((114799/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (56569/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (410071/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (11709/20000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (11709/20000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (156563/1000000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (5171/12500) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (831663/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (11709/20000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (600391/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (741987/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (125237/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (248797/1000000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (741987/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (841349/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (131259/200000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (156563/1000000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (2787/8000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (234893/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS hFPR hHPR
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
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
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  exact weighted_false p hbox hs hstate82


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : False := by
  have hbox := BoundsRmmmppmpmmp.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS hFPR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS hFPR hHPR
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS hFPR hHPR
  exact Stage2.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS hFPR hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmpmmpm
