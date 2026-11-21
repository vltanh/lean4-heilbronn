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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESHBoundsRmmpmppmpm

/-! The scalar contradiction of the RE/SH route Rmmpmppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmppmpmm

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

def facts : List SFact := [Bracket.fact (8,9,6) false, Bracket.fact (7,8,9) true, Bracket.fact (1,6,4) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmpmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-48193288829/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-53583290223/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-25659411/3125000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((16385822103/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-167220296893/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-168784262867/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-107071592571/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-116186830343/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-5787116163/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((3787253019/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-21952939521/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-116654429569/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((339/15625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((184045733/2000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,6,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-9731782863/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (2,7,5) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht15 (by rfl)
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
  exact ht19

def seeds : List Endpoint := [⟨149, false, (239483/500000)⟩, ⟨148, false, (10510662499/15625000000)⟩, ⟨458, false, (44922645469/125000000000)⟩, ⟨145, false, (239483/500000)⟩, ⟨139, false, (326882397991/500000000000)⟩, ⟨135, false, (429015482671/500000000000)⟩, ⟨349, false, (12207521107/15625000000)⟩, ⟨345, false, (114229/250000)⟩, ⟨289, false, (432599/500000)⟩, ⟨129, false, (24816744917/50000000000)⟩, ⟨259, false, (45063/62500)⟩, ⟨125, false, (498010841/625000000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨245, false, (163117299103/250000000000)⟩, ⟨239, false, (145129/200000)⟩, ⟨234, false, (3603117683/6250000000)⟩, ⟨89, false, (435973/500000)⟩, ⟨59, false, (19646251299/31250000000)⟩, ⟨58, false, (435973/500000)⟩, ⟨15, false, (29521080369/50000000000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨45, false, (8231560621/12500000000)⟩, ⟨39, false, (404825461721/500000000000)⟩, ⟨38, false, (100386962877/250000000000)⟩, ⟨36, false, (67962566063/125000000000)⟩, ⟨35, false, (429926606801/500000000000)⟩, ⟨34, false, (23220326311/31250000000)⟩, ⟨29, false, (26152680427/50000000000)⟩, ⟨25, false, (209319017/312500000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (135771/250000)⟩, ⟨349, true, (323836249753/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (260517/500000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (11316560499/100000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨125, true, (86882700897/250000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (260517/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (808305947/3125000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (53583290223/250000000000)⟩, ⟨36, true, (48193288829/250000000000)⟩, ⟨35, true, (135771/250000)⟩, ⟨26, true, (54660917999/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmpmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (239483/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((239483/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (10510662499/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((10510662499/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (44922645469/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((44922645469/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (239483/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((239483/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (326882397991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((326882397991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (429015482671/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((429015482671/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (12207521107/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((12207521107/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (114229/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((114229/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (432599/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((432599/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (24816744917/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((24816744917/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (45063/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((45063/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (498010841/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((498010841/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (432599/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((432599/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (6365513833/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((6365513833/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (163117299103/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((163117299103/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (145129/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((145129/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (3603117683/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((3603117683/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (435973/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((435973/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (19646251299/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((19646251299/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (435973/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((435973/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (29521080369/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((29521080369/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (20474287751/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((20474287751/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (8231560621/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((8231560621/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (404825461721/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((404825461721/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (100386962877/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((100386962877/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (67962566063/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((67962566063/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (429926606801/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((429926606801/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (23220326311/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((23220326311/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (26152680427/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((26152680427/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (209319017/312500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((209319017/312500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (242951911/390625000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((242951911/390625000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (135771/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-135771/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (323836249753/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-323836249753/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (260517/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-260517/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (11316560499/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-11316560499/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (86882700897/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-86882700897/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (260517/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-260517/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (808305947/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-808305947/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (53583290223/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-53583290223/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (48193288829/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-48193288829/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (135771/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-135771/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (54660917999/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-54660917999/500000000000))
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
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [[(-1,[24, 15]), (1,[25, 14]), (-1,[12, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(-1,[35, 368]), (1,[36, 358]), (-1,[38, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 6 2 4 5 9
def clause : Clause := [[(1,[245, 369]), (-1,[459, 236]), (-1,[259, 346]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 3 7 9
def clause : Clause := [[(1,[37, 149]), (-1,[379, 14]), (-1,[79, 134]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,3,8,6,9) true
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
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (2,3,8,4,9) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,0,2,1,9⟩
def clause : Clause := [[(-1,[23, 139]), (-1,[13, 239]), (1,[39, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(1,[235, 136]), (-1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(-1,[35, 156]), (-1,[15, 356]), (1,[56, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(-1,[235, 156]), (-1,[125, 356]), (1,[256, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [[(1,[26, 146]), (-1,[46, 126]), (-1,[16, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨6,2,3,5,9⟩
def clause : Clause := [[(-1,[236, 569]), (1,[256, 369]), (-1,[269, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨9,2,3,5,6⟩
def clause : Clause := [[(-1,[239, 569]), (-1,[259, 369]), (1,[269, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (1,[269, 479]), (-1,[279, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(1,[135, 67]), (-1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (1,[136, 245]), (-1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(-1,[234, 689]), (-1,[348, 269]), (1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.supportPent (0,3,8,6,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [[(-1,[26, 169]), (-1,[16, 269]), (1,[69, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(-1,[46, 169]), (-1,[16, 469]), (1,[69, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,2,6,9⟩
def clause : Clause := [[(-1,[27, 679]), (-1,[67, 279]), (1,[79, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 7 3 4 5 9
def clause : Clause := [[(-1,[345, 79]), (-1,[459, 37]), (1,[359, 47]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(-1,[24, 136]), (1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 9 0 2 1 6
def clause : Clause := [[(-1,[12, 369]), (1,[126, 39]), (-1,[16, 239]), (-1,[26, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 1 7 0 2 4 9
def clause : Clause := [[(-1,[24, 179]), (-1,[249, 17]), (1,[49, 127]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(-1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 7 9 0 2 1 6
def clause : Clause := [[(-1,[12, 679]), (1,[126, 79]), (-1,[16, 279]), (-1,[26, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (-1,[57]), (1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(1,[136]), (-1,[369]), (-1,[139]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨2,3,4,7,8⟩
def clause : Clause := [[(1,[234, 278]), (-1,[237, 248]), (-1,[238, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨2,3,4,7,9⟩
def clause : Clause := [[(-1,[234, 279]), (1,[237, 249]), (-1,[239, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨4,0,2,6,7⟩
def clause : Clause := [[(1,[24, 467]), (-1,[46, 247]), (-1,[47, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(-1,[236, 469]), (-1,[246, 369]), (1,[269, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,2,3,8,9⟩
def clause : Clause := [[(-1,[236, 689]), (1,[268, 369]), (-1,[269, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (1,[267, 468]), (-1,[268, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(-1,[27, 457]), (1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (-1,[257, 147]), (1,[127, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 0 4 2 3 6 9
def clause : Clause := [[(-1,[236, 49]), (-1,[369, 24]), (1,[269, 34]), (-1,[239, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 2 4 0 3 5 1
def clause : Clause := [[(1,[35, 124]), (-1,[135, 24]), (-1,[15, 234]), (-1,[13, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 2 6 0 4 5 1
def clause : Clause := [[(1,[45, 126]), (-1,[145, 26]), (-1,[15, 246]), (-1,[14, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(1,[134, 278]), (-1,[148, 237]), (-1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 3 7 0 4 5 9
def clause : Clause := [[(-1,[45, 379]), (-1,[459, 37]), (-1,[59, 347]), (1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [[(1,[25, 146]), (-1,[125, 46]), (-1,[15, 246]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [[(-1,[34, 159]), (-1,[349, 15]), (1,[49, 135]), (-1,[39, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 1 7 0 2 4 5
def clause : Clause := [[(-1,[24, 157]), (-1,[245, 17]), (1,[45, 127]), (-1,[25, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [[(1,[234, 789]), (-1,[348, 279]), (-1,[248, 379]), (-1,[238, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 7 9 2 3 6 8
def clause : Clause := [[(1,[236, 789]), (-1,[368, 279]), (-1,[268, 379]), (-1,[238, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(-1,[24]), (-1,[47]), (1,[27]), (1,[247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.affine (0,2,4,9)
def clause : Clause := [[(-1,[24]), (-1,[49]), (1,[29]), (1,[249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(1,[236]), (1,[269]), (-1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(1,[478]), (-1,[489]), (1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨2,3,5,6,9⟩
def clause : Clause := [[(1,[235, 269]), (-1,[236, 259]), (-1,[239, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (-1,[14, 247]), (1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨6,0,2,5,1⟩
def clause : Clause := [[(-1,[26, 156]), (1,[56, 126]), (-1,[16, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [[(-1,[26, 167]), (-1,[16, 267]), (1,[67, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (-1,[67, 268]), (1,[68, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(-1,[236, 167]), (-1,[126, 367]), (1,[267, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(-1,[236, 169]), (-1,[126, 369]), (1,[269, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨6,2,3,7,9⟩
def clause : Clause := [[(-1,[236, 679]), (-1,[267, 369]), (1,[269, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨7,2,3,4,6⟩
def clause : Clause := [[(-1,[237, 467]), (-1,[247, 367]), (1,[267, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨7,2,3,6,8⟩
def clause : Clause := [[(-1,[237, 678]), (-1,[267, 378]), (1,[278, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨7,2,4,6,8⟩
def clause : Clause := [[(-1,[247, 678]), (1,[267, 478]), (-1,[278, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(1,[347, 789]), (-1,[378, 479]), (-1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(1,[39, 679]), (-1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨9,0,3,6,8⟩
def clause : Clause := [[(-1,[39, 689]), (-1,[69, 389]), (1,[89, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨9,2,3,6,7⟩
def clause : Clause := [[(1,[239, 679]), (-1,[269, 379]), (-1,[279, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 0 5 2 6 7 9
def clause : Clause := [[(1,[267, 59]), (-1,[679, 25]), (-1,[279, 56]), (-1,[269, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 0 5 2 6 8 9
def clause : Clause := [[(-1,[268, 59]), (-1,[689, 25]), (-1,[289, 56]), (1,[269, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.1
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.2
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 3 8 4 9 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,3,8,6,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [79, 73, 63], ⟨24, true, (295321/1000000)⟩⟩, ⟨.polynomial 0, [31, 74, 64], ⟨26, false, (435957/1000000)⟩⟩, ⟨.polynomial 1, [79, 75, 56], ⟨34, true, (378773/1000000)⟩⟩, ⟨.polynomial 2, [79, 70, 49], ⟨39, true, (400333/1000000)⟩⟩, ⟨.polynomial 3, [7, 46, 43], ⟨457, false, (146483/500000)⟩⟩, ⟨.polynomial 4, [5, 47, 39], ⟨479, false, (146483/500000)⟩⟩, ⟨.polynomial 5, [87, 77, 86, 84, 35], ⟨13, true, (5707/50000)⟩⟩, ⟨.polynomial 6, [6, 78, 87, 81, 36], ⟨14, true, (79461/500000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (79461/500000)⟩, ⟨13, true, (5707/50000)⟩, ⟨479, false, (146483/500000)⟩, ⟨457, false, (146483/500000)⟩, ⟨39, true, (400333/1000000)⟩, ⟨34, true, (378773/1000000)⟩, ⟨26, false, (435957/1000000)⟩, ⟨24, true, (295321/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [7, 67, 88, 70, 21], ⟨29, true, (12023/100000)⟩⟩, ⟨.polynomial 8, [90, 61, 6, 74, 33], ⟨234, true, (6829/62500)⟩⟩, ⟨.polynomial 9, [91, 58, 88, 75, 34], ⟨235, true, (147319/1000000)⟩⟩, ⟨.polynomial 10, [89, 58, 86, 60, 36], ⟨358, true, (54401/500000)⟩⟩, ⟨.polynomial 11, [67, 61, 66, 62, 19], ⟨136, true, (54147/250000)⟩⟩, ⟨.polynomial 12, [5, 76, 86, 77, 43], ⟨146, true, (12709/125000)⟩⟩, ⟨.polynomial 13, [87, 76, 86, 77, 44], ⟨469, true, (14549/100000)⟩⟩, ⟨.polynomial 14, [93, 58, 84, 71, 37], ⟨359, true, (97451/500000)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (97451/500000)⟩, ⟨469, true, (14549/100000)⟩, ⟨146, true, (12709/125000)⟩, ⟨136, true, (54147/250000)⟩, ⟨358, true, (54401/500000)⟩, ⟨235, true, (147319/1000000)⟩, ⟨234, true, (6829/62500)⟩, ⟨29, true, (12023/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [96, 61, 87, 80, 27], ⟨14, true, (214999/1000000)⟩⟩, ⟨.polynomial 16, [0, 56, 88, 59, 20], ⟨17, true, (47959/500000)⟩⟩, ⟨.polynomial 17, [82, 57, 79, 60, 21], ⟨127, true, (168647/1000000)⟩⟩, ⟨.polynomial 18, [74, 58, 69, 61, 22], ⟨137, true, (206617/1000000)⟩⟩, ⟨.polynomial 19, [11, 61, 88, 82, 41], ⟨129, true, (119767/1000000)⟩⟩, ⟨.polynomial 20, [83, 67, 78, 72, 15], ⟨239, true, (10097/31250)⟩⟩, ⟨.polynomial 20, [84, 68, 79, 73, 37], ⟨479, true, (130447/1000000)⟩⟩, ⟨.polynomial 21, [54, 78, 56, 77, 58, 75, 29], ⟨168, true, (128443/1000000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (128443/1000000)⟩, ⟨479, true, (130447/1000000)⟩, ⟨239, true, (10097/31250)⟩, ⟨129, true, (119767/1000000)⟩, ⟨137, true, (206617/1000000)⟩, ⟨127, true, (168647/1000000)⟩, ⟨17, true, (47959/500000)⟩, ⟨14, true, (214999/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [23, 73, 87, 102, 97, 13, 31], ⟨26, true, (25079/125000)⟩⟩, ⟨.polynomial 23, [68, 91, 85, 79, 87, 74, 39], ⟨369, true, (75971/500000)⟩⟩, ⟨.polynomial 24, [71, 72, 65, 77, 68, 10, 30], ⟨457, true, (2837/25000)⟩⟩, ⟨.polynomial 25, [73, 10, 94, 82, 23, 69, 27], ⟨37, true, (110323/500000)⟩⟩, ⟨.polynomial 26, [74, 92, 85, 83, 6, 70, 28], ⟨237, true, (265073/1000000)⟩⟩, ⟨.polynomial 27, [61, 93, 86, 15, 87, 71, 29], ⟨267, true, (87541/500000)⟩⟩, ⟨.polynomial 28, [108, 72, 101, 83, 23, 3, 35], ⟨47, true, (164679/1000000)⟩⟩, ⟨.polynomial 29, [21, 68, 93, 80, 9, 75, 37], ⟨256, true, (134077/1000000)⟩⟩]
def state3 : List Endpoint := [⟨256, true, (134077/1000000)⟩, ⟨47, true, (164679/1000000)⟩, ⟨267, true, (87541/500000)⟩, ⟨237, true, (265073/1000000)⟩, ⟨37, true, (110323/500000)⟩, ⟨457, true, (2837/25000)⟩, ⟨369, true, (75971/500000)⟩, ⟨26, true, (25079/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨256, true, (134077/1000000)⟩, ⟨47, true, (164679/1000000)⟩, ⟨267, true, (87541/500000)⟩, ⟨237, true, (265073/1000000)⟩, ⟨37, true, (110323/500000)⟩, ⟨457, true, (2837/25000)⟩, ⟨369, true, (75971/500000)⟩, ⟨26, true, (25079/125000)⟩, ⟨168, true, (128443/1000000)⟩, ⟨479, true, (130447/1000000)⟩, ⟨129, true, (119767/1000000)⟩, ⟨137, true, (206617/1000000)⟩, ⟨127, true, (168647/1000000)⟩, ⟨17, true, (47959/500000)⟩, ⟨14, true, (214999/1000000)⟩, ⟨469, true, (14549/100000)⟩, ⟨136, true, (54147/250000)⟩, ⟨358, true, (54401/500000)⟩, ⟨29, true, (12023/100000)⟩, ⟨457, false, (146483/500000)⟩, ⟨34, true, (378773/1000000)⟩, ⟨26, false, (435957/1000000)⟩, ⟨24, true, (295321/1000000)⟩, ⟨149, false, (239483/500000)⟩, ⟨148, false, (10510662499/15625000000)⟩, ⟨458, false, (44922645469/125000000000)⟩, ⟨145, false, (239483/500000)⟩, ⟨139, false, (326882397991/500000000000)⟩, ⟨349, false, (12207521107/15625000000)⟩, ⟨345, false, (114229/250000)⟩, ⟨289, false, (432599/500000)⟩, ⟨129, false, (24816744917/50000000000)⟩, ⟨259, false, (45063/62500)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨245, false, (163117299103/250000000000)⟩, ⟨239, false, (145129/200000)⟩, ⟨234, false, (3603117683/6250000000)⟩, ⟨89, false, (435973/500000)⟩, ⟨59, false, (19646251299/31250000000)⟩, ⟨58, false, (435973/500000)⟩, ⟨15, false, (29521080369/50000000000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨39, false, (404825461721/500000000000)⟩, ⟨35, false, (429926606801/500000000000)⟩, ⟨34, false, (23220326311/31250000000)⟩, ⟨29, false, (26152680427/50000000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (135771/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (260517/500000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (260517/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (48193288829/250000000000)⟩, ⟨35, true, (135771/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 20, 23, 27, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 58, 59, 60, 62, 63, 64, 66, 68, 70, 71, 72, 74, 75, 76, 78, 81, 82, 84, 86, 87, 88, 89, 94, 95, 96, 97, 99, 100, 101, 102, 105, 107, 109, 110, 112, 113] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [22, 51, 66, 73, 18, 5, 42], ⟨257, true, (129003/1000000)⟩⟩, ⟨.polynomial 31, [8, 75, 68], ⟨24, true, (48329/125000)⟩⟩, ⟨.polynomial 32, [6, 72, 60], ⟨39, true, (203323/500000)⟩⟩, ⟨.polynomial 33, [4, 73, 12], ⟨49, true, (194063/500000)⟩⟩, ⟨.polynomial 34, [77, 17, 57], ⟨15, true, (140959/500000)⟩⟩, ⟨.polynomial 35, [8, 70, 63], ⟨239, true, (451073/1000000)⟩⟩, ⟨.polynomial 36, [73, 39, 21], ⟨269, false, (156677/250000)⟩⟩, ⟨.polynomial 37, [6, 19, 60], ⟨125, true, (7813/20000)⟩⟩]
def state4 : List Endpoint := [⟨125, true, (7813/20000)⟩, ⟨269, false, (156677/250000)⟩, ⟨239, true, (451073/1000000)⟩, ⟨15, true, (140959/500000)⟩, ⟨49, true, (194063/500000)⟩, ⟨39, true, (203323/500000)⟩, ⟨24, true, (48329/125000)⟩, ⟨257, true, (129003/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [7, 73, 59], ⟨259, true, (315003/1000000)⟩⟩, ⟨.polynomial 39, [11, 74, 58], ⟨269, true, (180541/500000)⟩⟩, ⟨.polynomial 40, [72, 16, 25], ⟨349, true, (12201/31250)⟩⟩, ⟨.polynomial 41, [22, 69, 61], ⟨139, true, (392617/1000000)⟩⟩, ⟨.polynomial 42, [17, 67, 65], ⟨145, true, (7487/25000)⟩⟩, ⟨.polynomial 43, [7, 40], ⟨123, true, (162807/1000000)⟩⟩, ⟨.polynomial 44, [8, 7], ⟨236, true, (174737/1000000)⟩⟩, ⟨.polynomial 45, [10], ⟨13, true, (140959/500000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (140959/500000)⟩, ⟨236, true, (174737/1000000)⟩, ⟨123, true, (162807/1000000)⟩, ⟨145, true, (7487/25000)⟩, ⟨139, true, (392617/1000000)⟩, ⟨349, true, (12201/31250)⟩, ⟨269, true, (180541/500000)⟩, ⟨259, true, (315003/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [3], ⟨134, false, (17513/25000)⟩⟩, ⟨.polynomial 47, [81], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [65, 85, 92, 25, 64, 60], ⟨69, false, (130453/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [66, 86, 93, 26, 97, 53], ⟨126, false, (278607/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [67, 87, 94, 27, 38, 53], ⟨269, false, (294239/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [68, 88, 95, 28, 5, 7, 4], ⟨136, false, (424527/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,9, false⟩, [69, 89, 96, 29, 19, 16, 50], ⟨369, false, (209691/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [70, 90, 97, 30, 19, 89], ⟨469, true, (10113/62500)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (10113/62500)⟩, ⟨369, false, (209691/500000)⟩, ⟨136, false, (424527/1000000)⟩, ⟨269, false, (294239/500000)⟩, ⟨126, false, (278607/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (17513/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [71, 91, 98, 31, 96, 15, 80], ⟨569, true, (154007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 87, 99, 101, 20, 85, 12], ⟨156, true, (319161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [71, 88, 100, 102, 39, 37, 81], ⟨167, true, (21517/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [66, 78, 97, 100, 34, 27, 17], ⟨267, true, (177503/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [67, 79, 98, 101, 102, 85, 4], ⟨467, true, (51589/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,8, true⟩, [65, 87, 94, 32, 98, 59], ⟨278, false, (631509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [66, 88, 95, 33, 96, 19], ⟨479, true, (69491/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [66, 88, 31, 98, 100, 92, 48], ⟨368, true, (23813/250000)⟩⟩]
def state7 : List Endpoint := [⟨368, true, (23813/250000)⟩, ⟨479, true, (69491/500000)⟩, ⟨278, false, (631509/1000000)⟩, ⟨467, true, (51589/500000)⟩, ⟨267, true, (177503/1000000)⟩, ⟨167, true, (21517/200000)⟩, ⟨156, true, (319161/1000000)⟩, ⟨569, true, (154007/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,5, false⟩, [65, 8, 22, 99, 67, 23], ⟨256, false, (106613/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [65, 84, 98, 32, 111, 28, 104], ⟨17, true, (117367/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,6, true⟩, [13, 83, 99, 6, 41, 15], ⟨67, false, (207199/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [64, 92, 94, 97, 19, 49, 30], ⟨16, true, (757/3125)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,9, true⟩, [65, 93, 95, 98, 33, 32, 108], ⟨69, true, (40899/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [66, 94, 96, 99, 23, 105, 29], ⟨126, true, (141047/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [67, 95, 97, 100, 32, 104, 29], ⟨269, true, (209919/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [68, 96, 98, 101, 97, 8, 90], ⟨679, true, (102359/1000000)⟩⟩]
def state8 : List Endpoint := [⟨679, true, (102359/1000000)⟩, ⟨269, true, (209919/500000)⟩, ⟨126, true, (141047/500000)⟩, ⟨69, true, (40899/125000)⟩, ⟨16, true, (757/3125)⟩, ⟨67, false, (207199/500000)⟩, ⟨17, true, (117367/1000000)⟩, ⟨256, false, (106613/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨679, true, (102359/1000000)⟩, ⟨269, true, (209919/500000)⟩, ⟨126, true, (141047/500000)⟩, ⟨69, true, (40899/125000)⟩, ⟨16, true, (757/3125)⟩, ⟨67, false, (207199/500000)⟩, ⟨17, true, (117367/1000000)⟩, ⟨256, false, (106613/250000)⟩, ⟨368, true, (23813/250000)⟩, ⟨479, true, (69491/500000)⟩, ⟨278, false, (631509/1000000)⟩, ⟨467, true, (51589/500000)⟩, ⟨167, true, (21517/200000)⟩, ⟨156, true, (319161/1000000)⟩, ⟨569, true, (154007/1000000)⟩, ⟨369, false, (209691/500000)⟩, ⟨136, false, (424527/1000000)⟩, ⟨269, false, (294239/500000)⟩, ⟨126, false, (278607/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (17513/25000)⟩, ⟨13, true, (140959/500000)⟩, ⟨236, true, (174737/1000000)⟩, ⟨145, true, (7487/25000)⟩, ⟨139, true, (392617/1000000)⟩, ⟨259, true, (315003/1000000)⟩, ⟨125, true, (7813/20000)⟩, ⟨239, true, (451073/1000000)⟩, ⟨24, true, (48329/125000)⟩, ⟨257, true, (129003/1000000)⟩, ⟨168, true, (128443/1000000)⟩, ⟨129, true, (119767/1000000)⟩, ⟨137, true, (206617/1000000)⟩, ⟨136, true, (54147/250000)⟩, ⟨457, false, (146483/500000)⟩, ⟨34, true, (378773/1000000)⟩, ⟨26, false, (435957/1000000)⟩, ⟨149, false, (239483/500000)⟩, ⟨148, false, (10510662499/15625000000)⟩, ⟨458, false, (44922645469/125000000000)⟩, ⟨145, false, (239483/500000)⟩, ⟨139, false, (326882397991/500000000000)⟩, ⟨345, false, (114229/250000)⟩, ⟨289, false, (432599/500000)⟩, ⟨129, false, (24816744917/50000000000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨245, false, (163117299103/250000000000)⟩, ⟨239, false, (145129/200000)⟩, ⟨234, false, (3603117683/6250000000)⟩, ⟨89, false, (435973/500000)⟩, ⟨59, false, (19646251299/31250000000)⟩, ⟨58, false, (435973/500000)⟩, ⟨15, false, (29521080369/50000000000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨39, false, (404825461721/500000000000)⟩, ⟨35, false, (429926606801/500000000000)⟩, ⟨34, false, (23220326311/31250000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (135771/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (260517/500000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (260517/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (135771/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 32, 34, 38, 39, 48, 50, 51, 56, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 117, 118, 119] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [42, 61, 68, 33, 74, 24, 67], ⟨457, true, (148831/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [43, 62, 69, 34, 70, 14, 15], ⟨567, true, (36113/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [44, 63, 70, 35, 10, 33, 62], ⟨678, true, (49181/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [44, 67, 69, 2, 39, 88, 25], ⟨37, true, (175717/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [45, 68, 70, 3, 82, 31], ⟨127, true, (8851/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [46, 69, 71, 4, 48, 26], ⟨347, false, (258601/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [47, 70, 72, 5, 80, 26], ⟨357, false, (386837/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [48, 71, 73, 6, 47, 46], ⟨478, false, (120309/250000)⟩⟩]
def state9 : List Endpoint := [⟨478, false, (120309/250000)⟩, ⟨357, false, (386837/1000000)⟩, ⟨347, false, (258601/500000)⟩, ⟨127, true, (8851/50000)⟩, ⟨37, true, (175717/500000)⟩, ⟨678, true, (49181/500000)⟩, ⟨567, true, (36113/250000)⟩, ⟨457, true, (148831/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [49, 72, 74, 7, 75, 46], ⟨479, false, (274909/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [47, 70, 18, 75, 92, 13, 12], ⟨67, true, (181777/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [2, 7, 75, 21, 46, 6, 94], ⟨36, true, (201353/1000000)⟩⟩, ⟨.polynomial 48, [40, 59], ⟨25, true, (125121/500000)⟩⟩, ⟨.polynomial 49, [40, 58], ⟨234, true, (9291/62500)⟩⟩, ⟨.polynomial 1, [2, 96, 85], ⟨34, true, (387353/1000000)⟩⟩, ⟨.polynomial 50, [96, 20, 78], ⟨15, true, (303367/1000000)⟩⟩, ⟨.polynomial 51, [5, 95, 15], ⟨69, true, (23571/62500)⟩⟩]
def state10 : List Endpoint := [⟨69, true, (23571/62500)⟩, ⟨15, true, (303367/1000000)⟩, ⟨34, true, (387353/1000000)⟩, ⟨234, true, (9291/62500)⟩, ⟨25, true, (125121/500000)⟩, ⟨36, true, (201353/1000000)⟩, ⟨67, true, (181777/1000000)⟩, ⟨479, false, (274909/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [46, 11, 80], ⟨125, true, (399023/1000000)⟩⟩, ⟨.polynomial 3, [16, 83, 81], ⟨145, true, (334831/1000000)⟩⟩, ⟨.polynomial 4, [84, 27, 79], ⟨149, true, (162491/500000)⟩⟩, ⟨.polynomial 53, [83, 17, 31], ⟨156, true, (345037/1000000)⟩⟩, ⟨.polynomial 7, [49, 52, 106, 96, 67], ⟨29, true, (27209/200000)⟩⟩, ⟨.polynomial 54, [108, 46, 43, 49, 77], ⟨123, true, (202159/1000000)⟩⟩, ⟨.polynomial 55, [0, 93, 101, 95, 72], ⟨138, true, (14583/125000)⟩⟩, ⟨.polynomial 56, [1, 92, 46, 93, 39], ⟨235, true, (267821/1000000)⟩⟩]
def state11 : List Endpoint := [⟨235, true, (267821/1000000)⟩, ⟨138, true, (14583/125000)⟩, ⟨123, true, (202159/1000000)⟩, ⟨29, true, (27209/200000)⟩, ⟨156, true, (345037/1000000)⟩, ⟨149, true, (162491/500000)⟩, ⟨145, true, (334831/1000000)⟩, ⟨125, true, (399023/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 57, [94, 32, 93, 1, 40], ⟨358, true, (14741/100000)⟩⟩, ⟨.polynomial 58, [110, 7, 10, 99, 45], ⟨45, true, (184799/500000)⟩⟩, ⟨.polynomial 59, [111, 6, 11, 95, 46], ⟨56, true, (11961/40000)⟩⟩, ⟨.polynomial 60, [3, 7, 10, 96, 47], ⟨256, true, (35927/200000)⟩⟩, ⟨.polynomial 61, [50, 10, 13, 101, 48], ⟨14, true, (350151/1000000)⟩⟩, ⟨.polynomial 17, [107, 93, 12, 95, 70], ⟨127, true, (35729/200000)⟩⟩, ⟨.polynomial 62, [113, 2, 3, 107, 67], ⟨456, true, (102109/1000000)⟩⟩, ⟨.polynomial 63, [114, 33, 35, 108, 68], ⟨146, true, (27963/250000)⟩⟩]
def state12 : List Endpoint := [⟨146, true, (27963/250000)⟩, ⟨456, true, (102109/1000000)⟩, ⟨127, true, (35729/200000)⟩, ⟨14, true, (350151/1000000)⟩, ⟨256, true, (35927/200000)⟩, ⟨56, true, (11961/40000)⟩, ⟨45, true, (184799/500000)⟩, ⟨358, true, (14741/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [115, 33, 16, 109, 69], ⟨469, true, (170013/1000000)⟩⟩, ⟨.polynomial 65, [56, 13, 35, 102, 49], ⟨256, true, (25477/125000)⟩⟩, ⟨.polynomial 66, [57, 48, 35, 103, 41], ⟨369, true, (154661/1000000)⟩⟩, ⟨.polynomial 67, [31, 99, 117, 68, 28], ⟨17, true, (134161/1000000)⟩⟩, ⟨.polynomial 19, [15, 17, 117, 112, 91], ⟨129, true, (132793/1000000)⟩⟩, ⟨.polynomial 68, [65, 51, 63, 2, 54], ⟨359, true, (40167/200000)⟩⟩, ⟨.polynomial 69, [114, 38, 113, 5, 55], ⟨479, true, (147581/1000000)⟩⟩, ⟨.polynomial 70, [113, 3, 21, 35, 112, 121, 59], ⟨47, true, (282327/1000000)⟩⟩]
def state13 : List Endpoint := [⟨47, true, (282327/1000000)⟩, ⟨479, true, (147581/1000000)⟩, ⟨359, true, (40167/200000)⟩, ⟨129, true, (132793/1000000)⟩, ⟨17, true, (134161/1000000)⟩, ⟨369, true, (154661/1000000)⟩, ⟨256, true, (25477/125000)⟩, ⟨469, true, (170013/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨47, true, (282327/1000000)⟩, ⟨479, true, (147581/1000000)⟩, ⟨359, true, (40167/200000)⟩, ⟨129, true, (132793/1000000)⟩, ⟨17, true, (134161/1000000)⟩, ⟨256, true, (25477/125000)⟩, ⟨469, true, (170013/1000000)⟩, ⟨146, true, (27963/250000)⟩, ⟨456, true, (102109/1000000)⟩, ⟨127, true, (35729/200000)⟩, ⟨14, true, (350151/1000000)⟩, ⟨45, true, (184799/500000)⟩, ⟨358, true, (14741/100000)⟩, ⟨235, true, (267821/1000000)⟩, ⟨123, true, (202159/1000000)⟩, ⟨29, true, (27209/200000)⟩, ⟨156, true, (345037/1000000)⟩, ⟨145, true, (334831/1000000)⟩, ⟨34, true, (387353/1000000)⟩, ⟨234, true, (9291/62500)⟩, ⟨25, true, (125121/500000)⟩, ⟨479, false, (274909/1000000)⟩, ⟨478, false, (120309/250000)⟩, ⟨347, false, (258601/500000)⟩, ⟨37, true, (175717/500000)⟩, ⟨678, true, (49181/500000)⟩, ⟨457, true, (148831/1000000)⟩, ⟨679, true, (102359/1000000)⟩, ⟨269, true, (209919/500000)⟩, ⟨67, false, (207199/500000)⟩, ⟨368, true, (23813/250000)⟩, ⟨278, false, (631509/1000000)⟩, ⟨369, false, (209691/500000)⟩, ⟨136, false, (424527/1000000)⟩, ⟨269, false, (294239/500000)⟩, ⟨126, false, (278607/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨236, true, (174737/1000000)⟩, ⟨139, true, (392617/1000000)⟩, ⟨259, true, (315003/1000000)⟩, ⟨239, true, (451073/1000000)⟩, ⟨24, true, (48329/125000)⟩, ⟨137, true, (206617/1000000)⟩, ⟨136, true, (54147/250000)⟩, ⟨457, false, (146483/500000)⟩, ⟨26, false, (435957/1000000)⟩, ⟨149, false, (239483/500000)⟩, ⟨145, false, (239483/500000)⟩, ⟨139, false, (326882397991/500000000000)⟩, ⟨345, false, (114229/250000)⟩, ⟨289, false, (432599/500000)⟩, ⟨129, false, (24816744917/50000000000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨245, false, (163117299103/250000000000)⟩, ⟨239, false, (145129/200000)⟩, ⟨89, false, (435973/500000)⟩, ⟨59, false, (19646251299/31250000000)⟩, ⟨58, false, (435973/500000)⟩, ⟨15, false, (29521080369/50000000000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨39, false, (404825461721/500000000000)⟩, ⟨35, false, (429926606801/500000000000)⟩, ⟨34, false, (23220326311/31250000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (135771/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (260517/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (260517/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (135771/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 20, 22, 26, 27, 28, 31, 32, 34, 36, 37, 39, 40, 41, 45, 48, 50, 55, 56, 57, 58, 59, 60, 63, 65, 66, 68, 69, 73, 74, 75, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 122, 123, 124, 125, 126, 127] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [16, 24, 44, 85, 75, 4, 37], ⟨67, true, (106711/500000)⟩⟩, ⟨.polynomial 72, [34, 56, 77, 83, 76, 84, 17], ⟨234, false, (8062/15625)⟩⟩, ⟨.polynomial 22, [44, 77, 84, 90, 88, 15, 52], ⟨26, true, (7617/31250)⟩⟩, ⟨.polynomial 73, [86, 78, 10, 16, 85, 79, 53], ⟨126, true, (5643/20000)⟩⟩, ⟨.polynomial 23, [77, 42, 44, 82, 85, 79, 59], ⟨369, true, (42181/250000)⟩⟩, ⟨.polynomial 26, [79, 88, 85, 84, 46, 77, 52], ⟨237, true, (906/3125)⟩⟩, ⟨.polynomial 74, [74, 85, 80, 23, 8, 78, 53], ⟨357, true, (205177/1000000)⟩⟩, ⟨.polynomial 30, [49, 75, 88, 92, 22, 33, 68], ⟨257, true, (36859/250000)⟩⟩]
def state14 : List Endpoint := [⟨257, true, (36859/250000)⟩, ⟨357, true, (205177/1000000)⟩, ⟨237, true, (906/3125)⟩, ⟨369, true, (42181/250000)⟩, ⟨126, true, (5643/20000)⟩, ⟨26, true, (7617/31250)⟩, ⟨234, false, (8062/15625)⟩, ⟨67, true, (106711/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [26, 33, 8, 38, 32, 79, 31], ⟨68, true, (37771/200000)⟩⟩, ⟨.polynomial 76, [28, 75, 86, 37, 93, 15, 41], ⟨248, true, (163767/1000000)⟩⟩, ⟨.polynomial 77, [52, 77, 20, 90, 99, 11, 64], ⟨79, true, (100941/1000000)⟩⟩, ⟨.polynomial 31, [8, 97, 93], ⟨24, true, (26859/62500)⟩⟩, ⟨.polynomial 32, [36, 1, 86], ⟨39, true, (4363/8000)⟩⟩, ⟨.polynomial 33, [13, 2, 14], ⟨49, true, (530849/1000000)⟩⟩, ⟨.polynomial 34, [99, 18, 84], ⟨15, true, (320161/1000000)⟩⟩, ⟨.polynomial 78, [100, 4, 83], ⟨59, true, (286941/1000000)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (286941/1000000)⟩, ⟨15, true, (320161/1000000)⟩, ⟨49, true, (530849/1000000)⟩, ⟨39, true, (4363/8000)⟩, ⟨24, true, (26859/62500)⟩, ⟨79, true, (100941/1000000)⟩, ⟨248, true, (163767/1000000)⟩, ⟨68, true, (37771/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 79, [15, 5, 43], ⟨69, true, (208361/500000)⟩⟩, ⟨.polynomial 35, [11, 97, 91], ⟨239, true, (5949/12500)⟩⟩, ⟨.polynomial 80, [100, 23, 26], ⟨245, true, (15957/40000)⟩⟩, ⟨.polynomial 37, [11, 28, 89], ⟨125, true, (419081/1000000)⟩⟩, ⟨.polynomial 38, [12, 100, 88], ⟨259, true, (83359/250000)⟩⟩, ⟨.polynomial 81, [99, 96, 29], ⟨345, true, (288109/1000000)⟩⟩, ⟨.polynomial 82, [45, 96, 43], ⟨349, false, (699111/1000000)⟩⟩, ⟨.polynomial 83, [47, 52], ⟨36, true, (104537/500000)⟩⟩]
def state16 : List Endpoint := [⟨36, true, (104537/500000)⟩, ⟨349, false, (699111/1000000)⟩, ⟨345, true, (288109/1000000)⟩, ⟨259, true, (83359/250000)⟩, ⟨125, true, (419081/1000000)⟩, ⟨245, true, (15957/40000)⟩, ⟨239, true, (5949/12500)⟩, ⟨69, true, (208361/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [6, 58], ⟨236, true, (50537/250000)⟩⟩, ⟨.polynomial 45, [10], ⟨13, true, (320161/1000000)⟩⟩, ⟨.polynomial 46, [43], ⟨134, false, (665169/1000000)⟩⟩, ⟨.polynomial 47, [5], ⟨135, false, (711891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [93, 110, 114, 25, 43, 81], ⟨269, false, (586113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [94, 111, 115, 26, 3, 43, 2], ⟨136, false, (77629/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,9, false⟩, [95, 112, 116, 27, 17, 12, 7], ⟨369, false, (168663/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [96, 113, 117, 28, 42, 12], ⟨456, true, (22983/200000)⟩⟩]
def state17 : List Endpoint := [⟨456, true, (22983/200000)⟩, ⟨369, false, (168663/500000)⟩, ⟨136, false, (77629/200000)⟩, ⟨269, false, (586113/1000000)⟩, ⟨135, false, (711891/1000000)⟩, ⟨134, false, (665169/1000000)⟩, ⟨13, true, (320161/1000000)⟩, ⟨236, true, (50537/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [97, 114, 118, 29, 42, 115], ⟨146, true, (65133/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [98, 115, 119, 30, 19, 114], ⟨469, true, (183149/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [99, 116, 120, 31, 18, 13, 107], ⟨569, true, (157951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [99, 113, 121, 11, 20, 111, 52], ⟨156, true, (352189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [100, 114, 122, 12, 40, 79, 108], ⟨167, true, (112371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 6,8, true⟩, [99, 111, 26, 61, 28, 67, 103], ⟨678, true, (104291/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [96, 106, 27, 123, 35, 43, 66], ⟨267, true, (120839/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [97, 107, 28, 124, 125, 7, 5], ⟨467, true, (54927/500000)⟩⟩]
def state18 : List Endpoint := [⟨467, true, (54927/500000)⟩, ⟨267, true, (120839/500000)⟩, ⟨678, true, (104291/1000000)⟩, ⟨167, true, (112371/1000000)⟩, ⟨156, true, (352189/1000000)⟩, ⟨569, true, (157951/1000000)⟩, ⟨469, true, (183149/1000000)⟩, ⟨146, true, (65133/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨467, true, (54927/500000)⟩, ⟨267, true, (120839/500000)⟩, ⟨678, true, (104291/1000000)⟩, ⟨167, true, (112371/1000000)⟩, ⟨156, true, (352189/1000000)⟩, ⟨569, true, (157951/1000000)⟩, ⟨469, true, (183149/1000000)⟩, ⟨146, true, (65133/500000)⟩, ⟨456, true, (22983/200000)⟩, ⟨369, false, (168663/500000)⟩, ⟨136, false, (77629/200000)⟩, ⟨269, false, (586113/1000000)⟩, ⟨135, false, (711891/1000000)⟩, ⟨134, false, (665169/1000000)⟩, ⟨13, true, (320161/1000000)⟩, ⟨236, true, (50537/250000)⟩, ⟨349, false, (699111/1000000)⟩, ⟨345, true, (288109/1000000)⟩, ⟨259, true, (83359/250000)⟩, ⟨125, true, (419081/1000000)⟩, ⟨245, true, (15957/40000)⟩, ⟨239, true, (5949/12500)⟩, ⟨69, true, (208361/500000)⟩, ⟨15, true, (320161/1000000)⟩, ⟨39, true, (4363/8000)⟩, ⟨24, true, (26859/62500)⟩, ⟨79, true, (100941/1000000)⟩, ⟨248, true, (163767/1000000)⟩, ⟨357, true, (205177/1000000)⟩, ⟨237, true, (906/3125)⟩, ⟨369, true, (42181/250000)⟩, ⟨126, true, (5643/20000)⟩, ⟨234, false, (8062/15625)⟩, ⟨47, true, (282327/1000000)⟩, ⟨129, true, (132793/1000000)⟩, ⟨256, true, (25477/125000)⟩, ⟨14, true, (350151/1000000)⟩, ⟨358, true, (14741/100000)⟩, ⟨123, true, (202159/1000000)⟩, ⟨34, true, (387353/1000000)⟩, ⟨25, true, (125121/500000)⟩, ⟨479, false, (274909/1000000)⟩, ⟨478, false, (120309/250000)⟩, ⟨679, true, (102359/1000000)⟩, ⟨269, true, (209919/500000)⟩, ⟨278, false, (631509/1000000)⟩, ⟨126, false, (278607/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨139, true, (392617/1000000)⟩, ⟨137, true, (206617/1000000)⟩, ⟨457, false, (146483/500000)⟩, ⟨26, false, (435957/1000000)⟩, ⟨149, false, (239483/500000)⟩, ⟨145, false, (239483/500000)⟩, ⟨139, false, (326882397991/500000000000)⟩, ⟨345, false, (114229/250000)⟩, ⟨289, false, (432599/500000)⟩, ⟨129, false, (24816744917/50000000000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨245, false, (163117299103/250000000000)⟩, ⟨239, false, (145129/200000)⟩, ⟨89, false, (435973/500000)⟩, ⟨59, false, (19646251299/31250000000)⟩, ⟨58, false, (435973/500000)⟩, ⟨15, false, (29521080369/50000000000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨39, false, (404825461721/500000000000)⟩, ⟨35, false, (429926606801/500000000000)⟩, ⟨34, false, (23220326311/31250000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (135771/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (260517/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (260517/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (135771/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 33, 34, 35, 36, 38, 40, 43, 45, 50, 52, 54, 58, 60, 61, 62, 67, 68, 71, 75, 76, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [61, 79, 85, 29, 20, 17, 78], ⟨457, true, (157213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [61, 9, 36, 88, 90, 83, 38], ⟨368, true, (20151/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [61, 9, 33, 89, 59, 54], ⟨169, false, (433669/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,5, false⟩, [61, 9, 47, 90, 63, 21], ⟨256, false, (408377/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [15, 47, 89, 5, 29, 95, 70], ⟨47, false, (456191/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [16, 48, 90, 6, 91, 11], ⟨479, true, (150261/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [61, 14, 86, 89, 20, 42, 29], ⟨16, true, (65253/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [62, 15, 87, 90, 45, 95, 26], ⟨126, true, (155607/500000)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (155607/500000)⟩, ⟨16, true, (65253/200000)⟩, ⟨479, true, (150261/1000000)⟩, ⟨47, false, (456191/1000000)⟩, ⟨256, false, (408377/1000000)⟩, ⟨169, false, (433669/1000000)⟩, ⟨368, true, (20151/200000)⟩, ⟨457, true, (157213/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [63, 16, 88, 91, 29, 94, 26], ⟨269, true, (442659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [64, 17, 89, 92, 88, 3, 82], ⟨679, true, (52327/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [22, 85, 59, 38, 24, 33], ⟨17, true, (134747/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [65, 83, 90, 60, 91, 15, 16], ⟨567, true, (150397/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [65, 87, 89, 11, 37, 52, 106], ⟨27, true, (47229/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [66, 88, 90, 12, 68, 26], ⟨347, false, (495579/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [67, 89, 91, 13, 31, 26], ⟨357, false, (379497/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [67, 87, 9, 92, 54, 29, 39], ⟨37, true, (47117/125000)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (47117/125000)⟩, ⟨357, false, (379497/1000000)⟩, ⟨347, false, (495579/1000000)⟩, ⟨27, true, (47229/250000)⟩, ⟨567, true, (150397/1000000)⟩, ⟨17, true, (134747/1000000)⟩, ⟨679, true, (52327/500000)⟩, ⟨269, true, (442659/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [68, 88, 10, 93, 107, 9, 38], ⟨67, true, (57259/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [59, 19, 93, 17, 56, 1, 109], ⟨36, true, (211661/1000000)⟩⟩, ⟨.polynomial 48, [43, 78], ⟨25, true, (139073/500000)⟩⟩, ⟨.polynomial 1, [1, 110, 102], ⟨34, true, (397661/1000000)⟩⟩, ⟨.polynomial 84, [53, 46, 14], ⟨49, true, (533529/1000000)⟩⟩, ⟨.polynomial 50, [111, 10, 96], ⟨15, true, (320747/1000000)⟩⟩, ⟨.polynomial 51, [5, 48, 12], ⟨69, true, (434631/1000000)⟩⟩, ⟨.polynomial 85, [110, 15, 30], ⟨124, true, (6681/12500)⟩⟩]
def state21 : List Endpoint := [⟨124, true, (6681/12500)⟩, ⟨69, true, (434631/1000000)⟩, ⟨15, true, (320747/1000000)⟩, ⟨49, true, (533529/1000000)⟩, ⟨34, true, (397661/1000000)⟩, ⟨25, true, (139073/500000)⟩, ⟨36, true, (211661/1000000)⟩, ⟨67, true, (57259/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨124, true, (6681/12500)⟩, ⟨69, true, (434631/1000000)⟩, ⟨15, true, (320747/1000000)⟩, ⟨49, true, (533529/1000000)⟩, ⟨34, true, (397661/1000000)⟩, ⟨25, true, (139073/500000)⟩, ⟨67, true, (57259/250000)⟩, ⟨37, true, (47117/125000)⟩, ⟨357, false, (379497/1000000)⟩, ⟨347, false, (495579/1000000)⟩, ⟨27, true, (47229/250000)⟩, ⟨567, true, (150397/1000000)⟩, ⟨679, true, (52327/500000)⟩, ⟨269, true, (442659/1000000)⟩, ⟨16, true, (65253/200000)⟩, ⟨479, true, (150261/1000000)⟩, ⟨47, false, (456191/1000000)⟩, ⟨256, false, (408377/1000000)⟩, ⟨169, false, (433669/1000000)⟩, ⟨368, true, (20151/200000)⟩, ⟨457, true, (157213/1000000)⟩, ⟨678, true, (104291/1000000)⟩, ⟨167, true, (112371/1000000)⟩, ⟨569, true, (157951/1000000)⟩, ⟨469, true, (183149/1000000)⟩, ⟨456, true, (22983/200000)⟩, ⟨369, false, (168663/500000)⟩, ⟨136, false, (77629/200000)⟩, ⟨269, false, (586113/1000000)⟩, ⟨135, false, (711891/1000000)⟩, ⟨13, true, (320161/1000000)⟩, ⟨236, true, (50537/250000)⟩, ⟨349, false, (699111/1000000)⟩, ⟨239, true, (5949/12500)⟩, ⟨24, true, (26859/62500)⟩, ⟨248, true, (163767/1000000)⟩, ⟨369, true, (42181/250000)⟩, ⟨234, false, (8062/15625)⟩, ⟨129, true, (132793/1000000)⟩, ⟨479, false, (274909/1000000)⟩, ⟨478, false, (120309/250000)⟩, ⟨278, false, (631509/1000000)⟩, ⟨126, false, (278607/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨139, true, (392617/1000000)⟩, ⟨137, true, (206617/1000000)⟩, ⟨457, false, (146483/500000)⟩, ⟨26, false, (435957/1000000)⟩, ⟨149, false, (239483/500000)⟩, ⟨145, false, (239483/500000)⟩, ⟨345, false, (114229/250000)⟩, ⟨289, false, (432599/500000)⟩, ⟨129, false, (24816744917/50000000000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨245, false, (163117299103/250000000000)⟩, ⟨239, false, (145129/200000)⟩, ⟨89, false, (435973/500000)⟩, ⟨59, false, (19646251299/31250000000)⟩, ⟨58, false, (435973/500000)⟩, ⟨15, false, (29521080369/50000000000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨39, false, (404825461721/500000000000)⟩, ⟨35, false, (429926606801/500000000000)⟩, ⟨34, false, (23220326311/31250000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (135771/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (260517/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (135771/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 26, 27, 29, 30, 32, 33, 34, 35, 36, 38, 39, 40, 45, 49, 51, 54, 56, 58, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 114, 115, 117, 118, 119] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 86, [81, 13, 24], ⟨249, true, (89851/125000)⟩⟩, ⟨.polynomial 86, [54, 82, 14], ⟨469, false, (329539/1000000)⟩⟩, ⟨.polynomial 87, [30, 82, 14], ⟨267, false, (388459/1000000)⟩⟩, ⟨.polynomial 88, [81, 78, 28], ⟨345, true, (60183/200000)⟩⟩, ⟨.polynomial 89, [82, 40, 28], ⟨349, true, (444873/1000000)⟩⟩, ⟨.polynomial 3, [25, 77, 75], ⟨145, true, (343213/1000000)⟩⟩, ⟨.polynomial 4, [78, 21, 73], ⟨149, true, (336261/1000000)⟩⟩, ⟨.polynomial 53, [77, 18, 29], ⟨156, true, (44471/125000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (44471/125000)⟩, ⟨149, true, (336261/1000000)⟩, ⟨145, true, (343213/1000000)⟩, ⟨349, true, (444873/1000000)⟩, ⟨345, true, (60183/200000)⟩, ⟨267, false, (388459/1000000)⟩, ⟨469, false, (329539/1000000)⟩, ⟨249, true, (89851/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 90, [30, 75, 20], ⟨169, true, (12401/40000)⟩⟩, ⟨.polynomial 7, [43, 47, 95, 8, 63], ⟨29, true, (38021/250000)⟩⟩, ⟨.polynomial 91, [92, 9, 43, 45, 61], ⟨234, true, (167347/1000000)⟩⟩, ⟨.polynomial 54, [98, 55, 41, 44, 73], ⟨123, true, (233291/1000000)⟩⟩, ⟨.polynomial 55, [0, 89, 94, 91, 49], ⟨138, true, (67981/500000)⟩⟩, ⟨.polynomial 56, [1, 88, 44, 89, 40], ⟨235, true, (338737/1000000)⟩⟩, ⟨.polynomial 57, [90, 33, 89, 1, 41], ⟨358, true, (3471/20000)⟩⟩, ⟨.polynomial 13, [99, 14, 18, 96, 80], ⟨469, true, (187259/1000000)⟩⟩]
def state23 : List Endpoint := [⟨469, true, (187259/1000000)⟩, ⟨358, true, (3471/20000)⟩, ⟨235, true, (338737/1000000)⟩, ⟨138, true, (67981/500000)⟩, ⟨123, true, (233291/1000000)⟩, ⟨234, true, (167347/1000000)⟩, ⟨29, true, (38021/250000)⟩, ⟨169, true, (12401/40000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 58, [101, 10, 18, 12, 45], ⟨45, true, (397407/1000000)⟩⟩, ⟨.polynomial 61, [47, 11, 19, 96, 46], ⟨14, true, (389109/1000000)⟩⟩, ⟨.polynomial 64, [102, 31, 19, 99, 16], ⟨26, true, (123791/500000)⟩⟩, ⟨.polynomial 92, [0, 10, 33, 32, 62], ⟨126, true, (42387/125000)⟩⟩, ⟨.polynomial 93, [104, 11, 34, 4, 63], ⟨146, true, (13787/100000)⟩⟩, ⟨.polynomial 65, [52, 13, 1, 96, 48], ⟨256, true, (266533/1000000)⟩⟩, ⟨.polynomial 65, [53, 14, 2, 97, 39], ⟨136, true, (15833/62500)⟩⟩, ⟨.polynomial 66, [54, 46, 36, 98, 40], ⟨369, true, (178993/1000000)⟩⟩]
def state24 : List Endpoint := [⟨369, true, (178993/1000000)⟩, ⟨136, true, (15833/62500)⟩, ⟨256, true, (266533/1000000)⟩, ⟨146, true, (13787/100000)⟩, ⟨126, true, (42387/125000)⟩, ⟨26, true, (123791/500000)⟩, ⟨14, true, (389109/1000000)⟩, ⟨45, true, (397407/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 94, [105, 16, 2, 3, 66], ⟨456, true, (5013/40000)⟩⟩, ⟨.polynomial 95, [35, 37, 31, 105, 22], ⟨79, true, (1652/15625)⟩⟩, ⟨.polynomial 67, [33, 96, 109, 71, 34], ⟨17, true, (71503/500000)⟩⟩, ⟨.polynomial 69, [26, 39, 107, 11, 55], ⟨479, true, (7903/50000)⟩⟩, ⟨.polynomial 70, [24, 1, 22, 35, 107, 111, 57], ⟨47, true, (310241/1000000)⟩⟩, ⟨.polynomial 96, [25, 3, 102, 36, 24, 112, 45], ⟨359, true, (59319/250000)⟩⟩, ⟨.polynomial 71, [22, 37, 7, 113, 105, 3, 59], ⟨67, true, (4803/20000)⟩⟩, ⟨.polynomial 72, [58, 86, 107, 112, 106, 31, 23], ⟨234, false, (215083/500000)⟩⟩]
def state25 : List Endpoint := [⟨234, false, (215083/500000)⟩, ⟨67, true, (4803/20000)⟩, ⟨359, true, (59319/250000)⟩, ⟨47, true, (310241/1000000)⟩, ⟨479, true, (7903/50000)⟩, ⟨17, true, (71503/500000)⟩, ⟨79, true, (1652/15625)⟩, ⟨456, true, (5013/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 22, [66, 107, 113, 117, 116, 18, 82], ⟨26, true, (266953/1000000)⟩⟩, ⟨.polynomial 97, [67, 10, 15, 64, 119, 111, 87], ⟨36, true, (120383/500000)⟩⟩, ⟨.polynomial 98, [120, 10, 48, 67, 1, 78, 96], ⟨126, true, (10681/31250)⟩⟩, ⟨.polynomial 26, [109, 35, 115, 114, 68, 107, 83], ⟨237, true, (59471/200000)⟩⟩, ⟨.polynomial 74, [104, 115, 110, 30, 6, 108, 84], ⟨357, true, (5347/25000)⟩⟩, ⟨.polynomial 99, [113, 121, 39, 115, 67, 12, 100], ⟨146, true, (70047/500000)⟩⟩, ⟨.polynomial 30, [72, 106, 37, 121, 28, 58, 99], ⟨257, true, (7981/50000)⟩⟩, ⟨.polynomial 100, [73, 106, 38, 12, 29, 111, 100], ⟨127, true, (95793/500000)⟩⟩]
def state26 : List Endpoint := [⟨127, true, (95793/500000)⟩, ⟨257, true, (7981/50000)⟩, ⟨146, true, (70047/500000)⟩, ⟨357, true, (5347/25000)⟩, ⟨237, true, (59471/200000)⟩, ⟨126, true, (10681/31250)⟩, ⟨36, true, (120383/500000)⟩, ⟨26, true, (266953/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨127, true, (95793/500000)⟩, ⟨257, true, (7981/50000)⟩, ⟨146, true, (70047/500000)⟩, ⟨357, true, (5347/25000)⟩, ⟨237, true, (59471/200000)⟩, ⟨126, true, (10681/31250)⟩, ⟨36, true, (120383/500000)⟩, ⟨26, true, (266953/1000000)⟩, ⟨234, false, (215083/500000)⟩, ⟨67, true, (4803/20000)⟩, ⟨47, true, (310241/1000000)⟩, ⟨479, true, (7903/50000)⟩, ⟨17, true, (71503/500000)⟩, ⟨456, true, (5013/40000)⟩, ⟨369, true, (178993/1000000)⟩, ⟨256, true, (266533/1000000)⟩, ⟨14, true, (389109/1000000)⟩, ⟨45, true, (397407/1000000)⟩, ⟨469, true, (187259/1000000)⟩, ⟨358, true, (3471/20000)⟩, ⟨123, true, (233291/1000000)⟩, ⟨234, true, (167347/1000000)⟩, ⟨149, true, (336261/1000000)⟩, ⟨145, true, (343213/1000000)⟩, ⟨34, true, (397661/1000000)⟩, ⟨25, true, (139073/500000)⟩, ⟨37, true, (47117/125000)⟩, ⟨347, false, (495579/1000000)⟩, ⟨679, true, (52327/500000)⟩, ⟨269, true, (442659/1000000)⟩, ⟨16, true, (65253/200000)⟩, ⟨47, false, (456191/1000000)⟩, ⟨169, false, (433669/1000000)⟩, ⟨368, true, (20151/200000)⟩, ⟨678, true, (104291/1000000)⟩, ⟨369, false, (168663/500000)⟩, ⟨136, false, (77629/200000)⟩, ⟨349, false, (699111/1000000)⟩, ⟨479, false, (274909/1000000)⟩, ⟨478, false, (120309/250000)⟩, ⟨278, false, (631509/1000000)⟩, ⟨126, false, (278607/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨139, true, (392617/1000000)⟩, ⟨137, true, (206617/1000000)⟩, ⟨457, false, (146483/500000)⟩, ⟨26, false, (435957/1000000)⟩, ⟨149, false, (239483/500000)⟩, ⟨145, false, (239483/500000)⟩, ⟨345, false, (114229/250000)⟩, ⟨289, false, (432599/500000)⟩, ⟨129, false, (24816744917/50000000000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨245, false, (163117299103/250000000000)⟩, ⟨239, false, (145129/200000)⟩, ⟨89, false, (435973/500000)⟩, ⟨59, false, (19646251299/31250000000)⟩, ⟨58, false, (435973/500000)⟩, ⟨15, false, (29521080369/50000000000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨39, false, (404825461721/500000000000)⟩, ⟨34, false, (23220326311/31250000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (135771/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (260517/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 22, 23, 24, 25, 28, 29, 33, 34, 44, 45, 47, 49, 52, 53, 54, 56, 58, 59, 61, 66, 67, 72, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 75, [24, 34, 10, 33, 26, 69, 27], ⟨68, true, (108747/500000)⟩⟩, ⟨.polynomial 101, [78, 65, 23, 34, 44, 70, 38], ⟨168, true, (17/100)⟩⟩, ⟨.polynomial 76, [23, 66, 77, 31, 82, 20, 37], ⟨248, true, (54951/250000)⟩⟩, ⟨.polynomial 102, [86, 31, 33, 81, 10, 68, 44], ⟨79, true, (29119/250000)⟩⟩, ⟨.polynomial 31, [11, 86, 83], ⟨24, true, (452953/1000000)⟩⟩, ⟨.polynomial 103, [11, 87, 81], ⟨34, true, (213383/500000)⟩⟩, ⟨.polynomial 32, [32, 2, 78], ⟨39, true, (146603/250000)⟩⟩, ⟨.polynomial 104, [38, 88, 52], ⟨45, false, (656157/1000000)⟩⟩]
def state27 : List Endpoint := [⟨45, false, (656157/1000000)⟩, ⟨39, true, (146603/250000)⟩, ⟨34, true, (213383/500000)⟩, ⟨24, true, (452953/1000000)⟩, ⟨79, true, (29119/250000)⟩, ⟨248, true, (54951/250000)⟩, ⟨168, true, (17/100)⟩, ⟨68, true, (108747/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 105, [90, 7, 77], ⟨48, true, (201747/500000)⟩⟩, ⟨.polynomial 33, [19, 5, 20], ⟨49, true, (584777/1000000)⟩⟩, ⟨.polynomial 34, [91, 22, 78], ⟨15, true, (164503/500000)⟩⟩, ⟨.polynomial 78, [92, 7, 77], ⟨59, true, (75619/250000)⟩⟩, ⟨.polynomial 79, [21, 8, 40], ⟨69, true, (2883/6250)⟩⟩, ⟨.polynomial 35, [17, 91, 85], ⟨239, true, (96671/200000)⟩⟩, ⟨.polynomial 80, [93, 29, 27], ⟨245, true, (242429/500000)⟩⟩, ⟨.polynomial 106, [94, 20, 17], ⟨124, true, (287443/500000)⟩⟩]
def state28 : List Endpoint := [⟨124, true, (287443/500000)⟩, ⟨245, true, (242429/500000)⟩, ⟨239, true, (96671/200000)⟩, ⟨69, true, (2883/6250)⟩, ⟨59, true, (75619/250000)⟩, ⟨15, true, (164503/500000)⟩, ⟨49, true, (584777/1000000)⟩, ⟨48, true, (201747/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [95, 68, 34], ⟨269, false, (584939/1000000)⟩⟩, ⟨.polynomial 36, [96, 46, 35], ⟨249, true, (361459/500000)⟩⟩, ⟨.polynomial 107, [70, 96, 29], ⟨247, false, (307069/500000)⟩⟩, ⟨.polynomial 37, [20, 19, 87], ⟨125, true, (222103/500000)⟩⟩, ⟨.polynomial 38, [21, 98, 86], ⟨259, true, (17281/50000)⟩⟩, ⟨.polynomial 81, [97, 94, 34], ⟨345, true, (12453/40000)⟩⟩, ⟨.polynomial 82, [49, 94, 60], ⟨349, false, (42343/62500)⟩⟩, ⟨.polynomial 108, [59, 37, 55], ⟨139, false, (642821/1000000)⟩⟩]
def state29 : List Endpoint := [⟨139, false, (642821/1000000)⟩, ⟨349, false, (42343/62500)⟩, ⟨345, true, (12453/40000)⟩, ⟨259, true, (17281/50000)⟩, ⟨125, true, (222103/500000)⟩, ⟨247, false, (307069/500000)⟩, ⟨249, true, (361459/500000)⟩, ⟨269, false, (584939/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 109, [94, 35, 89], ⟨149, true, (17203/50000)⟩⟩, ⟨.polynomial 110, [94, 43, 89], ⟨489, true, (373259/1000000)⟩⟩, ⟨.polynomial 44, [12, 9], ⟨236, true, (103489/500000)⟩⟩, ⟨.polynomial 45, [16], ⟨13, true, (164503/500000)⟩⟩, ⟨.polynomial 46, [51], ⟨134, false, (656787/1000000)⟩⟩, ⟨.polynomial 47, [7], ⟨135, false, (27547/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [93, 109, 112, 37, 2, 50, 1], ⟨136, false, (94073/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,9, false⟩, [94, 110, 113, 38, 24, 17, 8], ⟨369, false, (314921/1000000)⟩⟩]
def state30 : List Endpoint := [⟨369, false, (314921/1000000)⟩, ⟨136, false, (94073/250000)⟩, ⟨135, false, (27547/40000)⟩, ⟨134, false, (656787/1000000)⟩, ⟨13, true, (164503/500000)⟩, ⟨236, true, (103489/500000)⟩, ⟨489, true, (373259/1000000)⟩, ⟨149, true, (17203/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [95, 111, 114, 39, 49, 17], ⟨456, true, (131923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [96, 112, 115, 40, 49, 17], ⟨146, true, (9009/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,8, true⟩, [97, 113, 116, 41, 25, 31], ⟨468, true, (233/2500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [98, 114, 117, 42, 25, 17], ⟨469, true, (195537/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [99, 115, 118, 43, 24, 15, 107], ⟨569, true, (10131/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [100, 116, 119, 44, 49, 37, 107], ⟨167, true, (57609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [100, 114, 120, 44, 27, 112, 61], ⟨156, true, (360403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 6,8, true⟩, [100, 111, 35, 65, 38, 72, 103], ⟨678, true, (21683/200000)⟩⟩]
def state31 : List Endpoint := [⟨678, true, (21683/200000)⟩, ⟨156, true, (360403/1000000)⟩, ⟨167, true, (57609/500000)⟩, ⟨569, true, (10131/62500)⟩, ⟨469, true, (195537/1000000)⟩, ⟨468, true, (233/2500)⟩, ⟨146, true, (9009/62500)⟩, ⟨456, true, (131923/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [99, 108, 52, 121, 34, 18, 117], ⟨347, true, (18127/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [98, 107, 37, 122, 36, 26, 23], ⟨247, true, (498799/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [99, 108, 38, 123, 49, 57, 71], ⟨267, true, (292649/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [100, 109, 39, 124, 125, 10, 7], ⟨467, true, (115379/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [99, 116, 122, 48, 29, 22, 115], ⟨457, true, (85601/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [99, 12, 60, 124, 125, 120, 64], ⟨368, true, (104481/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [99, 12, 51, 125, 97, 93], ⟨169, false, (432397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,4, true⟩, [28, 3, 4, 126, 28], ⟨246, false, (20611/100000)⟩⟩]
def state32 : List Endpoint := [⟨246, false, (20611/100000)⟩, ⟨169, false, (432397/1000000)⟩, ⟨368, true, (104481/1000000)⟩, ⟨457, true, (85601/500000)⟩, ⟨467, true, (115379/1000000)⟩, ⟨267, true, (292649/1000000)⟩, ⟨247, true, (498799/1000000)⟩, ⟨347, true, (18127/50000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨246, false, (20611/100000)⟩, ⟨169, false, (432397/1000000)⟩, ⟨368, true, (104481/1000000)⟩, ⟨457, true, (85601/500000)⟩, ⟨467, true, (115379/1000000)⟩, ⟨267, true, (292649/1000000)⟩, ⟨247, true, (498799/1000000)⟩, ⟨347, true, (18127/50000)⟩, ⟨678, true, (21683/200000)⟩, ⟨156, true, (360403/1000000)⟩, ⟨167, true, (57609/500000)⟩, ⟨569, true, (10131/62500)⟩, ⟨469, true, (195537/1000000)⟩, ⟨468, true, (233/2500)⟩, ⟨146, true, (9009/62500)⟩, ⟨456, true, (131923/1000000)⟩, ⟨369, false, (314921/1000000)⟩, ⟨136, false, (94073/250000)⟩, ⟨135, false, (27547/40000)⟩, ⟨134, false, (656787/1000000)⟩, ⟨13, true, (164503/500000)⟩, ⟨236, true, (103489/500000)⟩, ⟨489, true, (373259/1000000)⟩, ⟨149, true, (17203/50000)⟩, ⟨139, false, (642821/1000000)⟩, ⟨345, true, (12453/40000)⟩, ⟨259, true, (17281/50000)⟩, ⟨125, true, (222103/500000)⟩, ⟨249, true, (361459/500000)⟩, ⟨124, true, (287443/500000)⟩, ⟨239, true, (96671/200000)⟩, ⟨69, true, (2883/6250)⟩, ⟨59, true, (75619/250000)⟩, ⟨15, true, (164503/500000)⟩, ⟨45, false, (656157/1000000)⟩, ⟨39, true, (146603/250000)⟩, ⟨34, true, (213383/500000)⟩, ⟨24, true, (452953/1000000)⟩, ⟨79, true, (29119/250000)⟩, ⟨248, true, (54951/250000)⟩, ⟨168, true, (17/100)⟩, ⟨357, true, (5347/25000)⟩, ⟨237, true, (59471/200000)⟩, ⟨234, false, (215083/500000)⟩, ⟨47, true, (310241/1000000)⟩, ⟨479, true, (7903/50000)⟩, ⟨369, true, (178993/1000000)⟩, ⟨256, true, (266533/1000000)⟩, ⟨14, true, (389109/1000000)⟩, ⟨123, true, (233291/1000000)⟩, ⟨25, true, (139073/500000)⟩, ⟨679, true, (52327/500000)⟩, ⟨269, true, (442659/1000000)⟩, ⟨478, false, (120309/250000)⟩, ⟨278, false, (631509/1000000)⟩, ⟨126, false, (278607/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨139, true, (392617/1000000)⟩, ⟨137, true, (206617/1000000)⟩, ⟨457, false, (146483/500000)⟩, ⟨26, false, (435957/1000000)⟩, ⟨149, false, (239483/500000)⟩, ⟨145, false, (239483/500000)⟩, ⟨345, false, (114229/250000)⟩, ⟨289, false, (432599/500000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨245, false, (163117299103/250000000000)⟩, ⟨89, false, (435973/500000)⟩, ⟨58, false, (435973/500000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨39, false, (404825461721/500000000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (135771/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (260517/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 32, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 51, 52, 56, 58, 59, 62, 63, 64, 68, 73, 76, 77, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 104, 106, 108, 109, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,5, false⟩, [65, 12, 52, 87, 67, 26], ⟨256, false, (198863/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [66, 13, 53, 88, 66], ⟨269, false, (576661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [67, 14, 54, 89, 68, 25], ⟨146, false, (54671/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [68, 48, 89, 9, 67, 25], ⟨789, false, (116639/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [2, 55, 90, 9, 41, 94, 74], ⟨47, false, (441063/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,4, true⟩, [3, 56, 91, 10, 5, 70], ⟨247, false, (601887/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [4, 57, 92, 11, 34, 18], ⟨479, true, (40683/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [70, 22, 88, 91, 27, 55, 40], ⟨16, true, (341239/1000000)⟩⟩]
def state33 : List Endpoint := [⟨16, true, (341239/1000000)⟩, ⟨479, true, (40683/250000)⟩, ⟨247, false, (601887/1000000)⟩, ⟨47, false, (441063/1000000)⟩, ⟨789, false, (116639/500000)⟩, ⟨146, false, (54671/200000)⟩, ⟨269, false, (576661/1000000)⟩, ⟨256, false, (198863/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [71, 23, 89, 92, 57, 37, 35], ⟨126, true, (86437/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [72, 24, 90, 93, 39, 37, 35], ⟨269, true, (231091/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [73, 25, 91, 94, 90, 3, 85], ⟨679, true, (107193/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [29, 88, 69, 52, 31, 44], ⟨17, true, (71569/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [36, 86, 92, 70, 93, 21, 23], ⟨567, true, (30779/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [75, 90, 91, 16, 50, 63, 104], ⟨27, true, (4971/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [76, 91, 92, 17, 77, 33], ⟨347, false, (122613/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [77, 92, 93, 18, 40, 33], ⟨357, false, (90197/250000)⟩⟩]
def state34 : List Endpoint := [⟨357, false, (90197/250000)⟩, ⟨347, false, (122613/250000)⟩, ⟨27, true, (4971/25000)⟩, ⟨567, true, (30779/200000)⟩, ⟨17, true, (71569/500000)⟩, ⟨679, true, (107193/1000000)⟩, ⟨269, true, (231091/500000)⟩, ⟨126, true, (86437/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [77, 90, 9, 94, 52, 36, 51], ⟨37, true, (397967/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [78, 91, 10, 95, 107, 9, 48], ⟨67, true, (248849/1000000)⟩⟩, ⟨.polynomial 2, [1, 56, 98], ⟨39, true, (607443/1000000)⟩⟩, ⟨.polynomial 84, [63, 57, 12], ⟨49, true, (589449/1000000)⟩⟩, ⟨.polynomial 50, [109, 8, 97], ⟨15, true, (164569/500000)⟩⟩, ⟨.polynomial 51, [3, 59, 10], ⟨69, true, (236259/500000)⟩⟩, ⟨.polynomial 111, [109, 69, 37], ⟨245, true, (7679/15625)⟩⟩, ⟨.polynomial 85, [110, 14, 37], ⟨124, true, (145723/250000)⟩⟩]
def state35 : List Endpoint := [⟨124, true, (145723/250000)⟩, ⟨245, true, (7679/15625)⟩, ⟨69, true, (236259/500000)⟩, ⟨15, true, (164569/500000)⟩, ⟨49, true, (589449/1000000)⟩, ⟨39, true, (607443/1000000)⟩, ⟨67, true, (248849/1000000)⟩, ⟨37, true, (397967/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 112, [111, 29, 28], ⟨247, true, (125257/250000)⟩⟩, ⟨.polynomial 86, [90, 112, 15], ⟨469, false, (4844/15625)⟩⟩, ⟨.polynomial 113, [1, 112, 19], ⟨249, true, (18919/25000)⟩⟩, ⟨.polynomial 87, [32, 113, 16], ⟨269, true, (246421/500000)⟩⟩, ⟨.polynomial 87, [26, 114, 17], ⟨267, false, (94117/250000)⟩⟩, ⟨.polynomial 88, [113, 110, 44], ⟨345, true, (317923/1000000)⟩⟩, ⟨.polynomial 89, [114, 76, 42], ⟨349, true, (46753/100000)⟩⟩, ⟨.polynomial 3, [34, 109, 108], ⟨145, true, (178601/500000)⟩⟩]
def state36 : List Endpoint := [⟨145, true, (178601/500000)⟩, ⟨349, true, (46753/100000)⟩, ⟨345, true, (317923/1000000)⟩, ⟨267, false, (94117/250000)⟩, ⟨269, true, (246421/500000)⟩, ⟨249, true, (18919/25000)⟩, ⟨469, false, (4844/15625)⟩, ⟨247, true, (125257/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨145, true, (178601/500000)⟩, ⟨349, true, (46753/100000)⟩, ⟨345, true, (317923/1000000)⟩, ⟨267, false, (94117/250000)⟩, ⟨269, true, (246421/500000)⟩, ⟨249, true, (18919/25000)⟩, ⟨469, false, (4844/15625)⟩, ⟨247, true, (125257/250000)⟩, ⟨124, true, (145723/250000)⟩, ⟨245, true, (7679/15625)⟩, ⟨69, true, (236259/500000)⟩, ⟨15, true, (164569/500000)⟩, ⟨49, true, (589449/1000000)⟩, ⟨39, true, (607443/1000000)⟩, ⟨37, true, (397967/1000000)⟩, ⟨357, false, (90197/250000)⟩, ⟨347, false, (122613/250000)⟩, ⟨27, true, (4971/25000)⟩, ⟨567, true, (30779/200000)⟩, ⟨679, true, (107193/1000000)⟩, ⟨16, true, (341239/1000000)⟩, ⟨247, false, (601887/1000000)⟩, ⟨47, false, (441063/1000000)⟩, ⟨789, false, (116639/500000)⟩, ⟨146, false, (54671/200000)⟩, ⟨269, false, (576661/1000000)⟩, ⟨256, false, (198863/500000)⟩, ⟨169, false, (432397/1000000)⟩, ⟨368, true, (104481/1000000)⟩, ⟨457, true, (85601/500000)⟩, ⟨267, true, (292649/1000000)⟩, ⟨347, true, (18127/50000)⟩, ⟨678, true, (21683/200000)⟩, ⟨167, true, (57609/500000)⟩, ⟨569, true, (10131/62500)⟩, ⟨468, true, (233/2500)⟩, ⟨146, true, (9009/62500)⟩, ⟨369, false, (314921/1000000)⟩, ⟨136, false, (94073/250000)⟩, ⟨135, false, (27547/40000)⟩, ⟨134, false, (656787/1000000)⟩, ⟨13, true, (164503/500000)⟩, ⟨236, true, (103489/500000)⟩, ⟨239, true, (96671/200000)⟩, ⟨59, true, (75619/250000)⟩, ⟨45, false, (656157/1000000)⟩, ⟨24, true, (452953/1000000)⟩, ⟨248, true, (54951/250000)⟩, ⟨168, true, (17/100)⟩, ⟨237, true, (59471/200000)⟩, ⟨234, false, (215083/500000)⟩, ⟨47, true, (310241/1000000)⟩, ⟨369, true, (178993/1000000)⟩, ⟨478, false, (120309/250000)⟩, ⟨278, false, (631509/1000000)⟩, ⟨126, false, (278607/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨139, true, (392617/1000000)⟩, ⟨137, true, (206617/1000000)⟩, ⟨457, false, (146483/500000)⟩, ⟨26, false, (435957/1000000)⟩, ⟨149, false, (239483/500000)⟩, ⟨289, false, (432599/500000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨245, false, (163117299103/250000000000)⟩, ⟨89, false, (435973/500000)⟩, ⟨58, false, (435973/500000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨39, false, (404825461721/500000000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (135771/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (260517/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 39, 40, 42, 43, 45, 46, 48, 49, 50, 51, 52, 53, 62, 64, 66, 69, 71, 72, 74, 75, 76, 78, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 114, [36, 35, 48], ⟨148, true, (25459/62500)⟩⟩, ⟨.polynomial 53, [76, 19, 34], ⟨156, true, (362113/1000000)⟩⟩, ⟨.polynomial 90, [35, 74, 21], ⟨169, true, (315411/1000000)⟩⟩, ⟨.polynomial 115, [52, 50, 88, 10, 57], ⟨234, true, (88641/500000)⟩⟩, ⟨.polynomial 116, [0, 87, 47, 11, 67], ⟨237, true, (149481/500000)⟩⟩, ⟨.polynomial 91, [90, 10, 48, 52, 67], ⟨234, true, (10207/50000)⟩⟩, ⟨.polynomial 54, [95, 63, 47, 49, 75], ⟨123, true, (241511/1000000)⟩⟩, ⟨.polynomial 55, [0, 88, 92, 89, 57], ⟨138, true, (82429/500000)⟩⟩]
def state37 : List Endpoint := [⟨138, true, (82429/500000)⟩, ⟨123, true, (241511/1000000)⟩, ⟨234, true, (10207/50000)⟩, ⟨237, true, (149481/500000)⟩, ⟨234, true, (88641/500000)⟩, ⟨169, true, (315411/1000000)⟩, ⟨156, true, (362113/1000000)⟩, ⟨148, true, (25459/62500)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 117, [93, 9, 51, 89, 58], ⟨389, true, (205577/1000000)⟩⟩, ⟨.polynomial 57, [89, 37, 88, 1, 47], ⟨358, true, (11971/62500)⟩⟩, ⟨.polynomial 118, [97, 17, 61, 94, 80], ⟨467, true, (121307/1000000)⟩⟩, ⟨.polynomial 61, [52, 11, 22, 93, 50], ⟨14, true, (209833/500000)⟩⟩, ⟨.polynomial 64, [99, 16, 22, 96, 18], ⟨26, true, (289593/1000000)⟩⟩, ⟨.polynomial 64, [100, 17, 23, 97, 73], ⟨469, true, (102967/500000)⟩⟩, ⟨.polynomial 92, [1, 11, 34, 18, 70], ⟨126, true, (397871/1000000)⟩⟩, ⟨.polynomial 93, [102, 12, 35, 1, 71], ⟨146, true, (152707/1000000)⟩⟩]
def state38 : List Endpoint := [⟨146, true, (152707/1000000)⟩, ⟨126, true, (397871/1000000)⟩, ⟨469, true, (102967/500000)⟩, ⟨26, true, (289593/1000000)⟩, ⟨14, true, (209833/500000)⟩, ⟨467, true, (121307/1000000)⟩, ⟨358, true, (11971/62500)⟩, ⟨389, true, (205577/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 119, [58, 2, 100, 68, 41], ⟨346, true, (102781/1000000)⟩⟩, ⟨.polynomial 65, [59, 15, 2, 96, 55], ⟨256, true, (37189/125000)⟩⟩, ⟨.polynomial 65, [60, 16, 3, 97, 44], ⟨136, true, (140739/500000)⟩⟩, ⟨.polynomial 65, [45, 57, 4, 98, 17], ⟨236, false, (77779/250000)⟩⟩, ⟨.polynomial 66, [62, 54, 24, 99, 46], ⟨369, true, (49899/250000)⟩⟩, ⟨.polynomial 120, [63, 92, 25, 49, 58], ⟨268, true, (28079/125000)⟩⟩, ⟨.polynomial 94, [106, 20, 4, 6, 77], ⟨456, true, (141971/1000000)⟩⟩, ⟨.polynomial 121, [107, 55, 1, 12, 26], ⟨468, true, (99163/1000000)⟩⟩]
def state39 : List Endpoint := [⟨468, true, (99163/1000000)⟩, ⟨456, true, (141971/1000000)⟩, ⟨268, true, (28079/125000)⟩, ⟨369, true, (49899/250000)⟩, ⟨236, false, (77779/250000)⟩, ⟨136, true, (140739/500000)⟩, ⟨256, true, (37189/125000)⟩, ⟨346, true, (102781/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 122, [41, 53, 110, 31, 46], ⟨257, true, (7313/40000)⟩⟩, ⟨.polynomial 67, [39, 100, 111, 83, 40], ⟨17, true, (155843/1000000)⟩⟩, ⟨.polynomial 123, [33, 101, 1, 102, 85], ⟨127, true, (54271/250000)⟩⟩, ⟨.polynomial 69, [32, 46, 110, 13, 52], ⟨479, true, (86941/500000)⟩⟩, ⟨.polynomial 124, [70, 40, 7, 74, 71, 115, 53], ⟨34, true, (446297/1000000)⟩⟩, ⟨.polynomial 125, [38, 3, 29, 46, 37, 115, 51], ⟨125, true, (457587/1000000)⟩⟩, ⟨.polynomial 70, [69, 52, 32, 4, 112, 116, 30], ⟨37, false, (143999/250000)⟩⟩, ⟨.polynomial 70, [33, 5, 31, 45, 113, 117, 53], ⟨135, true, (108899/200000)⟩⟩]
def state40 : List Endpoint := [⟨135, true, (108899/200000)⟩, ⟨37, false, (143999/250000)⟩, ⟨125, true, (457587/1000000)⟩, ⟨34, true, (446297/1000000)⟩, ⟨479, true, (86941/500000)⟩, ⟨127, true, (54271/250000)⟩, ⟨17, true, (155843/1000000)⟩, ⟨257, true, (7313/40000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 70, [34, 6, 32, 46, 114, 118, 71], ⟨47, true, (348723/1000000)⟩⟩, ⟨.polynomial 71, [31, 47, 14, 119, 112, 7, 72], ⟨67, true, (33539/125000)⟩⟩, ⟨.polynomial 126, [2, 80, 45, 28, 75, 43, 98], ⟨35, true, (145901/250000)⟩⟩, ⟨.polynomial 127, [14, 81, 45, 29, 48, 119, 98], ⟨36, true, (70319/250000)⟩⟩, ⟨.polynomial 72, [74, 101, 4, 120, 115, 44, 34], ⟨234, false, (97119/250000)⟩⟩, ⟨.polynomial 128, [37, 24, 48, 121, 25, 19, 92], ⟨45, true, (58081/125000)⟩⟩, ⟨.polynomial 129, [37, 33, 30, 45, 119, 11, 78], ⟨278, true, (170959/500000)⟩⟩, ⟨.polynomial 130, [107, 54, 1, 117, 116, 53, 70], ⟨59, false, (593733/1000000)⟩⟩]
def state41 : List Endpoint := [⟨59, false, (593733/1000000)⟩, ⟨278, true, (170959/500000)⟩, ⟨45, true, (58081/125000)⟩, ⟨234, false, (97119/250000)⟩, ⟨36, true, (70319/250000)⟩, ⟨35, true, (145901/250000)⟩, ⟨67, true, (33539/125000)⟩, ⟨47, true, (348723/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨59, false, (593733/1000000)⟩, ⟨278, true, (170959/500000)⟩, ⟨45, true, (58081/125000)⟩, ⟨234, false, (97119/250000)⟩, ⟨36, true, (70319/250000)⟩, ⟨35, true, (145901/250000)⟩, ⟨67, true, (33539/125000)⟩, ⟨47, true, (348723/1000000)⟩, ⟨37, false, (143999/250000)⟩, ⟨125, true, (457587/1000000)⟩, ⟨34, true, (446297/1000000)⟩, ⟨479, true, (86941/500000)⟩, ⟨17, true, (155843/1000000)⟩, ⟨257, true, (7313/40000)⟩, ⟨468, true, (99163/1000000)⟩, ⟨456, true, (141971/1000000)⟩, ⟨268, true, (28079/125000)⟩, ⟨369, true, (49899/250000)⟩, ⟨236, false, (77779/250000)⟩, ⟨136, true, (140739/500000)⟩, ⟨256, true, (37189/125000)⟩, ⟨346, true, (102781/1000000)⟩, ⟨146, true, (152707/1000000)⟩, ⟨126, true, (397871/1000000)⟩, ⟨469, true, (102967/500000)⟩, ⟨26, true, (289593/1000000)⟩, ⟨14, true, (209833/500000)⟩, ⟨467, true, (121307/1000000)⟩, ⟨358, true, (11971/62500)⟩, ⟨389, true, (205577/1000000)⟩, ⟨123, true, (241511/1000000)⟩, ⟨234, true, (10207/50000)⟩, ⟨145, true, (178601/500000)⟩, ⟨349, true, (46753/100000)⟩, ⟨345, true, (317923/1000000)⟩, ⟨269, true, (246421/500000)⟩, ⟨124, true, (145723/250000)⟩, ⟨245, true, (7679/15625)⟩, ⟨15, true, (164569/500000)⟩, ⟨39, true, (607443/1000000)⟩, ⟨37, true, (397967/1000000)⟩, ⟨347, false, (122613/250000)⟩, ⟨679, true, (107193/1000000)⟩, ⟨16, true, (341239/1000000)⟩, ⟨247, false, (601887/1000000)⟩, ⟨47, false, (441063/1000000)⟩, ⟨789, false, (116639/500000)⟩, ⟨146, false, (54671/200000)⟩, ⟨269, false, (576661/1000000)⟩, ⟨169, false, (432397/1000000)⟩, ⟨368, true, (104481/1000000)⟩, ⟨457, true, (85601/500000)⟩, ⟨267, true, (292649/1000000)⟩, ⟨347, true, (18127/50000)⟩, ⟨678, true, (21683/200000)⟩, ⟨369, false, (314921/1000000)⟩, ⟨136, false, (94073/250000)⟩, ⟨135, false, (27547/40000)⟩, ⟨13, true, (164503/500000)⟩, ⟨239, true, (96671/200000)⟩, ⟨59, true, (75619/250000)⟩, ⟨45, false, (656157/1000000)⟩, ⟨24, true, (452953/1000000)⟩, ⟨478, false, (120309/250000)⟩, ⟨126, false, (278607/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨149, false, (239483/500000)⟩, ⟨289, false, (432599/500000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨245, false, (163117299103/250000000000)⟩, ⟨89, false, (435973/500000)⟩, ⟨58, false, (435973/500000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨39, false, (404825461721/500000000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (260517/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 40, 41, 42, 44, 48, 49, 51, 53, 54, 56, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 77, 78, 79, 81, 83, 84, 85, 86, 93, 95, 96, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 130, [2, 83, 82, 40, 60, 53, 73], ⟨357, true, (46371/200000)⟩⟩, ⟨.polynomial 26, [84, 37, 88, 87, 60, 82, 67], ⟨237, true, (308199/1000000)⟩⟩, ⟨.polynomial 131, [11, 93, 40, 90, 94, 17, 49], ⟨25, true, (157979/500000)⟩⟩, ⟨.polynomial 28, [60, 48, 8, 84, 61, 54, 56], ⟨15, false, (266381/500000)⟩⟩, ⟨.polynomial 132, [14, 83, 37, 42, 43, 36, 61], ⟨49, true, (598783/1000000)⟩⟩, ⟨.polynomial 133, [67, 85, 42, 17, 2, 86, 66], ⟨127, true, (112853/500000)⟩⟩, ⟨.polynomial 134, [16, 86, 40, 18, 11, 87, 67], ⟨137, true, (221481/1000000)⟩⟩, ⟨.polynomial 75, [17, 61, 14, 57, 47, 21, 48], ⟨68, true, (126703/500000)⟩⟩]
def state42 : List Endpoint := [⟨68, true, (126703/500000)⟩, ⟨137, true, (221481/1000000)⟩, ⟨127, true, (112853/500000)⟩, ⟨49, true, (598783/1000000)⟩, ⟨15, false, (266381/500000)⟩, ⟨25, true, (157979/500000)⟩, ⟨237, true, (308199/1000000)⟩, ⟨357, true, (46371/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 76, [39, 84, 93, 43, 97, 32, 63], ⟨248, true, (133321/500000)⟩⟩, ⟨.polynomial 102, [101, 51, 52, 96, 34, 86, 73], ⟨79, true, (123177/1000000)⟩⟩, ⟨.polynomial 135, [95, 97, 1, 93, 99, 21, 56], ⟨234, true, (212697/1000000)⟩⟩, ⟨.polynomial 136, [61, 98, 27, 94, 100, 53, 29], ⟨789, true, (65211/500000)⟩⟩, ⟨.polynomial 31, [37, 103, 100], ⟨24, true, (475593/1000000)⟩⟩, ⟨.polynomial 137, [0, 20, 57], ⟨27, true, (222429/1000000)⟩⟩, ⟨.polynomial 138, [1, 9, 82], ⟨29, true, (104589/500000)⟩⟩, ⟨.polynomial 103, [19, 106, 36], ⟨34, true, (477057/1000000)⟩⟩]
def state43 : List Endpoint := [⟨34, true, (477057/1000000)⟩, ⟨29, true, (104589/500000)⟩, ⟨27, true, (222429/1000000)⟩, ⟨24, true, (475593/1000000)⟩, ⟨789, true, (65211/500000)⟩, ⟨234, true, (212697/1000000)⟩, ⟨79, true, (123177/1000000)⟩, ⟨248, true, (133321/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 139, [24, 23, 57], ⟨34, false, (28709/40000)⟩⟩, ⟨.polynomial 33, [24, 7, 28], ⟨49, true, (322891/500000)⟩⟩, ⟨.polynomial 34, [108, 30, 98], ⟨15, true, (341843/1000000)⟩⟩, ⟨.polynomial 78, [109, 9, 97], ⟨59, true, (309177/1000000)⟩⟩, ⟨.polynomial 79, [26, 10, 62], ⟨69, true, (249341/500000)⟩⟩, ⟨.polynomial 140, [39, 69, 38], ⟨239, false, (688181/1000000)⟩⟩, ⟨.polynomial 35, [20, 109, 105], ⟨239, true, (494199/1000000)⟩⟩, ⟨.polynomial 80, [111, 43, 38], ⟨245, true, (532483/1000000)⟩⟩]
def state44 : List Endpoint := [⟨245, true, (532483/1000000)⟩, ⟨239, true, (494199/1000000)⟩, ⟨239, false, (688181/1000000)⟩, ⟨69, true, (249341/500000)⟩, ⟨59, true, (309177/1000000)⟩, ⟨15, true, (341843/1000000)⟩, ⟨49, true, (322891/500000)⟩, ⟨34, false, (28709/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨245, true, (532483/1000000)⟩, ⟨239, true, (494199/1000000)⟩, ⟨239, false, (688181/1000000)⟩, ⟨69, true, (249341/500000)⟩, ⟨59, true, (309177/1000000)⟩, ⟨15, true, (341843/1000000)⟩, ⟨49, true, (322891/500000)⟩, ⟨34, false, (28709/40000)⟩, ⟨34, true, (477057/1000000)⟩, ⟨29, true, (104589/500000)⟩, ⟨27, true, (222429/1000000)⟩, ⟨24, true, (475593/1000000)⟩, ⟨789, true, (65211/500000)⟩, ⟨234, true, (212697/1000000)⟩, ⟨79, true, (123177/1000000)⟩, ⟨248, true, (133321/500000)⟩, ⟨68, true, (126703/500000)⟩, ⟨137, true, (221481/1000000)⟩, ⟨127, true, (112853/500000)⟩, ⟨15, false, (266381/500000)⟩, ⟨237, true, (308199/1000000)⟩, ⟨357, true, (46371/200000)⟩, ⟨59, false, (593733/1000000)⟩, ⟨278, true, (170959/500000)⟩, ⟨45, true, (58081/125000)⟩, ⟨234, false, (97119/250000)⟩, ⟨36, true, (70319/250000)⟩, ⟨47, true, (348723/1000000)⟩, ⟨17, true, (155843/1000000)⟩, ⟨257, true, (7313/40000)⟩, ⟨468, true, (99163/1000000)⟩, ⟨456, true, (141971/1000000)⟩, ⟨369, true, (49899/250000)⟩, ⟨136, true, (140739/500000)⟩, ⟨256, true, (37189/125000)⟩, ⟨346, true, (102781/1000000)⟩, ⟨146, true, (152707/1000000)⟩, ⟨126, true, (397871/1000000)⟩, ⟨469, true, (102967/500000)⟩, ⟨26, true, (289593/1000000)⟩, ⟨14, true, (209833/500000)⟩, ⟨467, true, (121307/1000000)⟩, ⟨358, true, (11971/62500)⟩, ⟨389, true, (205577/1000000)⟩, ⟨123, true, (241511/1000000)⟩, ⟨145, true, (178601/500000)⟩, ⟨269, true, (246421/500000)⟩, ⟨37, true, (397967/1000000)⟩, ⟨679, true, (107193/1000000)⟩, ⟨169, false, (432397/1000000)⟩, ⟨368, true, (104481/1000000)⟩, ⟨267, true, (292649/1000000)⟩, ⟨136, false, (94073/250000)⟩, ⟨478, false, (120309/250000)⟩, ⟨126, false, (278607/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨149, false, (239483/500000)⟩, ⟨289, false, (432599/500000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨245, false, (163117299103/250000000000)⟩, ⟨89, false, (435973/500000)⟩, ⟨58, false, (435973/500000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨39, false, (404825461721/500000000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 31, 36, 37, 38, 39, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 59, 64, 66, 73, 74, 76, 80, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 106, [76, 37, 36], ⟨124, true, (321789/500000)⟩⟩, ⟨.polynomial 141, [77, 52, 42], ⟨247, true, (126739/250000)⟩⟩, ⟨.polynomial 36, [78, 60, 40], ⟨269, false, (70783/125000)⟩⟩, ⟨.polynomial 36, [79, 49, 41], ⟨249, true, (24743/31250)⟩⟩, ⟨.polynomial 107, [2, 62, 79], ⟨479, false, (132621/500000)⟩⟩, ⟨.polynomial 37, [34, 23, 74], ⟨125, true, (501531/1000000)⟩⟩, ⟨.polynomial 38, [35, 81, 74], ⟨259, true, (14753/40000)⟩⟩, ⟨.polynomial 142, [30, 82, 19], ⟨289, true, (28267/50000)⟩⟩]
def state45 : List Endpoint := [⟨289, true, (28267/50000)⟩, ⟨259, true, (14753/40000)⟩, ⟨125, true, (501531/1000000)⟩, ⟨479, false, (132621/500000)⟩, ⟨249, true, (24743/31250)⟩, ⟨269, false, (70783/125000)⟩, ⟨247, true, (126739/250000)⟩, ⟨124, true, (321789/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 81, [43, 81, 39], ⟨345, true, (42219/125000)⟩⟩, ⟨.polynomial 143, [44, 42, 45], ⟨134, true, (268483/500000)⟩⟩, ⟨.polynomial 40, [45, 42, 48], ⟨349, true, (508311/1000000)⟩⟩, ⟨.polynomial 144, [32, 28, 80], ⟨135, true, (17073/31250)⟩⟩, ⟨.polynomial 108, [64, 44, 61], ⟨139, false, (609093/1000000)⟩⟩, ⟨.polynomial 110, [43, 51, 79], ⟨489, true, (398097/1000000)⟩⟩, ⟨.polynomial 145, [67, 9, 26], ⟨489, false, (77007/125000)⟩⟩, ⟨.polynomial 44, [16, 12], ⟨236, true, (220643/1000000)⟩⟩]
def state46 : List Endpoint := [⟨236, true, (220643/1000000)⟩, ⟨489, false, (77007/125000)⟩, ⟨489, true, (398097/1000000)⟩, ⟨139, false, (609093/1000000)⟩, ⟨135, true, (17073/31250)⟩, ⟨349, true, (508311/1000000)⟩, ⟨134, true, (268483/500000)⟩, ⟨345, true, (42219/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 45, [21], ⟨13, true, (341843/1000000)⟩⟩, ⟨.polynomial 46, [62], ⟨134, false, (321399/500000)⟩⟩, ⟨.polynomial 46, [8], ⟨145, false, (231517/500000)⟩⟩, ⟨.polynomial 47, [10], ⟨135, false, (82781/125000)⟩⟩, ⟨.polynomial 47, [8], ⟨345, false, (14177/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,4, false⟩, [86, 97, 100, 60, 29, 34], ⟨346, true, (103137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [87, 98, 101, 61, 5, 66, 4], ⟨136, false, (181669/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [88, 99, 102, 62, 47, 23], ⟨456, true, (149099/1000000)⟩⟩]
def state47 : List Endpoint := [⟨456, true, (149099/1000000)⟩, ⟨136, false, (181669/500000)⟩, ⟨346, true, (103137/1000000)⟩, ⟨345, false, (14177/31250)⟩, ⟨135, false, (82781/125000)⟩, ⟨145, false, (231517/500000)⟩, ⟨134, false, (321399/500000)⟩, ⟨13, true, (341843/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [89, 100, 103, 63, 64, 23], ⟨146, true, (19873/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,7, false⟩, [90, 101, 104, 64, 52, 23], ⟨467, true, (31987/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [91, 102, 105, 65, 32, 22], ⟨469, true, (42991/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [92, 103, 106, 66, 31, 20, 98], ⟨569, true, (20821/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [93, 104, 107, 67, 56, 46, 98], ⟨167, true, (382/3125)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [36, 7, 108, 55, 34, 17, 74], ⟨156, true, (374359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 6,8, true⟩, [94, 102, 44, 77, 46, 80, 96], ⟨678, true, (113171/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 100, 59, 109, 39, 22, 21], ⟨347, true, (99211/250000)⟩⟩]
def state48 : List Endpoint := [⟨347, true, (99211/250000)⟩, ⟨678, true, (113171/1000000)⟩, ⟨156, true, (374359/1000000)⟩, ⟨167, true, (382/3125)⟩, ⟨569, true, (20821/125000)⟩, ⟨469, true, (42991/200000)⟩, ⟨467, true, (31987/250000)⟩, ⟨146, true, (19873/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨347, true, (99211/250000)⟩, ⟨678, true, (113171/1000000)⟩, ⟨156, true, (374359/1000000)⟩, ⟨167, true, (382/3125)⟩, ⟨569, true, (20821/125000)⟩, ⟨469, true, (42991/200000)⟩, ⟨467, true, (31987/250000)⟩, ⟨146, true, (19873/125000)⟩, ⟨456, true, (149099/1000000)⟩, ⟨136, false, (181669/500000)⟩, ⟨345, false, (14177/31250)⟩, ⟨135, false, (82781/125000)⟩, ⟨145, false, (231517/500000)⟩, ⟨134, false, (321399/500000)⟩, ⟨13, true, (341843/1000000)⟩, ⟨236, true, (220643/1000000)⟩, ⟨489, false, (77007/125000)⟩, ⟨489, true, (398097/1000000)⟩, ⟨139, false, (609093/1000000)⟩, ⟨349, true, (508311/1000000)⟩, ⟨289, true, (28267/50000)⟩, ⟨259, true, (14753/40000)⟩, ⟨125, true, (501531/1000000)⟩, ⟨249, true, (24743/31250)⟩, ⟨124, true, (321789/500000)⟩, ⟨245, true, (532483/1000000)⟩, ⟨239, true, (494199/1000000)⟩, ⟨239, false, (688181/1000000)⟩, ⟨69, true, (249341/500000)⟩, ⟨15, true, (341843/1000000)⟩, ⟨29, true, (104589/500000)⟩, ⟨27, true, (222429/1000000)⟩, ⟨24, true, (475593/1000000)⟩, ⟨789, true, (65211/500000)⟩, ⟨234, true, (212697/1000000)⟩, ⟨79, true, (123177/1000000)⟩, ⟨248, true, (133321/500000)⟩, ⟨137, true, (221481/1000000)⟩, ⟨237, true, (308199/1000000)⟩, ⟨357, true, (46371/200000)⟩, ⟨59, false, (593733/1000000)⟩, ⟨234, false, (97119/250000)⟩, ⟨47, true, (348723/1000000)⟩, ⟨257, true, (7313/40000)⟩, ⟨369, true, (49899/250000)⟩, ⟨136, true, (140739/500000)⟩, ⟨256, true, (37189/125000)⟩, ⟨26, true, (289593/1000000)⟩, ⟨14, true, (209833/500000)⟩, ⟨358, true, (11971/62500)⟩, ⟨389, true, (205577/1000000)⟩, ⟨269, true, (246421/500000)⟩, ⟨679, true, (107193/1000000)⟩, ⟨126, false, (278607/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨149, false, (239483/500000)⟩, ⟨289, false, (432599/500000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨245, false, (163117299103/250000000000)⟩, ⟨89, false, (435973/500000)⟩, ⟨58, false, (435973/500000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 26, 28, 31, 32, 33, 34, 35, 37, 41, 42, 43, 44, 45, 46, 47, 49, 52, 53, 54, 57, 59, 61, 64, 65, 66, 71, 72, 74, 75, 78, 80, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [40, 66, 35, 76, 32, 25, 23], ⟨247, true, (536921/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [41, 67, 36, 77, 48, 47, 52], ⟨267, true, (5048/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,8, true⟩, [29, 72, 75, 40, 77, 58], ⟨278, false, (618787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [30, 73, 76, 41, 26, 22], ⟨479, true, (43923/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [63, 12, 50, 78, 79, 76, 53], ⟨368, true, (26761/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,2, false⟩, [62, 10, 56, 79, 37, 35], ⟨26, true, (73349/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,5, false⟩, [63, 11, 57, 80, 65, 27], ⟨256, false, (95147/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [64, 12, 58, 81, 64], ⟨269, false, (557243/1000000)⟩⟩]
def state49 : List Endpoint := [⟨269, false, (557243/1000000)⟩, ⟨256, false, (95147/250000)⟩, ⟨26, true, (73349/250000)⟩, ⟨368, true, (26761/250000)⟩, ⟨479, true, (43923/250000)⟩, ⟨278, false, (618787/1000000)⟩, ⟨267, true, (5048/15625)⟩, ⟨247, true, (536921/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [65, 13, 59, 82, 42, 27], ⟨346, true, (107481/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,8, true⟩, [66, 14, 60, 83, 45, 26], ⟨468, true, (109037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [67, 6, 83, 9, 44, 36], ⟨237, true, (6591/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [68, 7, 84, 10, 47, 31], ⟨278, true, (379497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 8, 85, 11, 87, 84, 62], ⟨378, true, (81431/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,4, true⟩, [5, 65, 86, 11, 45, 90, 75], ⟨47, false, (26109/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,9, true⟩, [6, 66, 87, 12, 44, 42], ⟨79, true, (15433/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [7, 67, 88, 13, 40, 23, 84], ⟨457, true, (93451/500000)⟩⟩]
def state50 : List Endpoint := [⟨457, true, (93451/500000)⟩, ⟨79, true, (15433/125000)⟩, ⟨47, false, (26109/62500)⟩, ⟨378, true, (81431/500000)⟩, ⟨278, true, (379497/1000000)⟩, ⟨237, true, (6591/20000)⟩, ⟨468, true, (109037/1000000)⟩, ⟨346, true, (107481/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [8, 68, 89, 14, 39, 21], ⟨479, true, (188183/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,9, false⟩, [9, 69, 90, 15, 38, 21], ⟨579, true, (98747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [28, 26, 89, 9, 32, 66, 47], ⟨16, true, (89449/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [29, 27, 90, 10, 45, 42, 40], ⟨269, true, (496733/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [30, 28, 91, 11, 90, 3, 2], ⟨679, true, (113873/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [32, 88, 58, 60, 35, 50], ⟨17, true, (16233/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [40, 87, 92, 59, 93, 24, 26], ⟨567, true, (16271/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [35, 90, 91, 7, 47, 45], ⟨127, true, (114997/500000)⟩⟩]
def state51 : List Endpoint := [⟨127, true, (114997/500000)⟩, ⟨567, true, (16271/100000)⟩, ⟨17, true, (16233/100000)⟩, ⟨679, true, (113873/1000000)⟩, ⟨269, true, (496733/1000000)⟩, ⟨16, true, (89449/250000)⟩, ⟨579, true, (98747/1000000)⟩, ⟨479, true, (188183/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨127, true, (114997/500000)⟩, ⟨567, true, (16271/100000)⟩, ⟨17, true, (16233/100000)⟩, ⟨679, true, (113873/1000000)⟩, ⟨269, true, (496733/1000000)⟩, ⟨16, true, (89449/250000)⟩, ⟨579, true, (98747/1000000)⟩, ⟨479, true, (188183/1000000)⟩, ⟨457, true, (93451/500000)⟩, ⟨79, true, (15433/125000)⟩, ⟨47, false, (26109/62500)⟩, ⟨378, true, (81431/500000)⟩, ⟨278, true, (379497/1000000)⟩, ⟨237, true, (6591/20000)⟩, ⟨468, true, (109037/1000000)⟩, ⟨346, true, (107481/1000000)⟩, ⟨269, false, (557243/1000000)⟩, ⟨256, false, (95147/250000)⟩, ⟨26, true, (73349/250000)⟩, ⟨368, true, (26761/250000)⟩, ⟨278, false, (618787/1000000)⟩, ⟨267, true, (5048/15625)⟩, ⟨347, true, (99211/250000)⟩, ⟨678, true, (113171/1000000)⟩, ⟨167, true, (382/3125)⟩, ⟨569, true, (20821/125000)⟩, ⟨469, true, (42991/200000)⟩, ⟨467, true, (31987/250000)⟩, ⟨146, true, (19873/125000)⟩, ⟨456, true, (149099/1000000)⟩, ⟨136, false, (181669/500000)⟩, ⟨345, false, (14177/31250)⟩, ⟨135, false, (82781/125000)⟩, ⟨145, false, (231517/500000)⟩, ⟨134, false, (321399/500000)⟩, ⟨13, true, (341843/1000000)⟩, ⟨236, true, (220643/1000000)⟩, ⟨489, false, (77007/125000)⟩, ⟨69, true, (249341/500000)⟩, ⟨27, true, (222429/1000000)⟩, ⟨789, true, (65211/500000)⟩, ⟨248, true, (133321/500000)⟩, ⟨234, false, (97119/250000)⟩, ⟨47, true, (348723/1000000)⟩, ⟨257, true, (7313/40000)⟩, ⟨369, true, (49899/250000)⟩, ⟨136, true, (140739/500000)⟩, ⟨256, true, (37189/125000)⟩, ⟨126, false, (278607/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨149, false, (239483/500000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨89, false, (435973/500000)⟩, ⟨58, false, (435973/500000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 52, 55, 57, 60, 65, 66, 67, 68, 69, 70, 77, 78, 79, 81, 82, 84, 85, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [33, 58, 59, 8, 31, 34], ⟨347, false, (237853/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [51, 58, 8, 60, 68, 6, 39], ⟨67, true, (275807/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [39, 58, 28, 16, 24, 13, 62], ⟨367, true, (40811/250000)⟩⟩, ⟨.polynomial 0, [21, 70, 67], ⟨24, true, (119849/250000)⟩⟩, ⟨.polynomial 50, [70, 6, 62], ⟨15, true, (34833/100000)⟩⟩, ⟨.polynomial 51, [3, 14, 8], ⟨69, true, (64143/125000)⟩⟩, ⟨.polynomial 146, [19, 69, 66], ⟨239, true, (10311/20000)⟩⟩, ⟨.polynomial 111, [71, 54, 36], ⟨245, true, (539611/1000000)⟩⟩]
def state52 : List Endpoint := [⟨245, true, (539611/1000000)⟩, ⟨239, true, (10311/20000)⟩, ⟨69, true, (64143/125000)⟩, ⟨15, true, (34833/100000)⟩, ⟨24, true, (119849/250000)⟩, ⟨367, true, (40811/250000)⟩, ⟨67, true, (275807/1000000)⟩, ⟨347, false, (237853/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 112, [72, 29, 35], ⟨247, true, (27201/50000)⟩⟩, ⟨.polynomial 86, [60, 73, 13], ⟨469, false, (55093/200000)⟩⟩, ⟨.polynomial 113, [1, 73, 17], ⟨249, true, (825203/1000000)⟩⟩, ⟨.polynomial 113, [62, 2, 74], ⟨479, false, (114089/500000)⟩⟩, ⟨.polynomial 52, [56, 12, 70], ⟨125, true, (505819/1000000)⟩⟩, ⟨.polynomial 147, [57, 76, 19], ⟨259, true, (93643/250000)⟩⟩, ⟨.polynomial 87, [35, 77, 17], ⟨269, true, (105989/200000)⟩⟩, ⟨.polynomial 87, [31, 78, 18], ⟨267, false, (35037/100000)⟩⟩]
def state53 : List Endpoint := [⟨267, false, (35037/100000)⟩, ⟨269, true, (105989/200000)⟩, ⟨259, true, (93643/250000)⟩, ⟨125, true, (505819/1000000)⟩, ⟨479, false, (114089/500000)⟩, ⟨249, true, (825203/1000000)⟩, ⟨469, false, (55093/200000)⟩, ⟨247, true, (27201/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 148, [28, 79, 56], ⟨289, true, (602919/1000000)⟩⟩, ⟨.polynomial 88, [32, 78, 46], ⟨345, true, (17479/50000)⟩⟩, ⟨.polynomial 149, [33, 64, 46], ⟨134, true, (547943/1000000)⟩⟩, ⟨.polynomial 150, [34, 16, 46], ⟨347, true, (398673/1000000)⟩⟩, ⟨.polynomial 89, [35, 65, 46], ⟨349, true, (32627/62500)⟩⟩, ⟨.polynomial 3, [29, 80, 79], ⟨145, true, (186451/500000)⟩⟩, ⟨.polynomial 151, [36, 48, 78], ⟨489, true, (13031/31250)⟩⟩, ⟨.polynomial 53, [81, 24, 47], ⟨156, true, (7559/20000)⟩⟩]
def state54 : List Endpoint := [⟨156, true, (7559/20000)⟩, ⟨489, true, (13031/31250)⟩, ⟨145, true, (186451/500000)⟩, ⟨349, true, (32627/62500)⟩, ⟨347, true, (398673/1000000)⟩, ⟨134, true, (547943/1000000)⟩, ⟨345, true, (17479/50000)⟩, ⟨289, true, (602919/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 90, [48, 81, 27], ⟨169, true, (329113/1000000)⟩⟩, ⟨.polynomial 152, [21, 12, 93, 17, 77], ⟨25, true, (449/1250)⟩⟩, ⟨.polynomial 115, [39, 67, 91, 17, 46], ⟨234, true, (223769/1000000)⟩⟩, ⟨.polynomial 116, [0, 90, 20, 18, 78], ⟨237, true, (17411/50000)⟩⟩, ⟨.polynomial 153, [64, 14, 21, 75, 44], ⟨235, true, (84713/200000)⟩⟩, ⟨.polynomial 154, [93, 12, 70, 14, 80], ⟨268, true, (228129/1000000)⟩⟩, ⟨.polynomial 155, [2, 92, 95, 10, 72], ⟨378, true, (178803/1000000)⟩⟩, ⟨.polynomial 117, [96, 10, 24, 93, 73], ⟨389, true, (124197/500000)⟩⟩]
def state55 : List Endpoint := [⟨389, true, (124197/500000)⟩, ⟨378, true, (178803/1000000)⟩, ⟨268, true, (228129/1000000)⟩, ⟨235, true, (84713/200000)⟩, ⟨237, true, (17411/50000)⟩, ⟨234, true, (223769/1000000)⟩, ⟨25, true, (449/1250)⟩, ⟨169, true, (329113/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨389, true, (124197/500000)⟩, ⟨378, true, (178803/1000000)⟩, ⟨268, true, (228129/1000000)⟩, ⟨235, true, (84713/200000)⟩, ⟨237, true, (17411/50000)⟩, ⟨25, true, (449/1250)⟩, ⟨169, true, (329113/1000000)⟩, ⟨156, true, (7559/20000)⟩, ⟨489, true, (13031/31250)⟩, ⟨145, true, (186451/500000)⟩, ⟨134, true, (547943/1000000)⟩, ⟨345, true, (17479/50000)⟩, ⟨267, false, (35037/100000)⟩, ⟨269, true, (105989/200000)⟩, ⟨125, true, (505819/1000000)⟩, ⟨479, false, (114089/500000)⟩, ⟨249, true, (825203/1000000)⟩, ⟨469, false, (55093/200000)⟩, ⟨247, true, (27201/50000)⟩, ⟨69, true, (64143/125000)⟩, ⟨15, true, (34833/100000)⟩, ⟨24, true, (119849/250000)⟩, ⟨347, false, (237853/500000)⟩, ⟨679, true, (113873/1000000)⟩, ⟨16, true, (89449/250000)⟩, ⟨47, false, (26109/62500)⟩, ⟨269, false, (557243/1000000)⟩, ⟨256, false, (95147/250000)⟩, ⟨368, true, (26761/250000)⟩, ⟨267, true, (5048/15625)⟩, ⟨678, true, (113171/1000000)⟩, ⟨167, true, (382/3125)⟩, ⟨569, true, (20821/125000)⟩, ⟨136, false, (181669/500000)⟩, ⟨135, false, (82781/125000)⟩, ⟨134, false, (321399/500000)⟩, ⟨13, true, (341843/1000000)⟩, ⟨236, true, (220643/1000000)⟩, ⟨27, true, (222429/1000000)⟩, ⟨47, true, (348723/1000000)⟩, ⟨126, false, (278607/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨89, false, (435973/500000)⟩, ⟨58, false, (435973/500000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨689, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 16, 17, 19, 20, 21, 22, 23, 26, 27, 28, 31, 35, 37, 42, 48, 49, 51, 53, 55, 56, 57, 62, 64, 66, 67, 68, 71, 75, 80, 81, 84, 85, 86, 87, 88, 91, 92, 93, 95, 96, 97, 98, 99] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 156, [25, 42, 21, 47, 18], ⟨14, false, (543709/1000000)⟩⟩, ⟨.polynomial 118, [55, 19, 40, 52, 46], ⟨467, true, (13349/100000)⟩⟩, ⟨.polynomial 60, [5, 9, 16, 51, 36], ⟨256, true, (78191/250000)⟩⟩, ⟨.polynomial 61, [39, 12, 23, 13, 2], ⟨135, true, (117099/200000)⟩⟩, ⟨.polynomial 64, [58, 17, 23, 55, 21], ⟨26, true, (176079/500000)⟩⟩, ⟨.polynomial 157, [0, 12, 29, 2, 45], ⟨56, true, (219847/500000)⟩⟩, ⟨.polynomial 158, [1, 37, 30, 35, 46], ⟨67, true, (56941/200000)⟩⟩, ⟨.polynomial 92, [2, 13, 31, 20, 47], ⟨69, true, (137071/250000)⟩⟩]
def state56 : List Endpoint := [⟨69, true, (137071/250000)⟩, ⟨67, true, (56941/200000)⟩, ⟨56, true, (219847/500000)⟩, ⟨26, true, (176079/500000)⟩, ⟨135, true, (117099/200000)⟩, ⟨256, true, (78191/250000)⟩, ⟨467, true, (13349/100000)⟩, ⟨14, false, (543709/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 92, [3, 14, 32, 21, 49], ⟨126, true, (234193/500000)⟩⟩, ⟨.polynomial 159, [4, 39, 2, 11, 21], ⟨68, true, (149561/500000)⟩⟩, ⟨.polynomial 66, [47, 42, 23, 59, 37], ⟨369, true, (226063/1000000)⟩⟩, ⟨.polynomial 160, [23, 44, 48, 42, 2], ⟨367, false, (214207/1000000)⟩⟩, ⟨.polynomial 161, [38, 45, 49, 18, 3], ⟨369, false, (277231/1000000)⟩⟩, ⟨.polynomial 162, [50, 36, 42, 2, 39], ⟨367, true, (22019/125000)⟩⟩, ⟨.polynomial 120, [51, 60, 27, 42, 1], ⟨268, true, (139319/500000)⟩⟩, ⟨.polynomial 95, [53, 38, 8, 65, 27], ⟨79, true, (147861/1000000)⟩⟩]
def state57 : List Endpoint := [⟨79, true, (147861/1000000)⟩, ⟨268, true, (139319/500000)⟩, ⟨367, true, (22019/125000)⟩, ⟨369, false, (277231/1000000)⟩, ⟨367, false, (214207/1000000)⟩, ⟨369, true, (226063/1000000)⟩, ⟨68, true, (149561/500000)⟩, ⟨126, true, (234193/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨79, true, (147861/1000000)⟩, ⟨268, true, (139319/500000)⟩, ⟨367, true, (22019/125000)⟩, ⟨367, false, (214207/1000000)⟩, ⟨369, true, (226063/1000000)⟩, ⟨68, true, (149561/500000)⟩, ⟨69, true, (137071/250000)⟩, ⟨56, true, (219847/500000)⟩, ⟨26, true, (176079/500000)⟩, ⟨135, true, (117099/200000)⟩, ⟨467, true, (13349/100000)⟩, ⟨389, true, (124197/500000)⟩, ⟨378, true, (178803/1000000)⟩, ⟨237, true, (17411/50000)⟩, ⟨25, true, (449/1250)⟩, ⟨489, true, (13031/31250)⟩, ⟨145, true, (186451/500000)⟩, ⟨345, true, (17479/50000)⟩, ⟨267, false, (35037/100000)⟩, ⟨269, true, (105989/200000)⟩, ⟨479, false, (114089/500000)⟩, ⟨249, true, (825203/1000000)⟩, ⟨247, true, (27201/50000)⟩, ⟨347, false, (237853/500000)⟩, ⟨679, true, (113873/1000000)⟩, ⟨16, true, (89449/250000)⟩, ⟨269, false, (557243/1000000)⟩, ⟨267, true, (5048/15625)⟩, ⟨678, true, (113171/1000000)⟩, ⟨134, false, (321399/500000)⟩, ⟨89, false, (435973/500000)⟩, ⟨58, false, (435973/500000)⟩, ⟨689, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 4, 5, 6, 8, 10, 11, 12, 14, 16, 17, 20, 21, 24, 25, 27, 28, 29, 31, 32, 34, 38, 39, 40, 42, 45, 46, 51, 59, 60, 62, 64, 66, 68, 69, 70] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 163, [13, 10, 22, 2, 18], ⟨347, true, (203091/500000)⟩⟩, ⟨.polynomial 164, [23, 34, 35, 0, 21], ⟨237, true, (4841/12500)⟩⟩, ⟨.polynomial 165, [0, 30, 29, 14, 5], ⟨278, true, (118571/250000)⟩⟩, ⟨.polynomial 166, [25, 31, 0, 13, 21], ⟨478, true, (356421/1000000)⟩⟩, ⟨.polynomial 167, [26, 28, 38, 14, 22], ⟨479, true, (212243/1000000)⟩⟩, ⟨.polynomial 167, [23, 25, 39, 15, 27], ⟨679, false, (15517/125000)⟩⟩, ⟨.polynomial 168, [18, 1, 39, 2, 29], ⟨789, true, (29891/200000)⟩⟩, ⟨.polynomial 169, [13, 40, 7, 11, 1], ⟨39, true, (68003/100000)⟩⟩]
def state58 : List Endpoint := [⟨39, true, (68003/100000)⟩, ⟨789, true, (29891/200000)⟩, ⟨679, false, (15517/125000)⟩, ⟨479, true, (212243/1000000)⟩, ⟨478, true, (356421/1000000)⟩, ⟨278, true, (118571/250000)⟩, ⟨237, true, (4841/12500)⟩, ⟨347, true, (203091/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 170, [0, 40, 14, 19, 38], ⟨369, true, (114361/500000)⟩⟩, ⟨.polynomial 171, [28, 42, 43, 0, 3], ⟨239, true, (71047/125000)⟩⟩, ⟨.polynomial 172, [31, 3, 44, 25, 30], ⟨289, true, (355229/500000)⟩⟩, ⟨.polynomial 173, [35, 25, 45, 18, 30, 47, 29], ⟨59, true, (374117/1000000)⟩⟩, ⟨.polynomial 174, [38, 43, 13, 0, 44, 26, 19], ⟨289, false, (791999/1000000)⟩⟩, ⟨.polynomial 174, [39, 44, 14, 1, 45, 27, 2], ⟨56, false, (490159/1000000)⟩⟩, ⟨.polynomial 175, [49, 20, 25, 22, 4, 19, 1], ⟨36, true, (389493/1000000)⟩⟩, ⟨.polynomial 176, [44, 1, 31, 0, 24, 52, 40], ⟨345, false, (322473/1000000)⟩⟩]
def state59 : List Endpoint := [⟨345, false, (322473/1000000)⟩, ⟨36, true, (389493/1000000)⟩, ⟨56, false, (490159/1000000)⟩, ⟨289, false, (791999/1000000)⟩, ⟨59, true, (374117/1000000)⟩, ⟨289, true, (355229/500000)⟩, ⟨239, true, (71047/125000)⟩, ⟨369, true, (114361/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmpmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCQS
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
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
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  exact false_of_endpoints (index := areaIndex (3,4,5))
    (l := 33) (u := 0) (low := (17479/50000)) (high := (322473/1000000))
    hstate59 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmmpmppmpm.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmppmpmm
