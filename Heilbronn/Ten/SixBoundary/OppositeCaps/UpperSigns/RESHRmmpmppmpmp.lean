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

/-! The scalar contradiction of the RE/SH route Rmmpmppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmppmpmp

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

def facts : List SFact := [Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (1,6,4) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) true] ++ base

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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (1,6,4) true) :: (Bracket.fact (2,7,5) false) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩]) ht15 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (8,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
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

def seeds : List Endpoint := [⟨169, false, (12454284947/25000000000)⟩, ⟨149, false, (239483/500000)⟩, ⟨148, false, (10510662499/15625000000)⟩, ⟨458, false, (44922645469/125000000000)⟩, ⟨145, false, (239483/500000)⟩, ⟨389, false, (61244490367/100000000000)⟩, ⟨135, false, (429015482671/500000000000)⟩, ⟨349, false, (12207521107/15625000000)⟩, ⟨345, false, (114229/250000)⟩, ⟨129, false, (24816744917/50000000000)⟩, ⟨125, false, (498010841/625000000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨59, false, (19646251299/31250000000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨38, false, (100386962877/250000000000)⟩, ⟨35, false, (429926606801/500000000000)⟩, ⟨34, false, (23220326311/31250000000)⟩, ⟨29, false, (26152680427/50000000000)⟩, ⟨28, false, (209983338687/500000000000)⟩, ⟨25, false, (209319017/312500000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (135771/250000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (260517/500000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (11316560499/100000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (260517/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (808305947/3125000000)⟩, ⟨39, true, (70492143261/250000000000)⟩, ⟨37, true, (53583290223/250000000000)⟩, ⟨36, true, (48193288829/250000000000)⟩, ⟨35, true, (135771/250000)⟩, ⟨26, true, (54660917999/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmpmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (12454284947/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((12454284947/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (239483/500000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,8,9) true (61244490367/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((61244490367/100000000000))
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
    cap_seed hs (2,1,9) false (24816744917/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((24816744917/50000000000))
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
    cap_seed hs (0,5,9) true (19646251299/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((19646251299/31250000000))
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
    cap_seed hs (0,3,8) true (100386962877/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((100386962877/250000000000))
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
    cap_seed hs (0,2,8) true (209983338687/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((209983338687/500000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (135771/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-135771/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (260517/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-260517/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (11316560499/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-11316560499/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,9) true (70492143261/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmpmppmpm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-70492143261/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [[(-1,[24, 15]), (1,[25, 14]), (-1,[12, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(-1,[234, 469]), (-1,[246, 349]), (1,[249, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (1,[378, 479]), (-1,[379, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(-1,[239, 479]), (-1,[249, 379]), (1,[279, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (-1,[379, 489]), (1,[389, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(1,[347, 59]), (-1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(1,[367, 149]), (-1,[679, 134]), (-1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 9 0 3 5 7
def clause : Clause := [[(-1,[35, 479]), (1,[357, 49]), (-1,[57, 349]), (-1,[37, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 9 2 3 5 6
def clause : Clause := [[(-1,[235, 469]), (-1,[356, 249]), (1,[256, 349]), (-1,[236, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 9 0 2 4 6
def clause : Clause := [[(1,[24, 569]), (-1,[246, 59]), (-1,[46, 259]), (-1,[26, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 9 4 5 1 7
def clause : Clause := [[(-1,[145, 679]), (-1,[157, 469]), (-1,[147, 569]), (1,[457, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,4,1,9⟩
def clause : Clause := [[(-1,[34, 139]), (-1,[13, 349]), (1,[39, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [[(1,[26, 146]), (-1,[46, 126]), (-1,[16, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(-1,[346, 156]), (-1,[356, 146]), (1,[136, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨7,3,1,6,9⟩
def clause : Clause := [[(-1,[137, 679]), (1,[367, 179]), (-1,[379, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨9,3,4,6,7⟩
def clause : Clause := [[(-1,[349, 679]), (1,[369, 479]), (-1,[379, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨9,3,5,6,7⟩
def clause : Clause := [[(-1,[359, 679]), (1,[369, 579]), (-1,[379, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 4 0 3 1 9
def clause : Clause := [[(-1,[13, 249]), (-1,[139, 24]), (-1,[19, 234]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(-1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 7 0 4 1 9
def clause : Clause := [[(-1,[14, 379]), (-1,[149, 37]), (-1,[19, 347]), (1,[49, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (-1,[46, 239]), (1,[26, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 7 9 0 3 1 6
def clause : Clause := [[(-1,[13, 679]), (1,[136, 79]), (-1,[16, 379]), (-1,[36, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 7 9 2 3 1 6
def clause : Clause := [[(-1,[123, 679]), (1,[136, 279]), (-1,[126, 379]), (-1,[236, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,2,4,9)
def clause : Clause := [[(-1,[24]), (-1,[49]), (1,[29]), (1,[249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [[(1,[134]), (-1,[139]), (-1,[349]), (1,[149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨4,0,2,3,9⟩
def clause : Clause := [[(-1,[24, 349]), (1,[34, 249]), (-1,[49, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨4,0,3,1,9⟩
def clause : Clause := [[(-1,[34, 149]), (-1,[14, 349]), (1,[49, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(1,[134, 469]), (-1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(1,[36, 146]), (-1,[46, 136]), (-1,[16, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (-1,[16, 369]), (1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(-1,[46, 169]), (-1,[16, 469]), (1,[69, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 4 3 6 7 9
def clause : Clause := [[(1,[367, 49]), (-1,[679, 34]), (-1,[379, 46]), (-1,[369, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 0 1 3 4 5 6
def clause : Clause := [[(1,[345, 16]), (-1,[456, 13]), (-1,[356, 14]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(1,[134, 67]), (-1,[147, 36]), (-1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 6 4 5 1 7
def clause : Clause := [[(1,[145, 67]), (-1,[157, 46]), (-1,[147, 56]), (-1,[457, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(1,[36, 247]), (-1,[367, 24]), (-1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C53.terms (by simpa [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.1
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.2
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [71, 65, 57], ⟨24, true, (295321/1000000)⟩⟩, ⟨.polynomial 0, [22, 66, 58], ⟨26, false, (435957/1000000)⟩⟩, ⟨.polynomial 1, [9, 45, 33], ⟨347, false, (297641/500000)⟩⟩, ⟨.polynomial 2, [8, 46, 25], ⟨378, false, (85289/200000)⟩⟩, ⟨.polynomial 3, [5, 41, 29], ⟨479, false, (146483/500000)⟩⟩, ⟨.polynomial 4, [78, 68, 77, 75, 25], ⟨13, true, (5707/50000)⟩⟩, ⟨.polynomial 5, [5, 69, 78, 72, 26], ⟨14, true, (79461/500000)⟩⟩, ⟨.polynomial 6, [6, 61, 79, 63, 19], ⟨29, true, (12023/100000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (12023/100000)⟩, ⟨14, true, (79461/500000)⟩, ⟨13, true, (5707/50000)⟩, ⟨479, false, (146483/500000)⟩, ⟨378, false, (85289/200000)⟩, ⟨347, false, (297641/500000)⟩, ⟨26, false, (435957/1000000)⟩, ⟨24, true, (295321/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [81, 53, 78, 67, 23], ⟨235, true, (147319/1000000)⟩⟩, ⟨.polynomial 8, [82, 51, 76, 68, 24], ⟨239, true, (64961/500000)⟩⟩, ⟨.polynomial 9, [69, 58, 0, 59, 15], ⟨234, true, (15639/125000)⟩⟩, ⟨.polynomial 10, [4, 68, 76, 69, 32], ⟨146, true, (12709/125000)⟩⟩, ⟨.polynomial 11, [77, 68, 76, 69, 33], ⟨469, true, (14549/100000)⟩⟩, ⟨.polynomial 12, [2, 0, 70, 61, 24], ⟨346, true, (23909/250000)⟩⟩, ⟨.polynomial 13, [84, 55, 77, 66, 20], ⟨45, true, (267311/1000000)⟩⟩, ⟨.polynomial 14, [87, 56, 78, 73, 25], ⟨14, true, (214999/1000000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (214999/1000000)⟩, ⟨45, true, (267311/1000000)⟩, ⟨346, true, (23909/250000)⟩, ⟨469, true, (14549/100000)⟩, ⟨146, true, (12709/125000)⟩, ⟨234, true, (15639/125000)⟩, ⟨239, true, (64961/500000)⟩, ⟨235, true, (147319/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [0, 45, 79, 53, 20], ⟨17, true, (47959/500000)⟩⟩, ⟨.polynomial 16, [68, 46, 64, 54, 21], ⟨137, true, (206617/1000000)⟩⟩, ⟨.polynomial 17, [68, 40, 61, 50, 14], ⟨479, true, (121689/1000000)⟩⟩, ⟨.polynomial 18, [11, 54, 80, 75, 33], ⟨129, true, (119767/1000000)⟩⟩, ⟨.polynomial 19, [87, 55, 81, 68, 34], ⟨139, true, (174867/1000000)⟩⟩, ⟨.polynomial 20, [11, 2, 77, 64, 28], ⟨279, true, (51423/500000)⟩⟩, ⟨.polynomial 21, [70, 44, 65, 52, 17], ⟨389, true, (38609/125000)⟩⟩, ⟨.polynomial 21, [71, 45, 66, 53, 28], ⟨479, true, (591/4000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (591/4000)⟩, ⟨389, true, (38609/125000)⟩, ⟨279, true, (51423/500000)⟩, ⟨139, true, (174867/1000000)⟩, ⟨129, true, (119767/1000000)⟩, ⟨479, true, (121689/1000000)⟩, ⟨137, true, (206617/1000000)⟩, ⟨17, true, (47959/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [0, 94, 67, 9, 72, 86, 21], ⟨59, true, (142489/500000)⟩⟩, ⟨.polynomial 23, [24, 71, 82, 95, 90, 16, 33], ⟨26, true, (25079/125000)⟩⟩, ⟨.polynomial 24, [84, 72, 14, 17, 83, 73, 34], ⟨126, true, (24937/100000)⟩⟩, ⟨.polynomial 25, [50, 85, 5, 15, 80, 64, 28], ⟨267, true, (44293/250000)⟩⟩, ⟨.polynomial 26, [51, 79, 71, 16, 72, 65, 29], ⟨367, true, (87541/500000)⟩⟩, ⟨.polynomial 27, [51, 80, 6, 66, 72, 65, 30], ⟨378, true, (107657/500000)⟩⟩, ⟨.polynomial 28, [100, 67, 93, 80, 24, 69, 36], ⟨47, true, (32391/200000)⟩⟩, ⟨.polynomial 29, [101, 66, 94, 79, 25, 69, 37], ⟨49, true, (3317/8000)⟩⟩]
def state3 : List Endpoint := [⟨49, true, (3317/8000)⟩, ⟨47, true, (32391/200000)⟩, ⟨378, true, (107657/500000)⟩, ⟨367, true, (87541/500000)⟩, ⟨267, true, (44293/250000)⟩, ⟨126, true, (24937/100000)⟩, ⟨26, true, (25079/125000)⟩, ⟨59, true, (142489/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [102, 8, 94, 80, 100, 70, 46], ⟨357, true, (1609/8000)⟩⟩, ⟨.polynomial 31, [24, 20, 79, 89, 93, 71, 40], ⟨256, true, (60557/500000)⟩⟩, ⟨.polynomial 32, [33, 61, 90, 96, 26, 73, 48], ⟨257, true, (125997/1000000)⟩⟩, ⟨.polynomial 33, [92, 10, 100, 90, 9, 73, 56], ⟨569, true, (11433/100000)⟩⟩, ⟨.polynomial 34, [106, 62, 99, 7, 30, 64, 42], ⟨67, true, (25633/200000)⟩⟩, ⟨.polynomial 35, [78, 60, 66, 24, 74, 1, 37], ⟨457, true, (25147/250000)⟩⟩, ⟨.polynomial 36, [108, 63, 101, 81, 32, 65, 44], ⟨79, true, (4059/40000)⟩⟩, ⟨.polynomial 37, [13, 104, 96], ⟨24, true, (48329/125000)⟩⟩]
def state4 : List Endpoint := [⟨24, true, (48329/125000)⟩, ⟨79, true, (4059/40000)⟩, ⟨457, true, (25147/250000)⟩, ⟨67, true, (25633/200000)⟩, ⟨569, true, (11433/100000)⟩, ⟨257, true, (125997/1000000)⟩, ⟨256, true, (60557/500000)⟩, ⟨357, true, (1609/8000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨24, true, (48329/125000)⟩, ⟨79, true, (4059/40000)⟩, ⟨457, true, (25147/250000)⟩, ⟨67, true, (25633/200000)⟩, ⟨257, true, (125997/1000000)⟩, ⟨256, true, (60557/500000)⟩, ⟨357, true, (1609/8000)⟩, ⟨49, true, (3317/8000)⟩, ⟨47, true, (32391/200000)⟩, ⟨378, true, (107657/500000)⟩, ⟨367, true, (87541/500000)⟩, ⟨267, true, (44293/250000)⟩, ⟨126, true, (24937/100000)⟩, ⟨26, true, (25079/125000)⟩, ⟨479, true, (591/4000)⟩, ⟨279, true, (51423/500000)⟩, ⟨139, true, (174867/1000000)⟩, ⟨129, true, (119767/1000000)⟩, ⟨137, true, (206617/1000000)⟩, ⟨17, true, (47959/500000)⟩, ⟨14, true, (214999/1000000)⟩, ⟨346, true, (23909/250000)⟩, ⟨234, true, (15639/125000)⟩, ⟨239, true, (64961/500000)⟩, ⟨235, true, (147319/1000000)⟩, ⟨29, true, (12023/100000)⟩, ⟨26, false, (435957/1000000)⟩, ⟨149, false, (239483/500000)⟩, ⟨148, false, (10510662499/15625000000)⟩, ⟨458, false, (44922645469/125000000000)⟩, ⟨145, false, (239483/500000)⟩, ⟨389, false, (61244490367/100000000000)⟩, ⟨349, false, (12207521107/15625000000)⟩, ⟨345, false, (114229/250000)⟩, ⟨129, false, (24816744917/50000000000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨59, false, (19646251299/31250000000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨38, false, (100386962877/250000000000)⟩, ⟨35, false, (429926606801/500000000000)⟩, ⟨34, false, (23220326311/31250000000)⟩, ⟨29, false, (26152680427/50000000000)⟩, ⟨28, false, (209983338687/500000000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (135771/250000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (260517/500000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (260517/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (70492143261/250000000000)⟩, ⟨36, true, (48193288829/250000000000)⟩, ⟨35, true, (135771/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 22, 23, 24, 26, 29, 30, 31, 32, 38, 41, 42, 43, 44, 45, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 67, 69, 73, 74, 77, 78, 80, 83, 86, 87, 88, 89, 91, 96, 97, 98, 99, 101, 102, 105, 107, 109, 110, 112, 113] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [70, 68, 21], ⟨34, true, (381409/1000000)⟩⟩, ⟨.polynomial 39, [68, 20, 51], ⟨15, true, (140959/500000)⟩⟩, ⟨.polynomial 40, [69, 3, 51], ⟨59, true, (11499/40000)⟩⟩, ⟨.polynomial 41, [6, 4, 49], ⟨69, true, (4033/12500)⟩⟩, ⟨.polynomial 42, [67, 9, 59], ⟨245, true, (153557/500000)⟩⟩, ⟨.polynomial 43, [9, 20, 54], ⟨259, true, (321843/1000000)⟩⟩, ⟨.polynomial 44, [17, 21, 52], ⟨269, true, (186509/500000)⟩⟩, ⟨.polynomial 45, [28, 64, 62], ⟨345, true, (70409/250000)⟩⟩]
def state5 : List Endpoint := [⟨345, true, (70409/250000)⟩, ⟨269, true, (186509/500000)⟩, ⟨259, true, (321843/1000000)⟩, ⟨245, true, (153557/500000)⟩, ⟨69, true, (4033/12500)⟩, ⟨59, true, (11499/40000)⟩, ⟨15, true, (140959/500000)⟩, ⟨34, true, (381409/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [29, 18, 60], ⟨347, true, (181859/500000)⟩⟩, ⟨.polynomial 47, [15, 65, 58], ⟨359, true, (3097/8000)⟩⟩, ⟨.polynomial 48, [20, 66, 56], ⟨369, true, (180541/500000)⟩⟩, ⟨.polynomial 49, [20, 67, 56], ⟨389, true, (200657/500000)⟩⟩, ⟨.polynomial 50, [14, 65, 62], ⟨145, true, (71647/250000)⟩⟩, ⟨.polynomial 51, [66, 27, 61], ⟨149, true, (267/800)⟩⟩, ⟨.polynomial 52, [36], ⟨123, true, (15639/125000)⟩⟩, ⟨.polynomial 53, [13], ⟨13, true, (140959/500000)⟩⟩]
def state6 : List Endpoint := [⟨13, true, (140959/500000)⟩, ⟨123, true, (15639/125000)⟩, ⟨149, true, (267/800)⟩, ⟨145, true, (71647/250000)⟩, ⟨389, true, (200657/500000)⟩, ⟨369, true, (180541/500000)⟩, ⟨359, true, (3097/8000)⟩, ⟨347, true, (181859/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [3], ⟨134, false, (178353/250000)⟩⟩, ⟨.polynomial 55, [9], ⟨135, false, (179591/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [62, 81, 86, 31, 60, 56], ⟨69, false, (130453/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,5, false⟩, [63, 82, 87, 32, 90, 43, 52], ⟨356, false, (108519/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [64, 83, 88, 33, 4, 5, 3], ⟨136, false, (549/1250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,9, false⟩, [65, 84, 89, 34, 90, 44, 53], ⟨369, false, (243023/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [66, 85, 90, 35, 42, 86], ⟨146, true, (110057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [67, 86, 91, 36, 30, 85], ⟨469, true, (16577/100000)⟩⟩]
def state7 : List Endpoint := [⟨469, true, (16577/100000)⟩, ⟨146, true, (110057/1000000)⟩, ⟨369, false, (243023/500000)⟩, ⟨136, false, (549/1250)⟩, ⟨356, false, (108519/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨135, false, (179591/250000)⟩, ⟨134, false, (178353/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [68, 87, 92, 37, 21, 18, 78], ⟨569, true, (156297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [66, 46, 93, 95, 23, 83, 12], ⟨156, true, (315817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [67, 47, 94, 96, 45, 44, 79], ⟨167, true, (21519/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [64, 76, 28, 94, 27, 22, 89], ⟨247, true, (94027/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [65, 77, 29, 95, 96, 83, 4], ⟨467, true, (25941/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [65, 6, 41, 92, 63, 56], ⟨169, false, (6787/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [65, 6, 23, 93, 52, 89], ⟨346, true, (98569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [66, 7, 24, 94, 96, 91, 19], ⟨368, true, (6307/50000)⟩⟩]
def state8 : List Endpoint := [⟨368, true, (6307/50000)⟩, ⟨346, true, (98569/1000000)⟩, ⟨169, false, (6787/15625)⟩, ⟨467, true, (25941/250000)⟩, ⟨247, true, (94027/250000)⟩, ⟨167, true, (21519/200000)⟩, ⟨156, true, (315817/1000000)⟩, ⟨569, true, (156297/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 46, 47, 4, 97, 92, 20], ⟨378, true, (113513/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [66, 88, 90, 2, 17, 53, 31], ⟨16, true, (48611/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [66, 10, 23, 3, 107, 34, 59], ⟨26, true, (116071/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,3, false⟩, [67, 11, 24, 4, 34, 104], ⟨36, true, (26481/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [68, 12, 25, 5, 21, 100, 53], ⟨126, true, (306353/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [69, 13, 26, 6, 98, 53], ⟨136, true, (131433/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [70, 14, 27, 7, 21, 24], ⟨146, false, (3931/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,9, true⟩, [71, 53, 95, 30, 62, 101], ⟨279, true, (5359/50000)⟩⟩]
def state9 : List Endpoint := [⟨279, true, (5359/50000)⟩, ⟨146, false, (3931/15625)⟩, ⟨136, true, (131433/500000)⟩, ⟨126, true, (306353/1000000)⟩, ⟨36, true, (26481/125000)⟩, ⟨26, true, (116071/500000)⟩, ⟨16, true, (48611/200000)⟩, ⟨378, true, (113513/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨279, true, (5359/50000)⟩, ⟨146, false, (3931/15625)⟩, ⟨136, true, (131433/500000)⟩, ⟨126, true, (306353/1000000)⟩, ⟨36, true, (26481/125000)⟩, ⟨26, true, (116071/500000)⟩, ⟨16, true, (48611/200000)⟩, ⟨378, true, (113513/500000)⟩, ⟨368, true, (6307/50000)⟩, ⟨346, true, (98569/1000000)⟩, ⟨169, false, (6787/15625)⟩, ⟨467, true, (25941/250000)⟩, ⟨247, true, (94027/250000)⟩, ⟨167, true, (21519/200000)⟩, ⟨156, true, (315817/1000000)⟩, ⟨569, true, (156297/1000000)⟩, ⟨469, true, (16577/100000)⟩, ⟨369, false, (243023/500000)⟩, ⟨136, false, (549/1250)⟩, ⟨356, false, (108519/500000)⟩, ⟨69, false, (130453/200000)⟩, ⟨135, false, (179591/250000)⟩, ⟨134, false, (178353/250000)⟩, ⟨13, true, (140959/500000)⟩, ⟨123, true, (15639/125000)⟩, ⟨145, true, (71647/250000)⟩, ⟨369, true, (180541/500000)⟩, ⟨359, true, (3097/8000)⟩, ⟨345, true, (70409/250000)⟩, ⟨69, true, (4033/12500)⟩, ⟨34, true, (381409/1000000)⟩, ⟨357, true, (1609/8000)⟩, ⟨47, true, (32391/200000)⟩, ⟨367, true, (87541/500000)⟩, ⟨267, true, (44293/250000)⟩, ⟨139, true, (174867/1000000)⟩, ⟨129, true, (119767/1000000)⟩, ⟨234, true, (15639/125000)⟩, ⟨235, true, (147319/1000000)⟩, ⟨26, false, (435957/1000000)⟩, ⟨149, false, (239483/500000)⟩, ⟨148, false, (10510662499/15625000000)⟩, ⟨458, false, (44922645469/125000000000)⟩, ⟨145, false, (239483/500000)⟩, ⟨389, false, (61244490367/100000000000)⟩, ⟨349, false, (12207521107/15625000000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨59, false, (19646251299/31250000000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨38, false, (100386962877/250000000000)⟩, ⟨35, false, (429926606801/500000000000)⟩, ⟨34, false, (23220326311/31250000000)⟩, ⟨28, false, (209983338687/500000000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (135771/250000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (260517/500000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (260517/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (70492143261/250000000000)⟩, ⟨35, true, (135771/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 32, 36, 39, 46, 48, 50, 51, 56, 57, 62, 64, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,6,9), 7, 0,4, true⟩, [17, 56, 64, 33, 30, 76, 49], ⟨47, false, (82959/200000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 0,1, true⟩, [18, 57, 65, 34, 24, 7, 75], ⟨17, true, (157859/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 0,9, true⟩, [19, 58, 66, 35, 79, 31], ⟨79, true, (23137/200000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 4,5, false⟩, [20, 59, 67, 36, 31, 66, 65], ⟨457, true, (129093/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 4,9, false⟩, [21, 60, 68, 37, 71, 20], ⟨479, true, (41127/250000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 5,9, false⟩, [22, 61, 69, 38, 32, 20], ⟨579, true, (51989/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [49, 65, 67, 2, 36, 84, 29], ⟨37, true, (175973/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [50, 66, 68, 3, 44, 45, 31], ⟨237, true, (129423/1000000)⟩⟩]
def state10 : List Endpoint := [⟨237, true, (129423/1000000)⟩, ⟨37, true, (175973/500000)⟩, ⟨579, true, (51989/500000)⟩, ⟨479, true, (41127/250000)⟩, ⟨457, true, (129093/1000000)⟩, ⟨79, true, (23137/200000)⟩, ⟨17, true, (157859/1000000)⟩, ⟨47, false, (82959/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [51, 67, 69, 4, 17, 27, 26], ⟨367, false, (145823/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [52, 68, 70, 5, 51, 50], ⟨478, false, (120309/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [50, 68, 5, 71, 86, 16, 39], ⟨67, true, (189127/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [1, 68, 71, 22, 48, 3, 84], ⟨236, true, (26561/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [22, 68, 70, 25, 37, 75, 74], ⟨457, true, (134447/1000000)⟩⟩, ⟨.polynomial 0, [18, 89, 84], ⟨24, true, (209071/500000)⟩⟩, ⟨.polynomial 56, [18, 90, 23], ⟨34, true, (403417/1000000)⟩⟩, ⟨.polynomial 57, [47, 12, 10], ⟨49, true, (110537/250000)⟩⟩]
def state11 : List Endpoint := [⟨49, true, (110537/250000)⟩, ⟨34, true, (403417/1000000)⟩, ⟨24, true, (209071/500000)⟩, ⟨457, true, (134447/1000000)⟩, ⟨236, true, (26561/250000)⟩, ⟨67, true, (189127/1000000)⟩, ⟨478, false, (120309/250000)⟩, ⟨367, false, (145823/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [91, 14, 75], ⟨15, true, (343859/1000000)⟩⟩, ⟨.polynomial 59, [6, 14, 73], ⟨69, true, (99453/250000)⟩⟩, ⟨.polynomial 60, [52, 18, 74], ⟨269, true, (47169/125000)⟩⟩, ⟨.polynomial 61, [28, 84, 82], ⟨345, true, (284569/1000000)⟩⟩, ⟨.polynomial 62, [29, 53, 31], ⟨347, true, (75483/200000)⟩⟩, ⟨.polynomial 1, [66, 85, 16], ⟨347, false, (261887/500000)⟩⟩, ⟨.polynomial 63, [53, 86, 16], ⟨359, true, (398103/1000000)⟩⟩, ⟨.polynomial 2, [30, 87, 78], ⟨389, true, (206513/500000)⟩⟩]
def state12 : List Endpoint := [⟨389, true, (206513/500000)⟩, ⟨359, true, (398103/1000000)⟩, ⟨347, false, (261887/500000)⟩, ⟨347, true, (75483/200000)⟩, ⟨345, true, (284569/1000000)⟩, ⟨269, true, (47169/125000)⟩, ⟨69, true, (99453/250000)⟩, ⟨15, true, (343859/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [11, 85, 83], ⟨145, true, (320447/1000000)⟩⟩, ⟨.polynomial 3, [86, 20, 83], ⟨149, true, (87627/250000)⟩⟩, ⟨.polynomial 6, [12, 62, 105, 96, 73], ⟨29, true, (35169/250000)⟩⟩, ⟨.polynomial 8, [107, 3, 104, 100, 77], ⟨239, true, (160963/1000000)⟩⟩, ⟨.polynomial 65, [13, 63, 51, 95, 50], ⟨39, true, (373129/1000000)⟩⟩, ⟨.polynomial 9, [102, 96, 1, 97, 73], ⟨234, true, (64913/500000)⟩⟩, ⟨.polynomial 11, [106, 100, 14, 101, 84], ⟨469, true, (33977/200000)⟩⟩, ⟨.polynomial 12, [1, 0, 102, 98, 77], ⟨346, true, (100089/1000000)⟩⟩]
def state13 : List Endpoint := [⟨346, true, (100089/1000000)⟩, ⟨469, true, (33977/200000)⟩, ⟨234, true, (64913/500000)⟩, ⟨39, true, (373129/1000000)⟩, ⟨239, true, (160963/1000000)⟩, ⟨29, true, (35169/250000)⟩, ⟨149, true, (87627/250000)⟩, ⟨145, true, (320447/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨346, true, (100089/1000000)⟩, ⟨469, true, (33977/200000)⟩, ⟨234, true, (64913/500000)⟩, ⟨39, true, (373129/1000000)⟩, ⟨239, true, (160963/1000000)⟩, ⟨29, true, (35169/250000)⟩, ⟨149, true, (87627/250000)⟩, ⟨145, true, (320447/1000000)⟩, ⟨359, true, (398103/1000000)⟩, ⟨347, false, (261887/500000)⟩, ⟨347, true, (75483/200000)⟩, ⟨345, true, (284569/1000000)⟩, ⟨269, true, (47169/125000)⟩, ⟨69, true, (99453/250000)⟩, ⟨15, true, (343859/1000000)⟩, ⟨34, true, (403417/1000000)⟩, ⟨24, true, (209071/500000)⟩, ⟨457, true, (134447/1000000)⟩, ⟨236, true, (26561/250000)⟩, ⟨367, false, (145823/500000)⟩, ⟨37, true, (175973/500000)⟩, ⟨479, true, (41127/250000)⟩, ⟨17, true, (157859/1000000)⟩, ⟨47, false, (82959/200000)⟩, ⟨146, false, (3931/15625)⟩, ⟨136, true, (131433/500000)⟩, ⟨126, true, (306353/1000000)⟩, ⟨368, true, (6307/50000)⟩, ⟨169, false, (6787/15625)⟩, ⟨247, true, (94027/250000)⟩, ⟨167, true, (21519/200000)⟩, ⟨156, true, (315817/1000000)⟩, ⟨569, true, (156297/1000000)⟩, ⟨369, false, (243023/500000)⟩, ⟨136, false, (549/1250)⟩, ⟨69, false, (130453/200000)⟩, ⟨135, false, (179591/250000)⟩, ⟨134, false, (178353/250000)⟩, ⟨13, true, (140959/500000)⟩, ⟨123, true, (15639/125000)⟩, ⟨369, true, (180541/500000)⟩, ⟨26, false, (435957/1000000)⟩, ⟨149, false, (239483/500000)⟩, ⟨349, false, (12207521107/15625000000)⟩, ⟨249, false, (432599/500000)⟩, ⟨124, false, (6365513833/7812500000)⟩, ⟨59, false, (19646251299/31250000000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨35, false, (429926606801/500000000000)⟩, ⟨34, false, (23220326311/31250000000)⟩, ⟨28, false, (209983338687/500000000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (135771/250000)⟩, ⟨349, true, (347/500)⟩, ⟨134, true, (260517/500000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (260517/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (135771/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 25, 27, 30, 31, 33, 34, 35, 40, 42, 44, 45, 46, 47, 49, 50, 52, 53, 54, 55, 56, 58, 71, 72, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 13, [70, 7, 14, 11, 36], ⟨45, true, (47309/125000)⟩⟩, ⟨.polynomial 66, [39, 8, 15, 63, 37], ⟨14, true, (9379/25000)⟩⟩, ⟨.polynomial 67, [40, 33, 16, 27, 38], ⟨16, true, (124883/500000)⟩⟩, ⟨.polynomial 68, [72, 29, 0, 67, 44], ⟨146, true, (118633/1000000)⟩⟩, ⟨.polynomial 69, [4, 35, 63, 0, 38], ⟨456, true, (97091/1000000)⟩⟩, ⟨.polynomial 70, [25, 61, 27, 15, 28], ⟨137, true, (111271/500000)⟩⟩, ⟨.polynomial 71, [0, 58, 64, 36, 25], ⟨179, true, (105273/1000000)⟩⟩, ⟨.polynomial 18, [12, 13, 74, 70, 54], ⟨129, true, (27803/200000)⟩⟩]
def state14 : List Endpoint := [⟨129, true, (27803/200000)⟩, ⟨179, true, (105273/1000000)⟩, ⟨137, true, (111271/500000)⟩, ⟨456, true, (97091/1000000)⟩, ⟨146, true, (118633/1000000)⟩, ⟨16, true, (124883/500000)⟩, ⟨14, true, (9379/25000)⟩, ⟨45, true, (47309/125000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [11, 14, 75, 69, 55], ⟨139, true, (119251/500000)⟩⟩, ⟨.polynomial 20, [13, 30, 72, 67, 52], ⟨279, true, (116503/1000000)⟩⟩, ⟨.polynomial 72, [71, 62, 68, 11, 43], ⟨479, true, (33059/200000)⟩⟩, ⟨.polynomial 73, [19, 63, 69, 43, 44], ⟨579, true, (53039/500000)⟩⟩, ⟨.polynomial 74, [50, 75, 3, 28, 79, 14, 57], ⟨39, true, (377341/1000000)⟩⟩, ⟨.polynomial 75, [53, 29, 26, 15, 0, 77, 57], ⟨36, true, (6869/25000)⟩⟩, ⟨.polynomial 76, [12, 54, 20, 0, 81, 14, 61], ⟨136, true, (147183/500000)⟩⟩, ⟨.polynomial 77, [13, 73, 21, 35, 82, 25, 62], ⟨137, true, (29511/125000)⟩⟩]
def state15 : List Endpoint := [⟨137, true, (29511/125000)⟩, ⟨136, true, (147183/500000)⟩, ⟨36, true, (6869/25000)⟩, ⟨39, true, (377341/1000000)⟩, ⟨579, true, (53039/500000)⟩, ⟨479, true, (33059/200000)⟩, ⟨279, true, (116503/1000000)⟩, ⟨139, true, (119251/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 78, [32, 56, 80, 3, 85, 20, 59], ⟨26, true, (16083/62500)⟩⟩, ⟨.polynomial 25, [69, 82, 7, 13, 29, 73, 59], ⟨267, true, (101647/500000)⟩⟩, ⟨.polynomial 26, [70, 80, 76, 14, 58, 74, 60], ⟨367, true, (194313/1000000)⟩⟩, ⟨.polynomial 79, [71, 26, 7, 15, 51, 75, 61], ⟨567, true, (59421/500000)⟩⟩, ⟨.polynomial 80, [91, 21, 12, 89, 87, 84, 44], ⟨29, true, (29713/200000)⟩⟩, ⟨.polynomial 81, [81, 90, 35, 21, 59, 16, 69], ⟨146, true, (130597/1000000)⟩⟩, ⟨.polynomial 82, [93, 11, 89, 51, 1, 78, 45], ⟨129, true, (30939/200000)⟩⟩, ⟨.polynomial 28, [93, 79, 37, 33, 61, 40, 59], ⟨47, true, (18983/62500)⟩⟩]
def state16 : List Endpoint := [⟨47, true, (18983/62500)⟩, ⟨129, true, (30939/200000)⟩, ⟨146, true, (130597/1000000)⟩, ⟨29, true, (29713/200000)⟩, ⟨567, true, (59421/500000)⟩, ⟨367, true, (194313/1000000)⟩, ⟨267, true, (101647/500000)⟩, ⟨26, true, (16083/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 83, [62, 13, 91, 34, 11, 80, 47], ⟨139, true, (56313/200000)⟩⟩, ⟨.polynomial 29, [95, 31, 39, 86, 63, 82, 61], ⟨49, true, (316839/500000)⟩⟩, ⟨.polynomial 30, [96, 15, 94, 87, 46, 83, 73], ⟨357, true, (114193/500000)⟩⟩, ⟨.polynomial 84, [29, 58, 92, 86, 66, 22, 64], ⟨256, true, (7121/50000)⟩⟩, ⟨.polynomial 34, [98, 58, 42, 9, 66, 8, 64], ⟨67, true, (3453/15625)⟩⟩, ⟨.polynomial 85, [44, 82, 5, 56, 49, 84, 38], ⟨68, true, (103633/500000)⟩⟩, ⟨.polynomial 35, [37, 82, 84, 31, 86, 62, 58], ⟨457, true, (27689/200000)⟩⟩, ⟨.polynomial 86, [69, 83, 28, 89, 17, 24, 65], ⟨79, true, (178441/1000000)⟩⟩]
def state17 : List Endpoint := [⟨79, true, (178441/1000000)⟩, ⟨457, true, (27689/200000)⟩, ⟨68, true, (103633/500000)⟩, ⟨67, true, (3453/15625)⟩, ⟨256, true, (7121/50000)⟩, ⟨357, true, (114193/500000)⟩, ⟨49, true, (316839/500000)⟩, ⟨139, true, (56313/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨79, true, (178441/1000000)⟩, ⟨457, true, (27689/200000)⟩, ⟨68, true, (103633/500000)⟩, ⟨67, true, (3453/15625)⟩, ⟨256, true, (7121/50000)⟩, ⟨357, true, (114193/500000)⟩, ⟨49, true, (316839/500000)⟩, ⟨139, true, (56313/200000)⟩, ⟨47, true, (18983/62500)⟩, ⟨129, true, (30939/200000)⟩, ⟨146, true, (130597/1000000)⟩, ⟨367, true, (194313/1000000)⟩, ⟨267, true, (101647/500000)⟩, ⟨26, true, (16083/62500)⟩, ⟨137, true, (29511/125000)⟩, ⟨136, true, (147183/500000)⟩, ⟨36, true, (6869/25000)⟩, ⟨39, true, (377341/1000000)⟩, ⟨579, true, (53039/500000)⟩, ⟨479, true, (33059/200000)⟩, ⟨179, true, (105273/1000000)⟩, ⟨456, true, (97091/1000000)⟩, ⟨14, true, (9379/25000)⟩, ⟨45, true, (47309/125000)⟩, ⟨346, true, (100089/1000000)⟩, ⟨234, true, (64913/500000)⟩, ⟨15, true, (343859/1000000)⟩, ⟨236, true, (26561/250000)⟩, ⟨17, true, (157859/1000000)⟩, ⟨126, true, (306353/1000000)⟩, ⟨167, true, (21519/200000)⟩, ⟨136, false, (549/1250)⟩, ⟨69, false, (130453/200000)⟩, ⟨134, false, (178353/250000)⟩, ⟨123, true, (15639/125000)⟩, ⟨149, false, (239483/500000)⟩, ⟨349, false, (12207521107/15625000000)⟩, ⟨249, false, (432599/500000)⟩, ⟨59, false, (19646251299/31250000000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨34, false, (23220326311/31250000000)⟩, ⟨28, false, (209983338687/500000000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨679, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (135771/250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 27, 30, 31, 32, 34, 46, 50, 54, 58, 62, 66, 67, 69, 71, 74, 75, 76, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 93, 95, 96, 98, 99, 100, 101, 102, 104] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 87, [34, 43, 29, 48, 27, 20, 31], ⟨279, true, (29207/250000)⟩⟩, ⟨.polynomial 37, [14, 57, 53], ⟨24, true, (6927/15625)⟩⟩, ⟨.polynomial 88, [0, 8, 39], ⟨29, true, (6619/31250)⟩⟩, ⟨.polynomial 38, [19, 59, 27], ⟨34, true, (467849/1000000)⟩⟩, ⟨.polynomial 89, [60, 6, 49], ⟨48, true, (196633/500000)⟩⟩, ⟨.polynomial 90, [13, 5, 24], ⟨49, true, (80933/125000)⟩⟩, ⟨.polynomial 42, [58, 10, 27], ⟨245, true, (332511/1000000)⟩⟩, ⟨.polynomial 91, [59, 36, 17], ⟨124, true, (10599/20000)⟩⟩]
def state18 : List Endpoint := [⟨124, true, (10599/20000)⟩, ⟨245, true, (332511/1000000)⟩, ⟨49, true, (80933/125000)⟩, ⟨48, true, (196633/500000)⟩, ⟨34, true, (467849/1000000)⟩, ⟨29, true, (6619/31250)⟩, ⟨24, true, (6927/15625)⟩, ⟨279, true, (29207/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [20, 7, 51], ⟨269, true, (206561/500000)⟩⟩, ⟨.polynomial 45, [33, 58, 30], ⟨345, true, (14509/50000)⟩⟩, ⟨.polynomial 92, [34, 25, 20], ⟨134, true, (131263/250000)⟩⟩, ⟨.polynomial 93, [44, 61, 46], ⟨139, false, (249189/500000)⟩⟩, ⟨.polynomial 94, [17, 26, 56], ⟨135, true, (278737/500000)⟩⟩, ⟨.polynomial 48, [24, 61, 56], ⟨369, true, (380313/1000000)⟩⟩, ⟨.polynomial 50, [15, 60, 58], ⟨145, true, (64889/200000)⟩⟩, ⟨.polynomial 51, [61, 34, 35], ⟨149, true, (22723/62500)⟩⟩]
def state19 : List Endpoint := [⟨149, true, (22723/62500)⟩, ⟨145, true, (64889/200000)⟩, ⟨369, true, (380313/1000000)⟩, ⟨135, true, (278737/500000)⟩, ⟨139, false, (249189/500000)⟩, ⟨134, true, (131263/250000)⟩, ⟨345, true, (14509/50000)⟩, ⟨269, true, (206561/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 95, [46, 36, 59], ⟨169, true, (76467/250000)⟩⟩, ⟨.polynomial 96, [12, 59], ⟨248, true, (15417/100000)⟩⟩, ⟨.polynomial 52, [43], ⟨123, true, (64913/500000)⟩⟩, ⟨.polynomial 53, [45], ⟨13, true, (343859/1000000)⟩⟩, ⟨.polynomial 54, [5], ⟨134, false, (135111/200000)⟩⟩, ⟨.polynomial 54, [10], ⟨145, false, (118737/250000)⟩⟩, ⟨.polynomial 55, [12], ⟨135, false, (35491/50000)⟩⟩, ⟨.polynomial 55, [10], ⟨345, false, (221263/500000)⟩⟩]
def state20 : List Endpoint := [⟨345, false, (221263/500000)⟩, ⟨135, false, (35491/50000)⟩, ⟨145, false, (118737/250000)⟩, ⟨134, false, (135111/200000)⟩, ⟨13, true, (343859/1000000)⟩, ⟨123, true, (64913/500000)⟩, ⟨248, true, (15417/100000)⟩, ⟨169, true, (76467/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [66, 76, 80, 37, 4, 5, 3], ⟨136, false, (402697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [67, 77, 81, 38, 48, 18], ⟨456, true, (106311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [68, 78, 82, 39, 48, 18], ⟨146, true, (135339/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [69, 79, 83, 40, 21, 78], ⟨469, true, (100293/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [68, 52, 84, 44, 54, 15, 13], ⟨156, true, (14249/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [69, 53, 85, 45, 57, 43, 75], ⟨167, true, (23929/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [68, 48, 30, 85, 86, 4, 2], ⟨467, true, (112693/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,1, false⟩, [63, 74, 31, 34, 11, 6, 19], ⟨137, false, (352117/1000000)⟩⟩]
def state21 : List Endpoint := [⟨137, false, (352117/1000000)⟩, ⟨467, true, (112693/1000000)⟩, ⟨167, true, (23929/200000)⟩, ⟨156, true, (14249/40000)⟩, ⟨469, true, (100293/500000)⟩, ⟨146, true, (135339/1000000)⟩, ⟨456, true, (106311/1000000)⟩, ⟨136, false, (402697/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [69, 4, 23, 84, 57, 82], ⟨346, true, (13087/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [9, 7, 82, 0, 13, 55, 59], ⟨16, true, (350437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, false⟩, [13, 7, 49, 1, 70, 41], ⟨369, false, (115011/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [14, 8, 50, 2, 25, 20], ⟨456, true, (21683/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [15, 9, 51, 3, 24, 71], ⟨169, false, (206341/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [73, 9, 23, 4, 95, 35, 34], ⟨26, true, (279453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,3, false⟩, [74, 10, 24, 5, 34, 55], ⟨36, true, (55661/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [75, 11, 25, 6, 20, 31, 48], ⟨126, true, (327931/1000000)⟩⟩]
def state22 : List Endpoint := [⟨126, true, (327931/1000000)⟩, ⟨36, true, (55661/200000)⟩, ⟨26, true, (279453/1000000)⟩, ⟨169, false, (206341/500000)⟩, ⟨456, true, (21683/200000)⟩, ⟨369, false, (115011/250000)⟩, ⟨16, true, (350437/1000000)⟩, ⟨346, true, (13087/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨126, true, (327931/1000000)⟩, ⟨36, true, (55661/200000)⟩, ⟨26, true, (279453/1000000)⟩, ⟨169, false, (206341/500000)⟩, ⟨456, true, (21683/200000)⟩, ⟨369, false, (115011/250000)⟩, ⟨16, true, (350437/1000000)⟩, ⟨346, true, (13087/125000)⟩, ⟨137, false, (352117/1000000)⟩, ⟨467, true, (112693/1000000)⟩, ⟨167, true, (23929/200000)⟩, ⟨156, true, (14249/40000)⟩, ⟨469, true, (100293/500000)⟩, ⟨146, true, (135339/1000000)⟩, ⟨136, false, (402697/1000000)⟩, ⟨135, false, (35491/50000)⟩, ⟨145, false, (118737/250000)⟩, ⟨134, false, (135111/200000)⟩, ⟨13, true, (343859/1000000)⟩, ⟨248, true, (15417/100000)⟩, ⟨169, true, (76467/250000)⟩, ⟨149, true, (22723/62500)⟩, ⟨145, true, (64889/200000)⟩, ⟨369, true, (380313/1000000)⟩, ⟨345, true, (14509/50000)⟩, ⟨269, true, (206561/500000)⟩, ⟨34, true, (467849/1000000)⟩, ⟨79, true, (178441/1000000)⟩, ⟨357, true, (114193/500000)⟩, ⟨139, true, (56313/200000)⟩, ⟨47, true, (18983/62500)⟩, ⟨367, true, (194313/1000000)⟩, ⟨267, true, (101647/500000)⟩, ⟨137, true, (29511/125000)⟩, ⟨136, true, (147183/500000)⟩, ⟨14, true, (9379/25000)⟩, ⟨69, false, (130453/200000)⟩, ⟨349, false, (12207521107/15625000000)⟩, ⟨249, false, (432599/500000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨28, false, (209983338687/500000000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨679, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (135771/250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 30, 31, 36, 40, 45, 47, 48, 51, 52, 54, 55, 62, 72, 76, 77, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [37, 12, 23, 7, 17, 21], ⟨146, false, (10373/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [16, 44, 34, 29, 25, 23], ⟨457, true, (142409/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 0,4, true⟩, [7, 44, 48, 33, 28, 55, 41], ⟨47, false, (93619/250000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 0,1, true⟩, [8, 45, 49, 34, 21, 9, 54], ⟨17, true, (97877/500000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 0,6, true⟩, [9, 46, 50, 35, 5, 40], ⟨67, false, (5192/15625)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 4,9, false⟩, [10, 47, 51, 36, 53, 17], ⟨479, true, (45211/250000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 1,9, true⟩, [11, 48, 52, 37, 35, 26], ⟨179, true, (3711/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 50, 51, 5, 33, 61, 25], ⟨37, true, (101787/250000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (101787/250000)⟩, ⟨179, true, (3711/31250)⟩, ⟨479, true, (45211/250000)⟩, ⟨67, false, (5192/15625)⟩, ⟨17, true, (97877/500000)⟩, ⟨47, false, (93619/250000)⟩, ⟨457, true, (142409/1000000)⟩, ⟨146, false, (10373/50000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 50, 1, 18, 30, 12, 53], ⟨457, true, (149593/1000000)⟩⟩, ⟨.polynomial 0, [11, 62, 58], ⟨24, true, (465453/1000000)⟩⟩, ⟨.polynomial 57, [40, 37, 4], ⟨49, true, (663013/1000000)⟩⟩, ⟨.polynomial 58, [63, 7, 54], ⟨15, true, (190877/500000)⟩⟩, ⟨.polynomial 97, [61, 12, 25], ⟨124, true, (55627/100000)⟩⟩, ⟨.polynomial 98, [62, 45, 22], ⟨247, true, (408987/1000000)⟩⟩, ⟨.polynomial 99, [63, 39, 26], ⟨249, true, (176677/250000)⟩⟩, ⟨.polynomial 100, [22, 49, 28], ⟨134, true, (534401/1000000)⟩⟩]
def state24 : List Endpoint := [⟨134, true, (534401/1000000)⟩, ⟨249, true, (176677/250000)⟩, ⟨247, true, (408987/1000000)⟩, ⟨124, true, (55627/100000)⟩, ⟨15, true, (190877/500000)⟩, ⟨49, true, (663013/1000000)⟩, ⟨24, true, (465453/1000000)⟩, ⟨457, true, (149593/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 62, [23, 47, 25], ⟨347, true, (205851/500000)⟩⟩, ⟨.polynomial 64, [8, 61, 60], ⟨145, true, (335593/1000000)⟩⟩, ⟨.polynomial 3, [62, 12, 11], ⟨149, true, (98149/250000)⟩⟩, ⟨.polynomial 101, [29, 12, 61], ⟨169, true, (331397/1000000)⟩⟩, ⟨.polynomial 102, [75, 39, 10, 70, 60], ⟨234, true, (137213/1000000)⟩⟩, ⟨.polynomial 103, [5, 44, 28, 50, 58], ⟨136, true, (297867/1000000)⟩⟩, ⟨.polynomial 104, [12, 70, 11, 1, 60], ⟨34, true, (478501/1000000)⟩⟩, ⟨.polynomial 10, [58, 72, 76, 10, 64], ⟨146, true, (69637/500000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (69637/500000)⟩, ⟨34, true, (478501/1000000)⟩, ⟨136, true, (297867/1000000)⟩, ⟨234, true, (137213/1000000)⟩, ⟨169, true, (331397/1000000)⟩, ⟨149, true, (98149/250000)⟩, ⟨145, true, (335593/1000000)⟩, ⟨347, true, (205851/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨146, true, (69637/500000)⟩, ⟨34, true, (478501/1000000)⟩, ⟨136, true, (297867/1000000)⟩, ⟨234, true, (137213/1000000)⟩, ⟨169, true, (331397/1000000)⟩, ⟨149, true, (98149/250000)⟩, ⟨145, true, (335593/1000000)⟩, ⟨347, true, (205851/500000)⟩, ⟨249, true, (176677/250000)⟩, ⟨247, true, (408987/1000000)⟩, ⟨15, true, (190877/500000)⟩, ⟨49, true, (663013/1000000)⟩, ⟨24, true, (465453/1000000)⟩, ⟨37, true, (101787/250000)⟩, ⟨67, false, (5192/15625)⟩, ⟨17, true, (97877/500000)⟩, ⟨47, false, (93619/250000)⟩, ⟨146, false, (10373/50000)⟩, ⟨16, true, (350437/1000000)⟩, ⟨137, false, (352117/1000000)⟩, ⟨156, true, (14249/40000)⟩, ⟨136, false, (402697/1000000)⟩, ⟨135, false, (35491/50000)⟩, ⟨134, false, (135111/200000)⟩, ⟨13, true, (343859/1000000)⟩, ⟨369, true, (380313/1000000)⟩, ⟨14, true, (9379/25000)⟩, ⟨69, false, (130453/200000)⟩, ⟨249, false, (432599/500000)⟩, ⟨49, false, (20474287751/25000000000)⟩, ⟨24, false, (242951911/390625000)⟩, ⟨679, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 16, 19, 20, 21, 23, 30, 32, 35, 38, 39, 41, 42, 47, 59, 60, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 77] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 11, [40, 8, 11, 37, 30], ⟨469, true, (204811/1000000)⟩⟩, ⟨.polynomial 105, [17, 24, 2, 34, 8], ⟨14, false, (506383/1000000)⟩⟩, ⟨.polynomial 106, [3, 7, 28, 38, 31], ⟨134, true, (273647/500000)⟩⟩, ⟨.polynomial 107, [31, 26, 6, 8, 39], ⟨124, false, (382291/500000)⟩⟩, ⟨.polynomial 12, [7, 3, 41, 40, 32], ⟨346, true, (107079/1000000)⟩⟩, ⟨.polynomial 108, [0, 10, 41, 5, 28], ⟨469, true, (41061/200000)⟩⟩, ⟨.polynomial 66, [30, 12, 16, 3, 28], ⟨14, true, (114229/250000)⟩⟩, ⟨.polynomial 66, [31, 13, 17, 4, 5], ⟨135, true, (4003/6250)⟩⟩]
def state26 : List Endpoint := [⟨135, true, (4003/6250)⟩, ⟨14, true, (114229/250000)⟩, ⟨469, true, (41061/200000)⟩, ⟨346, true, (107079/1000000)⟩, ⟨124, false, (382291/500000)⟩, ⟨134, true, (273647/500000)⟩, ⟨14, false, (506383/1000000)⟩, ⟨469, true, (204811/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 66, [6, 30, 32, 14, 18], ⟨134, false, (639271/1000000)⟩⟩, ⟨.polynomial 109, [33, 14, 47, 6, 7], ⟨139, true, (73421/200000)⟩⟩, ⟨.polynomial 110, [50, 12, 28, 5, 27], ⟨36, true, (314403/1000000)⟩⟩, ⟨.polynomial 111, [38, 32, 0, 15, 36], ⟨16, false, (416691/1000000)⟩⟩, ⟨.polynomial 112, [52, 16, 30, 6, 39], ⟨146, true, (157553/1000000)⟩⟩, ⟨.polynomial 69, [8, 33, 48, 0, 34], ⟨456, true, (131107/1000000)⟩⟩, ⟨.polynomial 70, [27, 47, 29, 21, 33], ⟨47, true, (336413/1000000)⟩⟩, ⟨.polynomial 70, [28, 48, 30, 22, 31], ⟨137, true, (316327/1000000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (316327/1000000)⟩, ⟨47, true, (336413/1000000)⟩, ⟨456, true, (131107/1000000)⟩, ⟨146, true, (157553/1000000)⟩, ⟨16, false, (416691/1000000)⟩, ⟨36, true, (314403/1000000)⟩, ⟨139, true, (73421/200000)⟩, ⟨134, false, (639271/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 70, [32, 35, 29, 49, 23], ⟨17, false, (57077/250000)⟩⟩, ⟨.polynomial 113, [30, 49, 56, 1, 0], ⟨357, true, (294703/1000000)⟩⟩, ⟨.polynomial 114, [25, 50, 0, 51, 37], ⟨457, true, (186573/1000000)⟩⟩, ⟨.polynomial 115, [50, 20, 53, 59, 44, 4, 48], ⟨367, true, (221121/1000000)⟩⟩, ⟨.polynomial 116, [6, 44, 55, 13, 15, 30, 8], ⟨345, true, (30827/100000)⟩⟩, ⟨.polynomial 117, [0, 39, 27, 10, 13, 61, 12], ⟨56, true, (427213/1000000)⟩⟩, ⟨.polynomial 118, [55, 11, 6, 62, 29, 40, 13], ⟨67, true, (63489/200000)⟩⟩, ⟨.polynomial 119, [28, 12, 13, 63, 59, 41, 50], ⟨134, true, (614439/1000000)⟩⟩]
def state28 : List Endpoint := [⟨134, true, (614439/1000000)⟩, ⟨67, true, (63489/200000)⟩, ⟨56, true, (427213/1000000)⟩, ⟨345, true, (30827/100000)⟩, ⟨367, true, (221121/1000000)⟩, ⟨457, true, (186573/1000000)⟩, ⟨357, true, (294703/1000000)⟩, ⟨17, false, (57077/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨134, true, (614439/1000000)⟩, ⟨67, true, (63489/200000)⟩, ⟨56, true, (427213/1000000)⟩, ⟨345, true, (30827/100000)⟩, ⟨367, true, (221121/1000000)⟩, ⟨457, true, (186573/1000000)⟩, ⟨137, true, (316327/1000000)⟩, ⟨139, true, (73421/200000)⟩, ⟨134, false, (639271/1000000)⟩, ⟨124, false, (382291/500000)⟩, ⟨234, true, (137213/1000000)⟩, ⟨149, true, (98149/250000)⟩, ⟨247, true, (408987/1000000)⟩, ⟨24, true, (465453/1000000)⟩, ⟨67, false, (5192/15625)⟩, ⟨17, true, (97877/500000)⟩, ⟨47, false, (93619/250000)⟩, ⟨16, true, (350437/1000000)⟩, ⟨135, false, (35491/50000)⟩, ⟨13, true, (343859/1000000)⟩, ⟨69, false, (130453/200000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 8, 14, 15, 20, 27, 29, 33, 36, 38, 39, 40, 42, 46, 48, 51, 56, 57, 60, 61, 63, 64] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 119, [8, 20, 7, 26, 23, 17, 11], ⟨36, false, (355659/1000000)⟩⟩, ⟨.polynomial 120, [22, 27, 23, 3, 6, 18, 15], ⟨145, true, (342359/1000000)⟩⟩, ⟨.polynomial 121, [20, 18, 5, 17, 2, 27, 0], ⟨37, false, (216619/500000)⟩⟩, ⟨.polynomial 122, [0, 12, 9, 16, 18, 13, 22], ⟨247, false, (457021/1000000)⟩⟩, ⟨.polynomial 122, [23, 16, 10, 17, 19, 14, 13], ⟨37, true, (82327/200000)⟩⟩, ⟨.polynomial 123, [9, 18, 6, 15, 0, 29, 1], ⟨36, true, (25267/62500)⟩⟩]
def state29 : List Endpoint := [⟨36, true, (25267/62500)⟩, ⟨37, true, (82327/200000)⟩, ⟨247, false, (457021/1000000)⟩, ⟨37, false, (216619/500000)⟩, ⟨145, true, (342359/1000000)⟩, ⟨36, false, (355659/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCQS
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  exact false_of_endpoints (index := areaIndex (0,3,6))
    (l := 0) (u := 5) (low := (25267/62500)) (high := (355659/1000000))
    hstate29 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmmpmppmpm.bounds_hold p hc  hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmppmpmp
