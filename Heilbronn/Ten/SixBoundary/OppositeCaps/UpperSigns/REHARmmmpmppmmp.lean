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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmpmppmm

/-! The scalar contradiction of the RE/HA route Rmmmpmppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmppmmp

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

def facts : List SFact := [Bracket.fact (6,9,3) true, Bracket.fact (7,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-52855800309/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((10450975977/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-133101952251/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((1049134823/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-1414851167/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-30143389667/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((9706591123/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-3462301179/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((6902063/8000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-19193/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-25879866273/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((17081447779/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-63359196321/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb17 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht13 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨578, false, (649474951873/1000000000000)⟩, ⟨458, false, (166013617221/500000000000)⟩, ⟨136, false, (114988453419/200000000000)⟩, ⟨358, false, (414471/1000000)⟩, ⟨135, false, (840731948731/1000000000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨258, false, (10211435439/12500000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨249, false, (874533/1000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨239, false, (148447/200000)⟩, ⟨123, false, (128624426749/200000000000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨16, false, (633303607573/1000000000000)⟩, ⟨58, false, (21869/25000)⟩, ⟨48, false, (696401/1000000)⟩, ⟨14, false, (741227/1000000)⟩, ⟨45, false, (605247442119/1000000000000)⟩, ⟨39, false, (822781543/1000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨34, false, (388849572693/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (255405570143/1000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (20139763203/200000000000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨349, true, (62066443707/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨249, true, (6959670319/20000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨245, true, (123805581183/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (585529/1000000)⟩, ⟨34, true, (394752557881/1000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (182991079963/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,8) true (649474951873/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((649474951873/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (166013617221/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((166013617221/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (114988453419/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((114988453419/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (414471/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((414471/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (840731948731/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((840731948731/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (420110038523/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((420110038523/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (414471/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((414471/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (10211435439/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10211435439/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (384896803979/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((384896803979/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (874533/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((874533/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (609025655733/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((609025655733/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (430421408129/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((430421408129/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (148447/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((148447/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (128624426749/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((128624426749/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (148447/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((148447/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (121970141527/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((121970141527/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (633303607573/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((633303607573/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (21869/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((21869/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (696401/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((696401/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (741227/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((741227/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (605247442119/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((605247442119/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (822781543/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((822781543/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (21548333009/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((21548333009/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (388849572693/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((388849572693/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (255405570143/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-255405570143/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (20139763203/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-20139763203/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (79889961477/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-79889961477/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (585529/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-585529/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (62066443707/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-62066443707/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (197423321399/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-197423321399/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (6959670319/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-6959670319/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (585529/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-585529/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (123805581183/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-123805581183/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (585529/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-585529/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (394752557881/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-394752557881/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (182991079963/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-182991079963/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,7,8⟩
def clause : Clause := [[(1,[45, 78]), (-1,[47, 58]), (-1,[48, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,7,8⟩
def clause : Clause := [[(-1,[24, 478]), (-1,[47, 248]), (1,[48, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(1,[234, 469]), (-1,[246, 349]), (-1,[249, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (1,[68, 578]), (-1,[78, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 5 6 7 8
def clause : Clause := [[(1,[567, 248]), (-1,[678, 245]), (-1,[578, 246]), (-1,[568, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 4 0 2 5 8
def clause : Clause := [[(-1,[25, 348]), (1,[258, 34]), (-1,[58, 234]), (-1,[28, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 6 0 4 5 7
def clause : Clause := [[(-1,[45, 167]), (1,[457, 16]), (-1,[57, 146]), (-1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (5,7,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (-1,[(0,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [[(-1,[234, 137]), (-1,[123, 347]), (1,[237, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 6 8 2 3 5 7
def clause : Clause := [[(-1,[235, 678]), (1,[357, 268]), (-1,[257, 368]), (-1,[237, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (0,2,3,4,5) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 2 5 7 8
def clause : Clause := [[(-1,[257, 138]), (-1,[578, 123]), (1,[278, 135]), (-1,[258, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,7,2,3,8) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.1
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.2
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 2 3 4 5 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [71, 69, 36], ⟨45, true, (143349/500000)⟩⟩, ⟨.polynomial 1, [18, 70, 29], ⟨78, false, (12569/25000)⟩⟩, ⟨.polynomial 2, [81, 70, 79, 74, 24], ⟨28, true, (104983/1000000)⟩⟩, ⟨.polynomial 3, [77, 72, 76, 74, 23], ⟨37, true, (75313/500000)⟩⟩, ⟨.polynomial 4, [75, 72, 74, 73, 24], ⟨78, true, (149507/1000000)⟩⟩, ⟨.polynomial 5, [84, 55, 78, 68, 28], ⟨235, true, (121711/500000)⟩⟩, ⟨.polynomial 6, [80, 50, 79, 54, 12], ⟨36, true, (219957/1000000)⟩⟩, ⟨.polynomial 7, [70, 51, 1, 55, 13], ⟨236, true, (58611/500000)⟩⟩]
def state0 : List Endpoint := [⟨236, true, (58611/500000)⟩, ⟨36, true, (219957/1000000)⟩, ⟨235, true, (121711/500000)⟩, ⟨78, true, (149507/1000000)⟩, ⟨37, true, (75313/500000)⟩, ⟨28, true, (104983/1000000)⟩, ⟨78, false, (12569/25000)⟩, ⟨45, true, (143349/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 40, 79, 66, 26], ⟨247, true, (11057/100000)⟩⟩, ⟨.polynomial 9, [69, 57, 68, 58, 24], ⟨146, true, (195123/1000000)⟩⟩, ⟨.polynomial 10, [69, 56, 67, 58, 25], ⟨469, true, (10039/100000)⟩⟩, ⟨.polynomial 11, [60, 41, 52, 49, 15], ⟨149, true, (2028/15625)⟩⟩, ⟨.polynomial 12, [61, 38, 54, 2, 14], ⟨147, true, (7191/50000)⟩⟩, ⟨.polynomial 13, [58, 39, 55, 44, 15], ⟨157, true, (5441/40000)⟩⟩, ⟨.polynomial 14, [85, 42, 83, 46, 12], ⟨457, true, (51609/500000)⟩⟩, ⟨.polynomial 15, [12, 58, 83, 77, 22], ⟨38, true, (114861/1000000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (114861/1000000)⟩, ⟨457, true, (51609/500000)⟩, ⟨157, true, (5441/40000)⟩, ⟨147, true, (7191/50000)⟩, ⟨149, true, (2028/15625)⟩, ⟨469, true, (10039/100000)⟩, ⟨146, true, (195123/1000000)⟩, ⟨247, true, (11057/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [84, 40, 11, 45, 16], ⟨68, true, (120783/1000000)⟩⟩, ⟨.polynomial 17, [41, 78, 45, 76, 46, 8, 27], ⟨567, true, (97299/1000000)⟩⟩, ⟨.polynomial 18, [95, 65, 86, 81, 15, 68, 41], ⟨258, true, (319999/1000000)⟩⟩, ⟨.polynomial 19, [96, 52, 87, 78, 16, 56, 26], ⟨46, true, (767/6250)⟩⟩, ⟨.polynomial 20, [97, 52, 1, 91, 17, 5, 37], ⟨247, true, (135393/1000000)⟩⟩, ⟨.polynomial 21, [20, 47, 90, 11, 92, 52, 37], ⟨457, true, (5413/50000)⟩⟩, ⟨.polynomial 22, [95, 46, 65, 87, 6, 4, 39], ⟨367, true, (6543/62500)⟩⟩, ⟨.polynomial 23, [73, 49, 61, 0, 68, 57, 28], ⟨567, true, (57799/500000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (57799/500000)⟩, ⟨367, true, (6543/62500)⟩, ⟨457, true, (5413/50000)⟩, ⟨247, true, (135393/1000000)⟩, ⟨46, true, (767/6250)⟩, ⟨258, true, (319999/1000000)⟩, ⟨567, true, (97299/1000000)⟩, ⟨68, true, (120783/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [74, 49, 62, 63, 73, 51, 28], ⟨479, true, (25061/200000)⟩⟩, ⟨.polynomial 25, [18, 5, 73], ⟨34, true, (435677/1000000)⟩⟩, ⟨.polynomial 26, [97, 95, 4], ⟨45, true, (14713/50000)⟩⟩, ⟨.polynomial 27, [98, 94, 14], ⟨14, true, (16491/50000)⟩⟩, ⟨.polynomial 28, [8, 11, 61], ⟨48, true, (336503/1000000)⟩⟩, ⟨.polynomial 29, [100, 93, 4], ⟨49, true, (62261/200000)⟩⟩, ⟨.polynomial 30, [22, 89, 78], ⟨234, true, (151611/500000)⟩⟩, ⟨.polynomial 31, [73, 8, 57], ⟨136, true, (4542/15625)⟩⟩]
def state3 : List Endpoint := [⟨136, true, (4542/15625)⟩, ⟨234, true, (151611/500000)⟩, ⟨49, true, (62261/200000)⟩, ⟨48, true, (336503/1000000)⟩, ⟨14, true, (16491/50000)⟩, ⟨45, true, (14713/50000)⟩, ⟨34, true, (435677/1000000)⟩, ⟨479, true, (25061/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨136, true, (4542/15625)⟩, ⟨234, true, (151611/500000)⟩, ⟨49, true, (62261/200000)⟩, ⟨48, true, (336503/1000000)⟩, ⟨14, true, (16491/50000)⟩, ⟨45, true, (14713/50000)⟩, ⟨34, true, (435677/1000000)⟩, ⟨567, true, (57799/500000)⟩, ⟨247, true, (135393/1000000)⟩, ⟨46, true, (767/6250)⟩, ⟨68, true, (120783/1000000)⟩, ⟨38, true, (114861/1000000)⟩, ⟨157, true, (5441/40000)⟩, ⟨147, true, (7191/50000)⟩, ⟨149, true, (2028/15625)⟩, ⟨469, true, (10039/100000)⟩, ⟨146, true, (195123/1000000)⟩, ⟨37, true, (75313/500000)⟩, ⟨458, false, (166013617221/500000000000)⟩, ⟨358, false, (414471/1000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨258, false, (10211435439/12500000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨249, false, (874533/1000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨239, false, (148447/200000)⟩, ⟨123, false, (128624426749/200000000000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨16, false, (633303607573/1000000000000)⟩, ⟨48, false, (696401/1000000)⟩, ⟨14, false, (741227/1000000)⟩, ⟨45, false, (605247442119/1000000000000)⟩, ⟨39, false, (822781543/1000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (585529/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 15, 16, 18, 19, 20, 21, 22, 28, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56, 58, 61, 62, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 94, 96, 97, 98, 99, 100, 101, 103, 105, 107, 108, 109, 111] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [7, 39, 37], ⟨578, true, (150799/500000)⟩⟩, ⟨.polynomial 33, [0, 20], ⟨357, true, (44851/250000)⟩⟩, ⟨.polynomial 34, [3], ⟨123, true, (151611/500000)⟩⟩, ⟨.polynomial 35, [57], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 36, [59], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [41, 3, 75, 22, 72, 52, 45], ⟨179, true, (28267/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [41, 51, 71, 23, 11, 61, 48], ⟨457, true, (34193/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [41, 0, 77, 78, 10, 76], ⟨78, true, (158343/1000000)⟩⟩]
def state4 : List Endpoint := [⟨78, true, (158343/1000000)⟩, ⟨457, true, (34193/250000)⟩, ⟨179, true, (28267/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (151611/500000)⟩, ⟨357, true, (44851/250000)⟩, ⟨578, true, (150799/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 4,8, false⟩, [42, 1, 78, 79, 40, 26], ⟨478, false, (533407/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [41, 50, 19, 18, 85, 10, 73], ⟨236, true, (6473/50000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [41, 48, 76, 78, 12, 24, 25], ⟨479, true, (424/3125)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [41, 64, 73, 1, 39, 37], ⟨126, false, (348183/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,9, false⟩, [42, 65, 74, 2, 39, 36], ⟨269, false, (144199/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [43, 66, 75, 3, 10, 33], ⟨136, false, (537719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [44, 67, 76, 4, 75, 65, 58], ⟨156, true, (260551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [41, 28, 73, 23, 74, 57, 55], ⟨579, true, (62037/500000)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (62037/500000)⟩, ⟨156, true, (260551/1000000)⟩, ⟨136, false, (537719/1000000)⟩, ⟨269, false, (144199/200000)⟩, ⟨126, false, (348183/500000)⟩, ⟨479, true, (424/3125)⟩, ⟨236, true, (6473/50000)⟩, ⟨478, false, (533407/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [41, 57, 73, 78, 89, 87, 8], ⟨67, true, (51489/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [42, 58, 74, 79, 77, 10, 16], ⟨567, true, (131537/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [42, 7, 74, 26, 92, 22, 85], ⟨17, true, (14773/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [42, 31, 77, 79, 20, 74, 73], ⟨347, true, (41677/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [43, 32, 78, 80, 10, 70, 20], ⟨367, true, (4933/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [44, 33, 79, 81, 83, 64, 37], ⟨467, true, (105337/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [43, 65, 72, 75, 28, 94], ⟨36, true, (11457/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [43, 36, 71, 3, 24, 20], ⟨237, true, (76943/500000)⟩⟩]
def state6 : List Endpoint := [⟨237, true, (76943/500000)⟩, ⟨36, true, (11457/50000)⟩, ⟨467, true, (105337/1000000)⟩, ⟨367, true, (4933/40000)⟩, ⟨347, true, (41677/125000)⟩, ⟨17, true, (14773/125000)⟩, ⟨567, true, (131537/1000000)⟩, ⟨67, true, (51489/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨237, true, (76943/500000)⟩, ⟨36, true, (11457/50000)⟩, ⟨467, true, (105337/1000000)⟩, ⟨367, true, (4933/40000)⟩, ⟨347, true, (41677/125000)⟩, ⟨17, true, (14773/125000)⟩, ⟨567, true, (131537/1000000)⟩, ⟨67, true, (51489/500000)⟩, ⟨579, true, (62037/500000)⟩, ⟨156, true, (260551/1000000)⟩, ⟨136, false, (537719/1000000)⟩, ⟨269, false, (144199/200000)⟩, ⟨126, false, (348183/500000)⟩, ⟨478, false, (533407/1000000)⟩, ⟨179, true, (28267/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (151611/500000)⟩, ⟨357, true, (44851/250000)⟩, ⟨234, true, (151611/500000)⟩, ⟨46, true, (767/6250)⟩, ⟨38, true, (114861/1000000)⟩, ⟨157, true, (5441/40000)⟩, ⟨147, true, (7191/50000)⟩, ⟨146, true, (195123/1000000)⟩, ⟨358, false, (414471/1000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨258, false, (10211435439/12500000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨249, false, (874533/1000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨14, false, (741227/1000000)⟩, ⟨45, false, (605247442119/1000000000000)⟩, ⟨39, false, (822781543/1000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 18, 19, 20, 21, 22, 25, 33, 35, 36, 37, 40, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 84, 85, 86, 87, 88, 91, 94, 95, 98, 99, 100] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [26, 23, 49, 4, 27, 16], ⟨457, false, (20347/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 23, 50, 19, 69, 68, 67], ⟨27, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 42, 5, 51, 17, 53], ⟨357, false, (227759/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [13, 43, 6, 52, 59, 49, 48], ⟨457, true, (28097/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 44, 7, 53, 59, 28], ⟨147, true, (9611/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 45, 8, 54, 57, 14], ⟨157, true, (146331/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [19, 45, 49, 8, 25, 6, 68], ⟨236, true, (140267/1000000)⟩⟩, ⟨.polynomial 37, [14, 46], ⟨58, true, (175707/250000)⟩⟩]
def state7 : List Endpoint := [⟨58, true, (175707/250000)⟩, ⟨236, true, (140267/1000000)⟩, ⟨157, true, (146331/1000000)⟩, ⟨147, true, (9611/62500)⟩, ⟨457, true, (28097/200000)⟩, ⟨357, false, (227759/500000)⟩, ⟨27, true, (116991/1000000)⟩, ⟨457, false, (20347/62500)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [10, 48], ⟨134, true, (705187/1000000)⟩⟩, ⟨.polynomial 39, [7, 73, 67], ⟨25, true, (302991/1000000)⟩⟩, ⟨.polynomial 40, [11, 30, 64], ⟨34, true, (22243/50000)⟩⟩, ⟨.polynomial 0, [76, 75, 7], ⟨45, true, (65297/200000)⟩⟩, ⟨.polynomial 41, [5, 72, 66], ⟨234, true, (326267/1000000)⟩⟩, ⟨.polynomial 42, [71, 70, 21], ⟨259, true, (155037/500000)⟩⟩, ⟨.polynomial 43, [63, 17, 54], ⟨136, true, (12373/40000)⟩⟩, ⟨.polynomial 44, [64, 62, 29], ⟨139, true, (74767/250000)⟩⟩]
def state8 : List Endpoint := [⟨139, true, (74767/250000)⟩, ⟨136, true, (12373/40000)⟩, ⟨259, true, (155037/500000)⟩, ⟨234, true, (326267/1000000)⟩, ⟨45, true, (65297/200000)⟩, ⟨34, true, (22243/50000)⟩, ⟨25, true, (302991/1000000)⟩, ⟨134, true, (705187/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [18, 59, 55], ⟨478, true, (291337/1000000)⟩⟩, ⟨.polynomial 46, [23, 58, 56], ⟨578, true, (317537/1000000)⟩⟩, ⟨.polynomial 47, [86, 6, 8, 7, 56], ⟨24, true, (95803/500000)⟩⟩, ⟨.polynomial 2, [87, 11, 9, 40, 57], ⟨28, true, (116209/1000000)⟩⟩, ⟨.polynomial 48, [7, 72, 37, 76, 46], ⟨235, true, (164027/500000)⟩⟩, ⟨.polynomial 49, [8, 6, 38, 75, 47], ⟨236, true, (38419/250000)⟩⟩, ⟨.polynomial 50, [9, 71, 39, 26, 48], ⟨237, true, (156437/1000000)⟩⟩, ⟨.polynomial 51, [10, 69, 84, 79, 49], ⟨245, true, (32059/125000)⟩⟩]
def state9 : List Endpoint := [⟨245, true, (32059/125000)⟩, ⟨237, true, (156437/1000000)⟩, ⟨236, true, (38419/250000)⟩, ⟨235, true, (164027/500000)⟩, ⟨28, true, (116209/1000000)⟩, ⟨24, true, (95803/500000)⟩, ⟨578, true, (317537/1000000)⟩, ⟨478, true, (291337/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 9, [85, 78, 84, 15, 58], ⟨146, true, (196829/1000000)⟩⟩, ⟨.polynomial 52, [81, 67, 77, 69, 41], ⟨359, true, (262749/1000000)⟩⟩, ⟨.polynomial 53, [43, 21, 87, 75, 52], ⟨127, true, (7519/62500)⟩⟩, ⟨.polynomial 11, [18, 69, 11, 73, 42], ⟨149, true, (39309/250000)⟩⟩, ⟨.polynomial 12, [19, 68, 77, 3, 38], ⟨147, true, (78003/500000)⟩⟩, ⟨.polynomial 14, [94, 11, 93, 12, 28], ⟨78, true, (10871/62500)⟩⟩, ⟨.polynomial 15, [10, 80, 22, 92, 58], ⟨38, true, (1197/10000)⟩⟩, ⟨.polynomial 54, [18, 36, 22, 29, 48, 96, 63], ⟨37, true, (173387/1000000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (173387/1000000)⟩, ⟨38, true, (1197/10000)⟩, ⟨78, true, (10871/62500)⟩, ⟨147, true, (78003/500000)⟩, ⟨149, true, (39309/250000)⟩, ⟨127, true, (7519/62500)⟩, ⟨359, true, (262749/1000000)⟩, ⟨146, true, (196829/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [74, 97, 4, 96, 76, 37, 48], ⟨79, true, (11197/100000)⟩⟩, ⟨.polynomial 56, [9, 82, 29, 50, 91, 24, 48], ⟨247, true, (45781/250000)⟩⟩, ⟨.polynomial 57, [13, 73, 92, 82, 11, 75, 31], ⟨268, true, (58951/500000)⟩⟩, ⟨.polynomial 24, [91, 49, 81, 82, 26, 43, 50], ⟨479, true, (37143/200000)⟩⟩, ⟨.polynomial 27, [101, 41, 7], ⟨14, true, (36719/100000)⟩⟩, ⟨.polynomial 30, [15, 97, 91], ⟨234, true, (84919/250000)⟩⟩, ⟨.polynomial 58, [42, 65], ⟨357, true, (198331/1000000)⟩⟩, ⟨.polynomial 34, [1], ⟨123, true, (84919/250000)⟩⟩]
def state11 : List Endpoint := [⟨123, true, (84919/250000)⟩, ⟨357, true, (198331/1000000)⟩, ⟨234, true, (84919/250000)⟩, ⟨14, true, (36719/100000)⟩, ⟨479, true, (37143/200000)⟩, ⟨268, true, (58951/500000)⟩, ⟨247, true, (45781/250000)⟩, ⟨79, true, (11197/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨123, true, (84919/250000)⟩, ⟨357, true, (198331/1000000)⟩, ⟨234, true, (84919/250000)⟩, ⟨14, true, (36719/100000)⟩, ⟨479, true, (37143/200000)⟩, ⟨268, true, (58951/500000)⟩, ⟨247, true, (45781/250000)⟩, ⟨79, true, (11197/100000)⟩, ⟨37, true, (173387/1000000)⟩, ⟨38, true, (1197/10000)⟩, ⟨78, true, (10871/62500)⟩, ⟨147, true, (78003/500000)⟩, ⟨127, true, (7519/62500)⟩, ⟨359, true, (262749/1000000)⟩, ⟨146, true, (196829/1000000)⟩, ⟨236, true, (38419/250000)⟩, ⟨24, true, (95803/500000)⟩, ⟨578, true, (317537/1000000)⟩, ⟨139, true, (74767/250000)⟩, ⟨136, true, (12373/40000)⟩, ⟨259, true, (155037/500000)⟩, ⟨45, true, (65297/200000)⟩, ⟨25, true, (302991/1000000)⟩, ⟨134, true, (705187/1000000)⟩, ⟨157, true, (146331/1000000)⟩, ⟨27, true, (116991/1000000)⟩, ⟨156, true, (260551/1000000)⟩, ⟨269, false, (144199/200000)⟩, ⟨126, false, (348183/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨358, false, (414471/1000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨258, false, (10211435439/12500000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨249, false, (874533/1000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨14, false, (741227/1000000)⟩, ⟨45, false, (605247442119/1000000000000)⟩, ⟨39, false, (822781543/1000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 21, 22, 24, 25, 26, 28, 30, 31, 34, 38, 49, 51, 52, 55, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 35, [23], ⟨145, false, (294813/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [44, 2, 69, 9, 68, 19, 48], ⟨179, true, (57617/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [44, 54, 9, 10, 23, 62, 51], ⟨457, true, (144703/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [42, 62, 67, 18, 3, 34], ⟨136, false, (1663/3125)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [43, 63, 68, 19, 24, 17, 53], ⟨569, true, (151989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [42, 16, 17, 11, 25, 54, 52], ⟨579, true, (132339/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [42, 54, 11, 70, 31, 75, 16], ⟨67, true, (54511/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [43, 55, 12, 71, 69, 4, 24], ⟨567, true, (8581/62500)⟩⟩]
def state12 : List Endpoint := [⟨567, true, (8581/62500)⟩, ⟨67, true, (54511/500000)⟩, ⟨579, true, (132339/1000000)⟩, ⟨569, true, (151989/1000000)⟩, ⟨136, false, (1663/3125)⟩, ⟨457, true, (144703/1000000)⟩, ⟨179, true, (57617/500000)⟩, ⟨145, false, (294813/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [43, 12, 69, 14, 78, 11, 75], ⟨17, true, (61079/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [43, 33, 21, 71, 11, 69, 32], ⟨347, true, (171011/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [44, 34, 22, 72, 25, 66, 29], ⟨367, true, (32667/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [45, 35, 23, 73, 75, 61, 25], ⟨467, true, (105543/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [44, 62, 68, 71, 83, 28, 34], ⟨26, true, (162243/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [45, 63, 69, 72, 13, 78, 76], ⟨126, true, (20361/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [46, 64, 70, 73, 66, 18, 8], ⟨679, true, (12263/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [46, 29, 34, 74, 17, 15], ⟨236, true, (20331/125000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (20331/125000)⟩, ⟨679, true, (12263/100000)⟩, ⟨126, true, (20361/50000)⟩, ⟨26, true, (162243/1000000)⟩, ⟨467, true, (105543/1000000)⟩, ⟨367, true, (32667/250000)⟩, ⟨347, true, (171011/500000)⟩, ⟨17, true, (61079/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [45, 40, 70, 17, 87, 38, 86], ⟨27, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [13, 62, 6, 71, 17, 3], ⟨127, true, (130527/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [14, 63, 7, 72, 47, 74], ⟨357, false, (90549/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 64, 8, 73, 76, 45], ⟨157, true, (7393/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 65, 9, 74, 33, 67, 15], ⟨579, true, (66487/500000)⟩⟩, ⟨.polynomial 59, [43, 62], ⟨24, true, (101921/500000)⟩⟩, ⟨.polynomial 37, [15, 66], ⟨58, true, (88609/125000)⟩⟩, ⟨.polynomial 38, [11, 68], ⟨134, true, (705393/1000000)⟩⟩]
def state14 : List Endpoint := [⟨134, true, (705393/1000000)⟩, ⟨58, true, (88609/125000)⟩, ⟨24, true, (101921/500000)⟩, ⟨579, true, (66487/500000)⟩, ⟨157, true, (7393/50000)⟩, ⟨357, false, (90549/200000)⟩, ⟨127, true, (130527/1000000)⟩, ⟨27, true, (60043/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [7, 92, 86], ⟨25, true, (153043/500000)⟩⟩, ⟨.polynomial 0, [94, 93, 22], ⟨45, true, (330703/1000000)⟩⟩, ⟨.polynomial 60, [17, 19, 71], ⟨16, true, (16209/50000)⟩⟩, ⟨.polynomial 41, [11, 91, 86], ⟨234, true, (43581/125000)⟩⟩, ⟨.polynomial 42, [90, 89, 7], ⟨259, true, (159487/500000)⟩⟩, ⟨.polynomial 43, [83, 18, 74], ⟨136, true, (79167/250000)⟩⟩, ⟨.polynomial 44, [84, 82, 28], ⟨139, true, (150617/500000)⟩⟩, ⟨.polynomial 46, [23, 77, 75], ⟨578, true, (10103/31250)⟩⟩]
def state15 : List Endpoint := [⟨578, true, (10103/31250)⟩, ⟨139, true, (150617/500000)⟩, ⟨136, true, (79167/250000)⟩, ⟨259, true, (159487/500000)⟩, ⟨234, true, (43581/125000)⟩, ⟨16, true, (16209/50000)⟩, ⟨45, true, (330703/1000000)⟩, ⟨25, true, (153043/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨578, true, (10103/31250)⟩, ⟨139, true, (150617/500000)⟩, ⟨136, true, (79167/250000)⟩, ⟨259, true, (159487/500000)⟩, ⟨234, true, (43581/125000)⟩, ⟨16, true, (16209/50000)⟩, ⟨45, true, (330703/1000000)⟩, ⟨25, true, (153043/500000)⟩, ⟨134, true, (705393/1000000)⟩, ⟨58, true, (88609/125000)⟩, ⟨24, true, (101921/500000)⟩, ⟨579, true, (66487/500000)⟩, ⟨157, true, (7393/50000)⟩, ⟨357, false, (90549/200000)⟩, ⟨127, true, (130527/1000000)⟩, ⟨27, true, (60043/500000)⟩, ⟨679, true, (12263/100000)⟩, ⟨126, true, (20361/50000)⟩, ⟨26, true, (162243/1000000)⟩, ⟨347, true, (171011/500000)⟩, ⟨17, true, (61079/500000)⟩, ⟨136, false, (1663/3125)⟩, ⟨179, true, (57617/500000)⟩, ⟨145, false, (294813/1000000)⟩, ⟨123, true, (84919/250000)⟩, ⟨38, true, (1197/10000)⟩, ⟨156, true, (260551/1000000)⟩, ⟨269, false, (144199/200000)⟩, ⟨126, false, (348183/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨358, false, (414471/1000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨258, false, (10211435439/12500000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨14, false, (741227/1000000)⟩, ⟨45, false, (605247442119/1000000000000)⟩, ⟨39, false, (822781543/1000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 23, 28, 30, 31, 32, 41, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 2, [70, 9, 7, 25, 42], ⟨28, true, (7437/62500)⟩⟩, ⟨.polynomial 48, [5, 57, 25, 60, 32], ⟨235, true, (71151/200000)⟩⟩, ⟨.polynomial 49, [6, 4, 26, 60, 33], ⟨236, true, (84499/500000)⟩⟩, ⟨.polynomial 50, [7, 56, 27, 22, 34], ⟨237, true, (176859/1000000)⟩⟩, ⟨.polynomial 9, [68, 62, 67, 12, 42], ⟨146, true, (9843/50000)⟩⟩, ⟨.polynomial 52, [64, 51, 61, 53, 28], ⟨359, true, (272719/1000000)⟩⟩, ⟨.polynomial 11, [14, 52, 7, 56, 35], ⟨149, true, (78871/500000)⟩⟩, ⟨.polynomial 12, [15, 51, 60, 2, 28], ⟨147, true, (157677/1000000)⟩⟩]
def state16 : List Endpoint := [⟨147, true, (157677/1000000)⟩, ⟨149, true, (78871/500000)⟩, ⟨359, true, (272719/1000000)⟩, ⟨146, true, (9843/50000)⟩, ⟨237, true, (176859/1000000)⟩, ⟨236, true, (84499/500000)⟩, ⟨235, true, (71151/200000)⟩, ⟨28, true, (7437/62500)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [7, 62, 17, 73, 41], ⟨38, true, (121339/1000000)⟩⟩, ⟨.polynomial 54, [13, 29, 17, 24, 33, 77, 45], ⟨37, true, (46143/250000)⟩⟩, ⟨.polynomial 55, [56, 78, 3, 77, 58, 30, 33], ⟨79, true, (1838/15625)⟩⟩, ⟨.polynomial 57, [9, 54, 72, 63, 7, 56, 24], ⟨268, true, (128509/1000000)⟩⟩, ⟨.polynomial 24, [71, 34, 62, 63, 20, 23, 41], ⟨479, true, (6103/31250)⟩⟩, ⟨.polynomial 30, [10, 76, 71], ⟨234, true, (177499/500000)⟩⟩, ⟨.polynomial 58, [33, 46], ⟨357, true, (4069/20000)⟩⟩, ⟨.polynomial 34, [1], ⟨123, true, (177499/500000)⟩⟩]
def state17 : List Endpoint := [⟨123, true, (177499/500000)⟩, ⟨357, true, (4069/20000)⟩, ⟨234, true, (177499/500000)⟩, ⟨479, true, (6103/31250)⟩, ⟨268, true, (128509/1000000)⟩, ⟨79, true, (1838/15625)⟩, ⟨37, true, (46143/250000)⟩, ⟨38, true, (121339/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 35, [24], ⟨145, false, (294607/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 2, 84, 7, 83, 18, 63], ⟨179, true, (115467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [59, 69, 7, 8, 24, 77, 66], ⟨457, true, (7323/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [58, 11, 39, 87, 37, 82, 36], ⟨267, true, (73577/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 78, 83, 17, 35, 10, 88], ⟨67, true, (55547/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [59, 79, 84, 18, 5, 52], ⟨136, false, (16557/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [60, 80, 85, 19, 25, 16, 70], ⟨569, true, (77433/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [58, 70, 11, 86, 84, 4, 23], ⟨567, true, (139447/1000000)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (139447/1000000)⟩, ⟨569, true, (77433/500000)⟩, ⟨136, false, (16557/31250)⟩, ⟨67, true, (55547/500000)⟩, ⟨267, true, (73577/500000)⟩, ⟨457, true, (7323/50000)⟩, ⟨179, true, (115467/1000000)⟩, ⟨145, false, (294607/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [58, 36, 38, 85, 10, 83, 32], ⟨347, true, (34511/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [59, 37, 39, 86, 22, 80, 27], ⟨367, true, (134619/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [60, 38, 40, 87, 89, 75, 21], ⟨467, true, (105547/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [55, 71, 7, 41, 30, 73, 4], ⟨579, true, (5391/40000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [55, 44, 88, 8, 97, 33, 94], ⟨17, true, (122819/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [61, 78, 84, 87, 99, 39, 36], ⟨26, true, (165683/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [62, 79, 85, 88, 14, 94, 92], ⟨126, true, (207833/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [63, 80, 86, 89, 82, 18, 3], ⟨679, true, (62663/500000)⟩⟩]
def state19 : List Endpoint := [⟨679, true, (62663/500000)⟩, ⟨126, true, (207833/500000)⟩, ⟨26, true, (165683/1000000)⟩, ⟨17, true, (122819/1000000)⟩, ⟨579, true, (5391/40000)⟩, ⟨467, true, (105547/1000000)⟩, ⟨367, true, (134619/1000000)⟩, ⟨347, true, (34511/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨679, true, (62663/500000)⟩, ⟨126, true, (207833/500000)⟩, ⟨26, true, (165683/1000000)⟩, ⟨17, true, (122819/1000000)⟩, ⟨467, true, (105547/1000000)⟩, ⟨367, true, (134619/1000000)⟩, ⟨347, true, (34511/100000)⟩, ⟨567, true, (139447/1000000)⟩, ⟨569, true, (77433/500000)⟩, ⟨136, false, (16557/31250)⟩, ⟨67, true, (55547/500000)⟩, ⟨457, true, (7323/50000)⟩, ⟨179, true, (115467/1000000)⟩, ⟨145, false, (294607/1000000)⟩, ⟨123, true, (177499/500000)⟩, ⟨357, true, (4069/20000)⟩, ⟨234, true, (177499/500000)⟩, ⟨38, true, (121339/1000000)⟩, ⟨359, true, (272719/1000000)⟩, ⟨146, true, (9843/50000)⟩, ⟨136, true, (79167/250000)⟩, ⟨25, true, (153043/500000)⟩, ⟨157, true, (7393/50000)⟩, ⟨156, true, (260551/1000000)⟩, ⟨269, false, (144199/200000)⟩, ⟨126, false, (348183/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨358, false, (414471/1000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨258, false, (10211435439/12500000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨14, false, (741227/1000000)⟩, ⟨45, false, (605247442119/1000000000000)⟩, ⟨39, false, (822781543/1000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 23, 26, 27, 34, 39, 44, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [28, 19, 20, 55, 16, 14], ⟨236, true, (173087/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [27, 23, 51, 16, 68, 22, 67], ⟨27, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 43, 7, 52, 16, 3], ⟨127, true, (67637/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 44, 8, 53, 29, 55], ⟨357, false, (225781/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 45, 9, 54, 57, 27], ⟨157, true, (4641/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 46, 10, 55, 23, 48, 13], ⟨579, true, (27081/200000)⟩⟩, ⟨.polynomial 59, [27, 43], ⟨24, true, (8237/40000)⟩⟩, ⟨.polynomial 37, [17, 47], ⟨58, true, (22217/31250)⟩⟩]
def state20 : List Endpoint := [⟨58, true, (22217/31250)⟩, ⟨24, true, (8237/40000)⟩, ⟨579, true, (27081/200000)⟩, ⟨157, true, (4641/31250)⟩, ⟨357, false, (225781/500000)⟩, ⟨127, true, (67637/500000)⟩, ⟨27, true, (24097/200000)⟩, ⟨236, true, (173087/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 38, [12, 49], ⟨134, true, (705397/1000000)⟩⟩, ⟨.polynomial 39, [7, 73, 67], ⟨25, true, (61297/200000)⟩⟩, ⟨.polynomial 0, [75, 74, 21], ⟨45, true, (16623/50000)⟩⟩, ⟨.polynomial 60, [14, 21, 52], ⟨16, true, (326913/1000000)⟩⟩, ⟨.polynomial 41, [11, 72, 67], ⟨234, true, (359087/1000000)⟩⟩, ⟨.polynomial 42, [71, 70, 7], ⟨259, true, (64281/200000)⟩⟩, ⟨.polynomial 43, [64, 19, 55], ⟨136, true, (320619/1000000)⟩⟩, ⟨.polynomial 44, [65, 63, 27], ⟨139, true, (301467/1000000)⟩⟩]
def state21 : List Endpoint := [⟨139, true, (301467/1000000)⟩, ⟨136, true, (320619/1000000)⟩, ⟨259, true, (64281/200000)⟩, ⟨234, true, (359087/1000000)⟩, ⟨16, true, (326913/1000000)⟩, ⟨45, true, (16623/50000)⟩, ⟨25, true, (61297/200000)⟩, ⟨134, true, (705397/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 46, [23, 58, 56], ⟨578, true, (325447/1000000)⟩⟩, ⟨.polynomial 2, [84, 9, 7, 34, 56], ⟨28, true, (59927/500000)⟩⟩, ⟨.polynomial 48, [5, 71, 32, 74, 46], ⟨235, true, (184059/500000)⟩⟩, ⟨.polynomial 49, [6, 4, 33, 74, 47], ⟨236, true, (44079/250000)⟩⟩, ⟨.polynomial 50, [7, 70, 34, 26, 48], ⟨237, true, (46389/250000)⟩⟩, ⟨.polynomial 9, [82, 76, 81, 12, 56], ⟨146, true, (196861/1000000)⟩⟩, ⟨.polynomial 52, [78, 65, 75, 67, 35], ⟨359, true, (27291/100000)⟩⟩, ⟨.polynomial 11, [14, 66, 7, 70, 49], ⟨149, true, (31559/200000)⟩⟩]
def state22 : List Endpoint := [⟨149, true, (31559/200000)⟩, ⟨359, true, (27291/100000)⟩, ⟨146, true, (196861/1000000)⟩, ⟨237, true, (46389/250000)⟩, ⟨236, true, (44079/250000)⟩, ⟨235, true, (184059/500000)⟩, ⟨28, true, (59927/500000)⟩, ⟨578, true, (325447/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 12, [15, 65, 74, 2, 33], ⟨147, true, (158373/1000000)⟩⟩, ⟨.polynomial 15, [7, 76, 17, 87, 55], ⟨38, true, (121869/1000000)⟩⟩, ⟨.polynomial 54, [13, 29, 17, 24, 40, 91, 59], ⟨37, true, (23539/125000)⟩⟩, ⟨.polynomial 55, [70, 92, 3, 91, 72, 30, 40], ⟨79, true, (5897/50000)⟩⟩, ⟨.polynomial 61, [84, 29, 75, 8, 81, 88, 56], ⟨256, true, (118181/500000)⟩⟩, ⟨.polynomial 57, [10, 69, 87, 78, 8, 71, 25], ⟨268, true, (133183/1000000)⟩⟩, ⟨.polynomial 24, [86, 42, 77, 78, 21, 24, 56], ⟨479, true, (39553/200000)⟩⟩, ⟨.polynomial 30, [11, 91, 86], ⟨234, true, (90579/250000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (90579/250000)⟩, ⟨479, true, (39553/200000)⟩, ⟨268, true, (133183/1000000)⟩, ⟨256, true, (118181/500000)⟩, ⟨79, true, (5897/50000)⟩, ⟨37, true, (23539/125000)⟩, ⟨38, true, (121869/1000000)⟩, ⟨147, true, (158373/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 62, [3, 2, 74], ⟨258, true, (92509/200000)⟩⟩, ⟨.polynomial 58, [39, 62], ⟨357, true, (205287/1000000)⟩⟩, ⟨.polynomial 34, [2], ⟨123, true, (90579/250000)⟩⟩, ⟨.polynomial 35, [26], ⟨145, false, (294603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 2, 100, 9, 99, 20, 79], ⟨179, true, (28873/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [75, 85, 9, 10, 26, 93, 82], ⟨457, true, (18341/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [74, 13, 41, 103, 40, 98, 39], ⟨267, true, (149013/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [74, 94, 99, 19, 37, 12, 104], ⟨67, true, (55863/500000)⟩⟩]
def state24 : List Endpoint := [⟨67, true, (55863/500000)⟩, ⟨267, true, (149013/1000000)⟩, ⟨457, true, (18341/125000)⟩, ⟨179, true, (28873/250000)⟩, ⟨145, false, (294603/1000000)⟩, ⟨123, true, (90579/250000)⟩, ⟨357, true, (205287/1000000)⟩, ⟨258, true, (92509/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨67, true, (55863/500000)⟩, ⟨267, true, (149013/1000000)⟩, ⟨457, true, (18341/125000)⟩, ⟨179, true, (28873/250000)⟩, ⟨145, false, (294603/1000000)⟩, ⟨123, true, (90579/250000)⟩, ⟨357, true, (205287/1000000)⟩, ⟨258, true, (92509/200000)⟩, ⟨234, true, (90579/250000)⟩, ⟨479, true, (39553/200000)⟩, ⟨268, true, (133183/1000000)⟩, ⟨38, true, (121869/1000000)⟩, ⟨359, true, (27291/100000)⟩, ⟨146, true, (196861/1000000)⟩, ⟨236, true, (44079/250000)⟩, ⟨578, true, (325447/1000000)⟩, ⟨136, true, (320619/1000000)⟩, ⟨259, true, (64281/200000)⟩, ⟨16, true, (326913/1000000)⟩, ⟨25, true, (61297/200000)⟩, ⟨134, true, (705397/1000000)⟩, ⟨24, true, (8237/40000)⟩, ⟨157, true, (4641/31250)⟩, ⟨127, true, (67637/500000)⟩, ⟨679, true, (62663/500000)⟩, ⟨156, true, (260551/1000000)⟩, ⟨269, false, (144199/200000)⟩, ⟨126, false, (348183/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨358, false, (414471/1000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨258, false, (10211435439/12500000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨14, false, (741227/1000000)⟩, ⟨39, false, (822781543/1000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 17, 18, 20, 23, 25, 26, 28, 30, 31, 33, 35, 37, 40, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [37, 56, 61, 14, 5, 30], ⟨136, false, (132177/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [38, 57, 62, 15, 18, 13, 47], ⟨569, true, (77633/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [36, 47, 12, 63, 61, 4, 17], ⟨567, true, (35061/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [36, 25, 26, 62, 11, 60, 23], ⟨347, true, (346587/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [37, 26, 27, 63, 18, 57, 20], ⟨367, true, (34143/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [32, 47, 6, 28, 22, 49, 3], ⟨579, true, (135599/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [32, 30, 64, 7, 73, 24, 70], ⟨17, true, (30793/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [38, 54, 60, 63, 75, 28, 26], ⟨26, true, (1039/6250)⟩⟩]
def state25 : List Endpoint := [⟨26, true, (1039/6250)⟩, ⟨17, true, (30793/250000)⟩, ⟨579, true, (135599/1000000)⟩, ⟨367, true, (34143/250000)⟩, ⟨347, true, (346587/1000000)⟩, ⟨567, true, (35061/250000)⟩, ⟨569, true, (77633/500000)⟩, ⟨136, false, (132177/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [39, 55, 61, 64, 13, 70, 68], ⟨126, true, (4197/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [40, 56, 62, 65, 58, 18, 3], ⟨679, true, (25213/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [40, 23, 26, 66, 18, 15], ⟨236, true, (89179/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [39, 33, 62, 17, 79, 30, 78], ⟨27, true, (15067/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 54, 7, 63, 17, 3], ⟨127, true, (137557/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 55, 8, 64, 41, 66], ⟨357, false, (450993/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 56, 9, 65, 34, 27], ⟨147, true, (158707/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 57, 10, 66, 69, 40], ⟨157, true, (5953/40000)⟩⟩]
def state26 : List Endpoint := [⟨157, true, (5953/40000)⟩, ⟨147, true, (158707/1000000)⟩, ⟨357, false, (450993/1000000)⟩, ⟨127, true, (137557/1000000)⟩, ⟨27, true, (15067/125000)⟩, ⟨236, true, (89179/500000)⟩, ⟨679, true, (25213/200000)⟩, ⟨126, true, (4197/10000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [16, 57], ⟨58, true, (88947/125000)⟩⟩, ⟨.polynomial 39, [5, 82, 76], ⟨25, true, (38317/125000)⟩⟩, ⟨.polynomial 0, [84, 83, 20], ⟨45, true, (41591/125000)⟩⟩, ⟨.polynomial 60, [12, 19, 61], ⟨16, true, (163949/500000)⟩⟩, ⟨.polynomial 41, [9, 81, 76], ⟨234, true, (182179/500000)⟩⟩, ⟨.polynomial 42, [80, 79, 15], ⟨259, true, (321599/1000000)⟩⟩, ⟨.polynomial 43, [73, 17, 64], ⟨136, true, (80643/250000)⟩⟩, ⟨.polynomial 44, [74, 72, 26], ⟨139, true, (75373/250000)⟩⟩]
def state27 : List Endpoint := [⟨139, true, (75373/250000)⟩, ⟨136, true, (80643/250000)⟩, ⟨259, true, (321599/1000000)⟩, ⟨234, true, (182179/500000)⟩, ⟨16, true, (163949/500000)⟩, ⟨45, true, (41591/125000)⟩, ⟨25, true, (38317/125000)⟩, ⟨58, true, (88947/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 46, [21, 67, 65], ⟨578, true, (81561/250000)⟩⟩, ⟨.polynomial 2, [93, 8, 7, 36, 65], ⟨28, true, (60059/500000)⟩⟩, ⟨.polynomial 48, [5, 80, 31, 83, 56], ⟨235, true, (374221/1000000)⟩⟩, ⟨.polynomial 49, [6, 4, 32, 83, 57], ⟨236, true, (35997/200000)⟩⟩, ⟨.polynomial 50, [7, 79, 33, 24, 58], ⟨237, true, (94891/500000)⟩⟩, ⟨.polynomial 63, [34, 81, 92, 83, 65], ⟨138, true, (52389/250000)⟩⟩, ⟨.polynomial 52, [87, 74, 84, 76, 34], ⟨359, true, (272913/1000000)⟩⟩, ⟨.polynomial 11, [51, 75, 7, 79, 59], ⟨149, true, (789/5000)⟩⟩]
def state28 : List Endpoint := [⟨149, true, (789/5000)⟩, ⟨359, true, (272913/1000000)⟩, ⟨138, true, (52389/250000)⟩, ⟨237, true, (94891/500000)⟩, ⟨236, true, (35997/200000)⟩, ⟨235, true, (374221/1000000)⟩, ⟨28, true, (60059/500000)⟩, ⟨578, true, (81561/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 15, [6, 84, 15, 95, 64], ⟨38, true, (122031/1000000)⟩⟩, ⟨.polynomial 54, [12, 26, 53, 21, 38, 99, 68], ⟨37, true, (95023/500000)⟩⟩, ⟨.polynomial 55, [78, 100, 2, 99, 80, 27, 38], ⟨79, true, (23611/200000)⟩⟩, ⟨.polynomial 61, [92, 26, 83, 7, 89, 96, 65], ⟨256, true, (149/625)⟩⟩, ⟨.polynomial 64, [95, 6, 11, 41, 43, 87, 64], ⟨278, true, (62659/250000)⟩⟩, ⟨.polynomial 57, [10, 78, 96, 87, 8, 80, 23], ⟨268, true, (135481/1000000)⟩⟩, ⟨.polynomial 24, [95, 41, 86, 87, 58, 32, 66], ⟨479, true, (39593/200000)⟩⟩, ⟨.polynomial 30, [11, 100, 95], ⟨234, true, (73197/200000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (73197/200000)⟩, ⟨479, true, (39593/200000)⟩, ⟨268, true, (135481/1000000)⟩, ⟨278, true, (62659/250000)⟩, ⟨256, true, (149/625)⟩, ⟨79, true, (23611/200000)⟩, ⟨37, true, (95023/500000)⟩, ⟨38, true, (122031/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨234, true, (73197/200000)⟩, ⟨479, true, (39593/200000)⟩, ⟨268, true, (135481/1000000)⟩, ⟨278, true, (62659/250000)⟩, ⟨256, true, (149/625)⟩, ⟨79, true, (23611/200000)⟩, ⟨37, true, (95023/500000)⟩, ⟨38, true, (122031/1000000)⟩, ⟨359, true, (272913/1000000)⟩, ⟨236, true, (35997/200000)⟩, ⟨578, true, (81561/250000)⟩, ⟨139, true, (75373/250000)⟩, ⟨136, true, (80643/250000)⟩, ⟨259, true, (321599/1000000)⟩, ⟨16, true, (163949/500000)⟩, ⟨45, true, (41591/125000)⟩, ⟨25, true, (38317/125000)⟩, ⟨157, true, (5953/40000)⟩, ⟨147, true, (158707/1000000)⟩, ⟨127, true, (137557/1000000)⟩, ⟨27, true, (15067/125000)⟩, ⟨679, true, (25213/200000)⟩, ⟨126, true, (4197/10000)⟩, ⟨26, true, (1039/6250)⟩, ⟨17, true, (30793/250000)⟩, ⟨347, true, (346587/1000000)⟩, ⟨145, false, (294603/1000000)⟩, ⟨146, true, (196861/1000000)⟩, ⟨134, true, (705397/1000000)⟩, ⟨156, true, (260551/1000000)⟩, ⟨269, false, (144199/200000)⟩, ⟨126, false, (348183/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨358, false, (414471/1000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨258, false, (10211435439/12500000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨14, false, (741227/1000000)⟩, ⟨39, false, (822781543/1000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 15, 16, 17, 18, 20, 21, 22, 24, 25, 27, 28, 30, 31, 32, 33, 36, 44, 53, 60, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 62, [4, 2, 47], ⟨258, true, (466881/1000000)⟩⟩, ⟨.polynomial 58, [26, 36], ⟨357, true, (103083/500000)⟩⟩, ⟨.polynomial 34, [2], ⟨123, true, (73197/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [47, 1, 72, 9, 71, 14, 51], ⟨179, true, (23099/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [47, 57, 9, 10, 19, 65, 54], ⟨457, true, (4587/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [47, 23, 29, 75, 28, 70, 27], ⟨267, true, (149671/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 66, 71, 15, 26, 12, 76], ⟨67, true, (55999/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [48, 67, 72, 16, 4, 41], ⟨136, false, (132037/250000)⟩⟩]
def state30 : List Endpoint := [⟨136, false, (132037/250000)⟩, ⟨67, true, (55999/500000)⟩, ⟨267, true, (149671/1000000)⟩, ⟨457, true, (4587/31250)⟩, ⟨179, true, (23099/200000)⟩, ⟨123, true, (73197/200000)⟩, ⟨357, true, (103083/500000)⟩, ⟨258, true, (466881/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [49, 68, 73, 17, 21, 16, 58], ⟨569, true, (4853/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [47, 58, 11, 74, 72, 4, 19], ⟨567, true, (140581/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [47, 27, 29, 73, 10, 71, 38], ⟨347, true, (34733/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [48, 28, 30, 74, 20, 68, 23], ⟨367, true, (137551/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [43, 58, 6, 31, 25, 60, 3], ⟨579, true, (27167/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [43, 34, 75, 7, 84, 27, 81], ⟨17, true, (123299/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [49, 65, 71, 74, 11, 80, 78], ⟨126, true, (210861/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [50, 66, 72, 75, 68, 16, 2], ⟨679, true, (126163/1000000)⟩⟩]
def state31 : List Endpoint := [⟨679, true, (126163/1000000)⟩, ⟨126, true, (210861/500000)⟩, ⟨17, true, (123299/1000000)⟩, ⟨579, true, (27167/200000)⟩, ⟨367, true, (137551/1000000)⟩, ⟨347, true, (34733/100000)⟩, ⟨567, true, (140581/1000000)⟩, ⟨569, true, (4853/31250)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [50, 43, 28, 76, 16, 13], ⟨236, true, (36203/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [51, 35, 72, 6, 17, 14], ⟨237, true, (191799/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [50, 35, 73, 16, 90, 34, 89], ⟨27, true, (120543/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [52, 66, 73, 76, 1, 82, 22], ⟨267, true, (150539/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [12, 66, 8, 75, 17, 5], ⟨127, true, (8669/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [13, 67, 9, 76, 53, 78], ⟨357, false, (450707/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 68, 10, 77, 50, 49], ⟨147, true, (1271/8000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 69, 11, 78, 81, 52], ⟨157, true, (148983/1000000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (148983/1000000)⟩, ⟨147, true, (1271/8000)⟩, ⟨357, false, (450707/1000000)⟩, ⟨127, true, (8669/62500)⟩, ⟨267, true, (150539/1000000)⟩, ⟨27, true, (120543/1000000)⟩, ⟨237, true, (191799/1000000)⟩, ⟨236, true, (36203/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 37, [17, 69], ⟨58, true, (88981/125000)⟩⟩, ⟨.polynomial 39, [6, 94, 88], ⟨25, true, (306543/1000000)⟩⟩, ⟨.polynomial 0, [96, 95, 21], ⟨45, true, (20799/62500)⟩⟩, ⟨.polynomial 60, [13, 20, 73], ⟨16, true, (328297/1000000)⟩⟩, ⟨.polynomial 41, [11, 93, 88], ⟨234, true, (73403/200000)⟩⟩, ⟨.polynomial 42, [92, 91, 16], ⟨259, true, (64367/200000)⟩⟩, ⟨.polynomial 43, [85, 18, 76], ⟨136, true, (323551/1000000)⟩⟩, ⟨.polynomial 44, [86, 84, 27], ⟨139, true, (60299/200000)⟩⟩]
def state33 : List Endpoint := [⟨139, true, (60299/200000)⟩, ⟨136, true, (323551/1000000)⟩, ⟨259, true, (64367/200000)⟩, ⟨234, true, (73403/200000)⟩, ⟨16, true, (328297/1000000)⟩, ⟨45, true, (20799/62500)⟩, ⟨25, true, (306543/1000000)⟩, ⟨58, true, (88981/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨139, true, (60299/200000)⟩, ⟨136, true, (323551/1000000)⟩, ⟨259, true, (64367/200000)⟩, ⟨234, true, (73403/200000)⟩, ⟨16, true, (328297/1000000)⟩, ⟨45, true, (20799/62500)⟩, ⟨25, true, (306543/1000000)⟩, ⟨58, true, (88981/125000)⟩, ⟨157, true, (148983/1000000)⟩, ⟨147, true, (1271/8000)⟩, ⟨357, false, (450707/1000000)⟩, ⟨127, true, (8669/62500)⟩, ⟨267, true, (150539/1000000)⟩, ⟨27, true, (120543/1000000)⟩, ⟨679, true, (126163/1000000)⟩, ⟨126, true, (210861/500000)⟩, ⟨17, true, (123299/1000000)⟩, ⟨579, true, (27167/200000)⟩, ⟨347, true, (34733/100000)⟩, ⟨567, true, (140581/1000000)⟩, ⟨179, true, (23099/200000)⟩, ⟨123, true, (73197/200000)⟩, ⟨258, true, (466881/1000000)⟩, ⟨38, true, (122031/1000000)⟩, ⟨359, true, (272913/1000000)⟩, ⟨145, false, (294603/1000000)⟩, ⟨146, true, (196861/1000000)⟩, ⟨134, true, (705397/1000000)⟩, ⟨156, true, (260551/1000000)⟩, ⟨269, false, (144199/200000)⟩, ⟨126, false, (348183/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨358, false, (414471/1000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨258, false, (10211435439/12500000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨39, false, (822781543/1000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 21, 22, 28, 29, 31, 39, 40, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 46, [19, 45, 43], ⟨578, true, (326581/1000000)⟩⟩, ⟨.polynomial 2, [71, 8, 7, 24, 43], ⟨28, true, (60103/500000)⟩⟩, ⟨.polynomial 48, [5, 58, 23, 61, 35], ⟨235, true, (377291/1000000)⟩⟩, ⟨.polynomial 49, [6, 4, 24, 61, 36], ⟨236, true, (90919/500000)⟩⟩, ⟨.polynomial 50, [7, 57, 25, 22, 37], ⟨237, true, (191913/1000000)⟩⟩, ⟨.polynomial 63, [26, 59, 70, 61, 44], ⟨138, true, (42187/200000)⟩⟩, ⟨.polynomial 11, [33, 52, 6, 56, 37], ⟨149, true, (157801/1000000)⟩⟩, ⟨.polynomial 15, [5, 61, 14, 72, 42], ⟨38, true, (30523/250000)⟩⟩]
def state34 : List Endpoint := [⟨38, true, (30523/250000)⟩, ⟨149, true, (157801/1000000)⟩, ⟨138, true, (42187/200000)⟩, ⟨237, true, (191913/1000000)⟩, ⟨236, true, (90919/500000)⟩, ⟨235, true, (377291/1000000)⟩, ⟨28, true, (60103/500000)⟩, ⟨578, true, (326581/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 54, [11, 24, 35, 21, 29, 76, 46], ⟨37, true, (95441/500000)⟩⟩, ⟨.polynomial 55, [55, 77, 2, 76, 57, 25, 34], ⟨79, true, (23619/200000)⟩⟩, ⟨.polynomial 61, [69, 25, 60, 6, 66, 73, 43], ⟨256, true, (239423/1000000)⟩⟩, ⟨.polynomial 64, [72, 5, 10, 32, 33, 64, 42], ⟨278, true, (63301/250000)⟩⟩, ⟨.polynomial 57, [9, 55, 73, 64, 7, 57, 22], ⟨268, true, (427/3125)⟩⟩, ⟨.polynomial 24, [72, 33, 63, 64, 40, 30, 44], ⟨479, true, (198197/1000000)⟩⟩, ⟨.polynomial 30, [10, 77, 72], ⟨234, true, (183919/500000)⟩⟩, ⟨.polynomial 62, [4, 2, 60], ⟨258, true, (469063/1000000)⟩⟩]
def state35 : List Endpoint := [⟨258, true, (469063/1000000)⟩, ⟨234, true, (183919/500000)⟩, ⟨479, true, (198197/1000000)⟩, ⟨268, true, (427/3125)⟩, ⟨278, true, (63301/250000)⟩, ⟨256, true, (239423/1000000)⟩, ⟨79, true, (23619/200000)⟩, ⟨37, true, (95441/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 58, [34, 50], ⟨357, true, (12913/62500)⟩⟩, ⟨.polynomial 34, [2], ⟨123, true, (183919/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [59, 69, 8, 9, 23, 77, 66], ⟨457, true, (146799/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 77, 82, 15, 32, 10, 87], ⟨67, true, (56063/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [60, 78, 83, 16, 2, 53], ⟨136, false, (263933/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [61, 79, 84, 17, 23, 45, 69], ⟨569, true, (38833/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [59, 69, 9, 85, 83, 3, 21], ⟨567, true, (70369/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [59, 31, 34, 84, 8, 82, 50], ⟨347, true, (347707/1000000)⟩⟩]
def state36 : List Endpoint := [⟨347, true, (347707/1000000)⟩, ⟨567, true, (70369/500000)⟩, ⟨569, true, (38833/250000)⟩, ⟨136, false, (263933/500000)⟩, ⟨67, true, (56063/500000)⟩, ⟨457, true, (146799/1000000)⟩, ⟨123, true, (183919/500000)⟩, ⟨357, true, (12913/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [60, 32, 35, 85, 20, 79, 25], ⟨367, true, (69023/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [55, 69, 37, 36, 27, 71, 3], ⟨579, true, (16997/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [55, 40, 86, 38, 95, 30, 92], ⟨17, true, (2467/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [61, 76, 82, 85, 9, 91, 89], ⟨126, true, (52843/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [62, 77, 83, 86, 79, 14, 2], ⟨679, true, (126247/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [62, 55, 30, 87, 14, 11], ⟨236, true, (4559/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [63, 39, 83, 6, 15, 12], ⟨237, true, (24117/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [62, 39, 84, 14, 101, 37, 100], ⟨27, true, (3767/31250)⟩⟩]
def state37 : List Endpoint := [⟨27, true, (3767/31250)⟩, ⟨237, true, (24117/125000)⟩, ⟨236, true, (4559/25000)⟩, ⟨679, true, (126247/1000000)⟩, ⟨126, true, (52843/125000)⟩, ⟨17, true, (2467/20000)⟩, ⟨579, true, (16997/125000)⟩, ⟨367, true, (69023/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨27, true, (3767/31250)⟩, ⟨237, true, (24117/125000)⟩, ⟨236, true, (4559/25000)⟩, ⟨679, true, (126247/1000000)⟩, ⟨126, true, (52843/125000)⟩, ⟨17, true, (2467/20000)⟩, ⟨579, true, (16997/125000)⟩, ⟨367, true, (69023/500000)⟩, ⟨347, true, (347707/1000000)⟩, ⟨567, true, (70369/500000)⟩, ⟨136, false, (263933/500000)⟩, ⟨67, true, (56063/500000)⟩, ⟨457, true, (146799/1000000)⟩, ⟨123, true, (183919/500000)⟩, ⟨258, true, (469063/1000000)⟩, ⟨278, true, (63301/250000)⟩, ⟨38, true, (30523/250000)⟩, ⟨149, true, (157801/1000000)⟩, ⟨179, true, (23099/200000)⟩, ⟨359, true, (272913/1000000)⟩, ⟨145, false, (294603/1000000)⟩, ⟨146, true, (196861/1000000)⟩, ⟨134, true, (705397/1000000)⟩, ⟨156, true, (260551/1000000)⟩, ⟨269, false, (144199/200000)⟩, ⟨126, false, (348183/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨358, false, (414471/1000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨258, false, (10211435439/12500000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨39, false, (822781543/1000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 20, 24, 25, 52, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [27, 40, 47, 50, 1, 56, 15], ⟨267, true, (15137/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 40, 8, 49, 14, 5], ⟨127, true, (27857/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 41, 9, 50, 28, 52], ⟨357, false, (450563/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 42, 10, 51, 25, 24], ⟨147, true, (1987/12500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 43, 11, 52, 55, 27], ⟨157, true, (149063/1000000)⟩⟩, ⟨.polynomial 37, [16, 43], ⟨58, true, (88997/125000)⟩⟩, ⟨.polynomial 39, [6, 68, 62], ⟨25, true, (19159/62500)⟩⟩, ⟨.polynomial 0, [70, 69, 19], ⟨45, true, (332799/1000000)⟩⟩]
def state38 : List Endpoint := [⟨45, true, (332799/1000000)⟩, ⟨25, true, (19159/62500)⟩, ⟨58, true, (88997/125000)⟩, ⟨157, true, (149063/1000000)⟩, ⟨147, true, (1987/12500)⟩, ⟨357, false, (450563/1000000)⟩, ⟨127, true, (27857/200000)⟩, ⟨267, true, (15137/100000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 60, [13, 19, 47], ⟨16, true, (82119/250000)⟩⟩, ⟨.polynomial 41, [11, 67, 62], ⟨234, true, (9209/25000)⟩⟩, ⟨.polynomial 42, [66, 65, 16], ⟨259, true, (40247/125000)⟩⟩, ⟨.polynomial 43, [59, 18, 50], ⟨136, true, (162023/500000)⟩⟩, ⟨.polynomial 46, [21, 52, 50], ⟨578, true, (163369/500000)⟩⟩, ⟨.polynomial 2, [78, 7, 6, 29, 50], ⟨28, true, (120241/1000000)⟩⟩, ⟨.polynomial 48, [4, 65, 27, 68, 42], ⟨235, true, (378843/1000000)⟩⟩, ⟨.polynomial 49, [5, 3, 28, 68, 43], ⟨236, true, (91389/500000)⟩⟩]
def state39 : List Endpoint := [⟨236, true, (91389/500000)⟩, ⟨235, true, (378843/1000000)⟩, ⟨28, true, (120241/1000000)⟩, ⟨578, true, (163369/500000)⟩, ⟨136, true, (162023/500000)⟩, ⟨259, true, (40247/125000)⟩, ⟨234, true, (9209/25000)⟩, ⟨16, true, (82119/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 50, [6, 64, 29, 24, 44], ⟨237, true, (192993/1000000)⟩⟩, ⟨.polynomial 63, [30, 66, 77, 68, 51], ⟨138, true, (13227/62500)⟩⟩, ⟨.polynomial 15, [4, 67, 12, 78, 48], ⟨38, true, (122119/1000000)⟩⟩, ⟨.polynomial 54, [9, 24, 41, 19, 32, 82, 52], ⟨37, true, (95649/500000)⟩⟩, ⟨.polynomial 55, [61, 83, 37, 82, 63, 25, 40], ⟨79, true, (118111/1000000)⟩⟩, ⟨.polynomial 61, [75, 25, 66, 5, 72, 79, 49], ⟨256, true, (239941/1000000)⟩⟩, ⟨.polynomial 64, [78, 4, 9, 35, 36, 70, 48], ⟨278, true, (50899/200000)⟩⟩, ⟨.polynomial 57, [8, 61, 79, 70, 6, 63, 20], ⟨268, true, (137227/1000000)⟩⟩]
def state40 : List Endpoint := [⟨268, true, (137227/1000000)⟩, ⟨278, true, (50899/200000)⟩, ⟨256, true, (239941/1000000)⟩, ⟨79, true, (118111/1000000)⟩, ⟨37, true, (95649/500000)⟩, ⟨38, true, (122119/1000000)⟩, ⟨138, true, (13227/62500)⟩, ⟨237, true, (192993/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 24, [78, 42, 69, 70, 46, 30, 50], ⟨479, true, (39667/200000)⟩⟩, ⟨.polynomial 30, [9, 83, 78], ⟨234, true, (184389/500000)⟩⟩, ⟨.polynomial 62, [4, 2, 66], ⟨258, true, (58771/125000)⟩⟩, ⟨.polynomial 34, [1], ⟨123, true, (184389/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [64, 74, 7, 8, 20, 82, 71], ⟨457, true, (29361/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 82, 87, 13, 29, 9, 92], ⟨67, true, (11219/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [65, 83, 88, 14, 2, 58], ⟨136, false, (263861/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [66, 84, 89, 15, 20, 50, 74], ⟨569, true, (77677/500000)⟩⟩]
def state41 : List Endpoint := [⟨569, true, (77677/500000)⟩, ⟨136, false, (263861/500000)⟩, ⟨67, true, (11219/100000)⟩, ⟨457, true, (29361/200000)⟩, ⟨123, true, (184389/500000)⟩, ⟨258, true, (58771/125000)⟩, ⟨234, true, (184389/500000)⟩, ⟨479, true, (39667/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [64, 74, 8, 90, 88, 3, 19], ⟨567, true, (28163/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [64, 28, 31, 89, 7, 87, 55], ⟨347, true, (173949/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [65, 29, 32, 90, 18, 84, 22], ⟨367, true, (138297/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [60, 74, 34, 33, 24, 76, 3], ⟨579, true, (136051/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [60, 39, 91, 35, 100, 27, 97], ⟨17, true, (123373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [66, 81, 87, 90, 9, 96, 94], ⟨126, true, (211631/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [67, 82, 88, 91, 84, 13, 2], ⟨679, true, (25259/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [67, 60, 27, 92, 13, 11], ⟨236, true, (45761/250000)⟩⟩]
def state42 : List Endpoint := [⟨236, true, (45761/250000)⟩, ⟨679, true, (25259/200000)⟩, ⟨126, true, (211631/500000)⟩, ⟨17, true, (123373/1000000)⟩, ⟨579, true, (136051/1000000)⟩, ⟨367, true, (138297/1000000)⟩, ⟨347, true, (173949/500000)⟩, ⟨567, true, (28163/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨236, true, (45761/250000)⟩, ⟨679, true, (25259/200000)⟩, ⟨126, true, (211631/500000)⟩, ⟨17, true, (123373/1000000)⟩, ⟨579, true, (136051/1000000)⟩, ⟨367, true, (138297/1000000)⟩, ⟨347, true, (173949/500000)⟩, ⟨567, true, (28163/200000)⟩, ⟨136, false, (263861/500000)⟩, ⟨67, true, (11219/100000)⟩, ⟨457, true, (29361/200000)⟩, ⟨123, true, (184389/500000)⟩, ⟨258, true, (58771/125000)⟩, ⟨234, true, (184389/500000)⟩, ⟨278, true, (50899/200000)⟩, ⟨38, true, (122119/1000000)⟩, ⟨25, true, (19159/62500)⟩, ⟨147, true, (1987/12500)⟩, ⟨27, true, (3767/31250)⟩, ⟨149, true, (157801/1000000)⟩, ⟨179, true, (23099/200000)⟩, ⟨359, true, (272913/1000000)⟩, ⟨145, false, (294603/1000000)⟩, ⟨146, true, (196861/1000000)⟩, ⟨134, true, (705397/1000000)⟩, ⟨156, true, (260551/1000000)⟩, ⟨269, false, (144199/200000)⟩, ⟨126, false, (348183/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨358, false, (414471/1000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨258, false, (10211435439/12500000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨39, false, (822781543/1000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 21, 33, 36, 40, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [30, 17, 49, 6, 13, 11], ⟨237, true, (24189/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [30, 42, 49, 52, 0, 58, 15], ⟨267, true, (151789/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [10, 42, 7, 51, 13, 4], ⟨127, true, (6979/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [11, 43, 8, 52, 27, 26], ⟨147, true, (39751/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 44, 9, 53, 56, 29], ⟨157, true, (149103/1000000)⟩⟩, ⟨.polynomial 37, [14, 44], ⟨58, true, (17801/25000)⟩⟩, ⟨.polynomial 0, [70, 69, 16], ⟨45, true, (66561/200000)⟩⟩, ⟨.polynomial 60, [10, 16, 47], ⟨16, true, (328563/1000000)⟩⟩]
def state43 : List Endpoint := [⟨16, true, (328563/1000000)⟩, ⟨45, true, (66561/200000)⟩, ⟨58, true, (17801/25000)⟩, ⟨157, true, (149103/1000000)⟩, ⟨147, true, (39751/250000)⟩, ⟨127, true, (6979/50000)⟩, ⟨267, true, (151789/1000000)⟩, ⟨237, true, (24189/125000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 41, [8, 67, 62], ⟨234, true, (92261/250000)⟩⟩, ⟨.polynomial 42, [66, 65, 13], ⟨259, true, (322051/1000000)⟩⟩, ⟨.polynomial 43, [59, 15, 50], ⟨136, true, (324297/1000000)⟩⟩, ⟨.polynomial 46, [18, 52, 50], ⟨578, true, (65363/200000)⟩⟩, ⟨.polynomial 2, [78, 6, 28, 27, 50], ⟨28, true, (60129/500000)⟩⟩, ⟨.polynomial 49, [4, 2, 24, 67, 43], ⟨236, true, (183257/1000000)⟩⟩, ⟨.polynomial 63, [25, 64, 75, 66, 49], ⟨138, true, (42397/200000)⟩⟩, ⟨.polynomial 15, [2, 65, 9, 76, 47], ⟨38, true, (30533/250000)⟩⟩]
def state44 : List Endpoint := [⟨38, true, (30533/250000)⟩, ⟨138, true, (42397/200000)⟩, ⟨236, true, (183257/1000000)⟩, ⟨28, true, (60129/500000)⟩, ⟨578, true, (65363/200000)⟩, ⟨136, true, (324297/1000000)⟩, ⟨259, true, (322051/1000000)⟩, ⟨234, true, (92261/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 54, [7, 19, 40, 34, 27, 80, 50], ⟨37, true, (191507/1000000)⟩⟩, ⟨.polynomial 55, [59, 81, 36, 80, 61, 20, 39], ⟨79, true, (59059/500000)⟩⟩, ⟨.polynomial 64, [75, 3, 6, 29, 30, 67, 46], ⟨278, true, (63787/250000)⟩⟩, ⟨.polynomial 24, [74, 39, 65, 66, 43, 23, 47], ⟨479, true, (24801/125000)⟩⟩, ⟨.polynomial 30, [6, 79, 74], ⟨234, true, (369257/1000000)⟩⟩, ⟨.polynomial 34, [0], ⟨123, true, (369257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [59, 69, 4, 5, 15, 77, 66], ⟨457, true, (146807/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 77, 82, 9, 41, 6, 87], ⟨67, true, (56111/500000)⟩⟩]
def state45 : List Endpoint := [⟨67, true, (56111/500000)⟩, ⟨457, true, (146807/1000000)⟩, ⟨123, true, (369257/1000000)⟩, ⟨234, true, (369257/1000000)⟩, ⟨479, true, (24801/125000)⟩, ⟨278, true, (63787/250000)⟩, ⟨79, true, (59059/500000)⟩, ⟨37, true, (191507/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [60, 78, 83, 10, 2, 54], ⟨136, false, (527649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [61, 79, 84, 11, 15, 46, 69], ⟨569, true, (31073/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [59, 21, 23, 83, 5, 81, 50], ⟨347, true, (69599/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [60, 22, 24, 84, 13, 78, 16], ⟨367, true, (5537/40000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [55, 68, 26, 25, 18, 70, 2], ⟨579, true, (13609/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [55, 30, 85, 27, 94, 21, 91], ⟨17, true, (15423/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [61, 75, 81, 84, 8, 90, 88], ⟨126, true, (211763/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [62, 76, 82, 85, 78, 11, 2], ⟨679, true, (1579/12500)⟩⟩]
def state46 : List Endpoint := [⟨679, true, (1579/12500)⟩, ⟨126, true, (211763/500000)⟩, ⟨17, true, (15423/125000)⟩, ⟨579, true, (13609/100000)⟩, ⟨367, true, (5537/40000)⟩, ⟨347, true, (69599/200000)⟩, ⟨569, true, (31073/200000)⟩, ⟨136, false, (527649/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨679, true, (1579/12500)⟩, ⟨126, true, (211763/500000)⟩, ⟨17, true, (15423/125000)⟩, ⟨579, true, (13609/100000)⟩, ⟨367, true, (5537/40000)⟩, ⟨347, true, (69599/200000)⟩, ⟨136, false, (527649/1000000)⟩, ⟨67, true, (56111/500000)⟩, ⟨457, true, (146807/1000000)⟩, ⟨123, true, (369257/1000000)⟩, ⟨234, true, (369257/1000000)⟩, ⟨278, true, (63787/250000)⟩, ⟨38, true, (30533/250000)⟩, ⟨136, true, (324297/1000000)⟩, ⟨147, true, (39751/250000)⟩, ⟨25, true, (19159/62500)⟩, ⟨27, true, (3767/31250)⟩, ⟨149, true, (157801/1000000)⟩, ⟨359, true, (272913/1000000)⟩, ⟨145, false, (294603/1000000)⟩, ⟨146, true, (196861/1000000)⟩, ⟨134, true, (705397/1000000)⟩, ⟨156, true, (260551/1000000)⟩, ⟨269, false, (144199/200000)⟩, ⟨126, false, (348183/500000)⟩, ⟨358, false, (414471/1000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨258, false, (10211435439/12500000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨39, false, (822781543/1000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 16, 21, 28, 48, 50, 51, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [26, 20, 13, 48, 10, 9], ⟨236, true, (5731/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [27, 15, 44, 6, 11, 10], ⟨237, true, (96903/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [27, 38, 44, 47, 0, 53, 13], ⟨267, true, (76001/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 38, 7, 46, 12, 4], ⟨127, true, (13973/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 39, 8, 47, 25, 24], ⟨147, true, (79513/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 40, 9, 48, 51, 27], ⟨157, true, (37281/250000)⟩⟩, ⟨.polynomial 37, [13, 40], ⟨58, true, (89009/125000)⟩⟩, ⟨.polynomial 0, [65, 64, 15], ⟨45, true, (332807/1000000)⟩⟩]
def state47 : List Endpoint := [⟨45, true, (332807/1000000)⟩, ⟨58, true, (89009/125000)⟩, ⟨157, true, (37281/250000)⟩, ⟨147, true, (79513/500000)⟩, ⟨127, true, (13973/100000)⟩, ⟨267, true, (76001/500000)⟩, ⟨237, true, (96903/500000)⟩, ⟨236, true, (5731/31250)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 60, [10, 15, 43], ⟨16, true, (164303/500000)⟩⟩, ⟨.polynomial 41, [8, 62, 57], ⟨234, true, (23087/62500)⟩⟩, ⟨.polynomial 42, [61, 60, 13], ⟨259, true, (32209/100000)⟩⟩, ⟨.polynomial 43, [54, 15, 46], ⟨136, true, (12977/40000)⟩⟩, ⟨.polynomial 2, [72, 5, 27, 24, 45], ⟨28, true, (60133/500000)⟩⟩, ⟨.polynomial 49, [3, 1, 22, 61, 39], ⟨236, true, (367/2000)⟩⟩, ⟨.polynomial 15, [1, 58, 7, 69, 42], ⟨38, true, (61069/500000)⟩⟩, ⟨.polynomial 54, [5, 17, 36, 31, 24, 73, 45], ⟨37, true, (191613/1000000)⟩⟩]
def state48 : List Endpoint := [⟨37, true, (191613/1000000)⟩, ⟨38, true, (61069/500000)⟩, ⟨236, true, (367/2000)⟩, ⟨28, true, (60133/500000)⟩, ⟨136, true, (12977/40000)⟩, ⟨259, true, (32209/100000)⟩, ⟨234, true, (23087/62500)⟩, ⟨16, true, (164303/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 55, [53, 74, 33, 73, 55, 18, 35], ⟨79, true, (59061/500000)⟩⟩, ⟨.polynomial 30, [3, 70, 65], ⟨234, true, (739/2000)⟩⟩, ⟨.polynomial 34, [0], ⟨123, true, (739/2000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [51, 60, 2, 3, 11, 68, 58], ⟨457, true, (18351/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [51, 68, 73, 6, 36, 4, 78], ⟨67, true, (56119/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [52, 69, 74, 7, 2, 47], ⟨136, false, (131903/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [53, 70, 75, 8, 11, 40, 61], ⟨569, true, (155371/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [52, 17, 19, 74, 5, 72, 44], ⟨347, true, (69609/200000)⟩⟩]
def state49 : List Endpoint := [⟨347, true, (69609/200000)⟩, ⟨569, true, (155371/1000000)⟩, ⟨136, false, (131903/250000)⟩, ⟨67, true, (56119/500000)⟩, ⟨457, true, (18351/125000)⟩, ⟨123, true, (739/2000)⟩, ⟨234, true, (739/2000)⟩, ⟨79, true, (59061/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨347, true, (69609/200000)⟩, ⟨569, true, (155371/1000000)⟩, ⟨136, false, (131903/250000)⟩, ⟨67, true, (56119/500000)⟩, ⟨457, true, (18351/125000)⟩, ⟨123, true, (739/2000)⟩, ⟨234, true, (739/2000)⟩, ⟨38, true, (61069/500000)⟩, ⟨236, true, (367/2000)⟩, ⟨136, true, (12977/40000)⟩, ⟨259, true, (32209/100000)⟩, ⟨16, true, (164303/500000)⟩, ⟨157, true, (37281/250000)⟩, ⟨147, true, (79513/500000)⟩, ⟨127, true, (13973/100000)⟩, ⟨267, true, (76001/500000)⟩, ⟨679, true, (1579/12500)⟩, ⟨25, true, (19159/62500)⟩, ⟨145, false, (294603/1000000)⟩, ⟨146, true, (196861/1000000)⟩, ⟨134, true, (705397/1000000)⟩, ⟨156, true, (260551/1000000)⟩, ⟨269, false, (144199/200000)⟩, ⟨126, false, (348183/500000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨258, false, (10211435439/12500000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 13, 15, 18, 19, 20, 21, 24, 39, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 57, 58, 59, 60, 61, 62, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [27, 12, 14, 43, 8, 37, 9], ⟨367, true, (13849/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [24, 31, 16, 15, 11, 33, 2], ⟨579, true, (13611/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [24, 18, 44, 17, 53, 13, 50], ⟨17, true, (12339/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [28, 37, 40, 43, 8, 49, 47], ⟨126, true, (21183/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [28, 23, 13, 44, 10, 9], ⟨236, true, (183569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [29, 18, 40, 5, 30, 23], ⟨457, false, (318943/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 36, 5, 41, 11, 2], ⟨127, true, (139807/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 37, 6, 42, 45, 28], ⟨157, true, (29827/200000)⟩⟩]
def state50 : List Endpoint := [⟨157, true, (29827/200000)⟩, ⟨127, true, (139807/1000000)⟩, ⟨457, false, (318943/1000000)⟩, ⟨236, true, (183569/1000000)⟩, ⟨126, true, (21183/50000)⟩, ⟨17, true, (12339/100000)⟩, ⟨579, true, (13611/100000)⟩, ⟨367, true, (13849/100000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 37, [11, 37], ⟨58, true, (89011/125000)⟩⟩, ⟨.polynomial 0, [59, 58, 13], ⟨45, true, (41601/125000)⟩⟩, ⟨.polynomial 60, [7, 13, 40], ⟨16, true, (82157/250000)⟩⟩, ⟨.polynomial 41, [6, 56, 51], ⟨234, true, (369569/1000000)⟩⟩, ⟨.polynomial 42, [55, 54, 10], ⟨259, true, (32211/100000)⟩⟩, ⟨.polynomial 43, [48, 12, 43], ⟨136, true, (32449/100000)⟩⟩, ⟨.polynomial 2, [66, 5, 31, 21, 42], ⟨28, true, (12027/100000)⟩⟩, ⟨.polynomial 49, [3, 1, 20, 55, 39], ⟨236, true, (22953/125000)⟩⟩]
def state51 : List Endpoint := [⟨236, true, (22953/125000)⟩, ⟨28, true, (12027/100000)⟩, ⟨136, true, (32449/100000)⟩, ⟨259, true, (32211/100000)⟩, ⟨234, true, (369569/1000000)⟩, ⟨16, true, (82157/250000)⟩, ⟨45, true, (41601/125000)⟩, ⟨58, true, (89011/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨236, true, (22953/125000)⟩, ⟨28, true, (12027/100000)⟩, ⟨136, true, (32449/100000)⟩, ⟨259, true, (32211/100000)⟩, ⟨16, true, (82157/250000)⟩, ⟨45, true, (41601/125000)⟩, ⟨58, true, (89011/125000)⟩, ⟨157, true, (29827/200000)⟩, ⟨127, true, (139807/1000000)⟩, ⟨457, false, (318943/1000000)⟩, ⟨25, true, (19159/62500)⟩, ⟨146, true, (196861/1000000)⟩, ⟨134, true, (705397/1000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨258, false, (10211435439/12500000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 33, 35, 36, 40, 42, 43, 45, 46, 47, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 61, 63, 64, 65, 66, 67, 68] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 19, [10, 20, 6, 29, 1, 21, 14], ⟨46, true, (25931/200000)⟩⟩, ⟨.polynomial 65, [6, 17, 33, 21, 34, 19, 10], ⟨68, true, (75639/500000)⟩⟩, ⟨.polynomial 28, [1, 0, 22], ⟨48, true, (373933/1000000)⟩⟩, ⟨.polynomial 30, [3, 32, 28], ⟨234, true, (46203/125000)⟩⟩, ⟨.polynomial 34, [0], ⟨123, true, (46203/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [20, 12, 13, 33, 1, 31, 17], ⟨347, true, (34807/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [19, 17, 8, 31, 2, 1], ⟨236, true, (183659/1000000)⟩⟩]
def state52 : List Endpoint := [⟨236, true, (183659/1000000)⟩, ⟨347, true, (34807/100000)⟩, ⟨123, true, (46203/125000)⟩, ⟨234, true, (46203/125000)⟩, ⟨48, true, (373933/1000000)⟩, ⟨68, true, (75639/500000)⟩, ⟨46, true, (25931/200000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-373933/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-89011/125000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-46203/125000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-32211/100000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor10 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor11 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-705397/1000000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-183659/1000000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-82157/250000),[])]
def factor15 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-34807/100000),[])]
def factor17 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-75639/500000),[])]
def factor20 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5]),(-1,[3])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (373933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((373933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (89011/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((89011/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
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
  · have he := hb (⟨234, true, (46203/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((46203/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (32211/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((32211/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (705397/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((705397/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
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
  · have he := hb (⟨236, true, (183659/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((183659/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (82157/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((82157/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (34807/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((34807/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (75639/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((75639/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation33.terms (by simpa [CoordinateRelation33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((34539/250000),(93703/200000)), ((32127/250000),(86433/250000)), ((299247/500000),(801379/1000000)), ((299247/500000),(801379/1000000)), ((299247/500000),(801379/1000000)), ((299247/500000),(215461/250000)), ((688377/1000000),(207231/250000)), ((73253/250000),(540293/1000000)), ((221227/1000000),(535301/1000000)), ((332137/1000000),(2086/3125)), ((874377/1000000),1), ((34539/250000),(48773/125000)), ((32127/250000),(482821/1000000)), ((193843/250000),1)]

def box0 : Box := [((125297/1000000),(244749/500000)), ((125477/1000000),(208921/500000)), ((585529/1000000),(433851/500000)), ((585529/1000000),(821641/1000000)), ((585529/1000000),(821641/1000000)), ((585529/1000000),(866467/1000000)), ((134857/200000),(854399/1000000)), ((115471/500000),(116809/200000)), ((218189/1000000),(8849/15625)), ((318233/1000000),(4317/6250)), ((808613/1000000),1), ((62649/500000),(403021/1000000)), ((125477/1000000),(509027/1000000)), ((75827/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(125297/1000000)⟩, ⟨1,1,true,(125477/1000000)⟩, ⟨2,11,false,(111927/250000)⟩, ⟨3,10,true,(808613/1000000)⟩, ⟨3,11,false,(403021/1000000)⟩, ⟨4,12,true,(125477/1000000)⟩, ⟨5,11,true,(62649/500000)⟩, ⟨6,1,false,(208921/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpmppmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125297/1000000),(244749/500000)), ((125477/1000000),(208921/500000)), ((585529/1000000),(812457/1000000)), ((295691/500000),(821641/1000000)), ((585529/1000000),(163379/200000)), ((585529/1000000),(432747/500000)), ((134857/200000),(854399/1000000)), ((115471/500000),(116809/200000)), ((218189/1000000),(8849/15625)), ((318233/1000000),(4317/6250)), ((864529/1000000),1), ((62649/500000),(403021/1000000)), ((125477/1000000),(499531/1000000)), ((381519/500000),1)]
def cutGroup1 : List Cut := [⟨7,12,false,(499531/1000000)⟩, ⟨8,2,false,(433223/500000)⟩, ⟨9,2,false,(812457/1000000)⟩, ⟨9,10,true,(864529/1000000)⟩, ⟨10,4,false,(163379/200000)⟩, ⟨11,3,true,(295691/500000)⟩, ⟨12,5,false,(432747/500000)⟩, ⟨12,13,true,(381519/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125297/1000000),(15027/31250)), ((125477/1000000),(208921/500000)), ((585529/1000000),(812457/1000000)), ((295691/500000),(821641/1000000)), ((585529/1000000),(163379/200000)), ((585529/1000000),(432747/500000)), ((134857/200000),(168083/200000)), ((11063/40000),(116809/200000)), ((218189/1000000),(546489/1000000)), ((319991/1000000),(136353/200000)), ((864529/1000000),1), ((62649/500000),(403021/1000000)), ((125477/1000000),(499531/1000000)), ((381519/500000),1)]
def cutGroup2 : List Cut := [⟨13,7,true,(133671/500000)⟩, ⟨14,0,false,(15027/31250)⟩, ⟨15,6,false,(168083/200000)⟩, ⟨16,8,false,(546489/1000000)⟩, ⟨17,7,true,(276383/1000000)⟩, ⟨18,9,false,(136353/200000)⟩, ⟨19,7,true,(11063/40000)⟩, ⟨20,9,true,(319991/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((1083/8000),(15027/31250)), ((125477/1000000),(208921/500000)), ((585529/1000000),(812457/1000000)), ((295691/500000),(821641/1000000)), ((585529/1000000),(812457/1000000)), ((295691/500000),(6917/8000)), ((678529/1000000),(168083/200000)), ((11063/40000),(565363/1000000)), ((218477/1000000),(546489/1000000)), ((319991/1000000),(136353/200000)), ((864529/1000000),1), ((1083/8000),(403021/1000000)), ((125477/1000000),(499531/1000000)), ((381519/500000),1)]
def cutGroup3 : List Cut := [⟨21,7,false,(565363/1000000)⟩, ⟨22,8,true,(218477/1000000)⟩, ⟨23,6,true,(678529/1000000)⟩, ⟨24,5,true,(295691/500000)⟩, ⟨25,4,false,(812457/1000000)⟩, ⟨26,0,true,(1083/8000)⟩, ⟨27,11,true,(1083/8000)⟩, ⟨28,5,false,(6917/8000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((6789/50000),(15027/31250)), ((127599/1000000),(416107/1000000)), ((295691/500000),(812457/1000000)), ((295691/500000),(812457/1000000)), ((295691/500000),(812457/1000000)), ((295691/500000),(6917/8000)), ((678529/1000000),(168083/200000)), ((11063/40000),(565363/1000000)), ((218477/1000000),(546489/1000000)), ((319991/1000000),(136353/200000)), ((864529/1000000),1), ((1083/8000),(403021/1000000)), ((15941/125000),(499531/1000000)), ((381519/500000),1)]
def cutGroup4 : List Cut := [⟨29,12,true,(15941/125000)⟩, ⟨30,1,true,(15941/125000)⟩, ⟨31,3,false,(812457/1000000)⟩, ⟨31,4,true,(295691/500000)⟩, ⟨32,1,false,(416107/1000000)⟩, ⟨33,2,true,(295691/500000)⟩, ⟨0,0,true,(6789/50000)⟩, ⟨1,1,true,(127599/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((6789/50000),(15027/31250)), ((127599/1000000),(44689/125000)), ((295691/500000),(804931/1000000)), ((295691/500000),(812457/1000000)), ((295691/500000),(810561/1000000)), ((295691/500000),(6917/8000)), ((678529/1000000),(168083/200000)), ((11063/40000),(565363/1000000)), ((218477/1000000),(546489/1000000)), ((319991/1000000),(136353/200000)), ((435191/500000),1), ((67897/500000),(393029/1000000)), ((127599/1000000),(490347/1000000)), ((381519/500000),1)]
def cutGroup5 : List Cut := [⟨3,11,false,(393029/1000000)⟩, ⟨4,12,true,(127599/1000000)⟩, ⟨5,11,true,(67897/500000)⟩, ⟨6,1,false,(44689/125000)⟩, ⟨7,12,false,(490347/1000000)⟩, ⟨9,2,false,(804931/1000000)⟩, ⟨9,10,true,(435191/500000)⟩, ⟨10,4,false,(810561/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((6789/50000),(472799/1000000)), ((127599/1000000),(44689/125000)), ((295691/500000),(804931/1000000)), ((595377/1000000),(812457/1000000)), ((295691/500000),(810561/1000000)), ((295691/500000),(863829/1000000)), ((678529/1000000),(833963/1000000)), ((288743/1000000),(565363/1000000)), ((218477/1000000),(108041/200000)), ((319991/1000000),(674123/1000000)), ((435191/500000),1), ((67897/500000),(393029/1000000)), ((127599/1000000),(490347/1000000)), ((385221/500000),1)]
def cutGroup6 : List Cut := [⟨11,3,true,(595377/1000000)⟩, ⟨12,5,false,(863829/1000000)⟩, ⟨12,13,true,(385221/500000)⟩, ⟨14,0,false,(472799/1000000)⟩, ⟨15,6,false,(833963/1000000)⟩, ⟨16,8,false,(108041/200000)⟩, ⟨17,7,true,(288743/1000000)⟩, ⟨18,9,false,(674123/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((137303/1000000),(472799/1000000)), ((127599/1000000),(44689/125000)), ((295691/500000),(804931/1000000)), ((595377/1000000),(812457/1000000)), ((295691/500000),(804931/1000000)), ((595377/1000000),(863829/1000000)), ((342191/500000),(833963/1000000)), ((288743/1000000),(551227/1000000)), ((220599/1000000),(108041/200000)), ((329191/1000000),(674123/1000000)), ((435191/500000),1), ((137303/1000000),(393029/1000000)), ((127599/1000000),(490347/1000000)), ((385221/500000),1)]
def cutGroup7 : List Cut := [⟨20,9,true,(329191/1000000)⟩, ⟨21,7,false,(551227/1000000)⟩, ⟨22,8,true,(220599/1000000)⟩, ⟨23,6,true,(342191/500000)⟩, ⟨24,5,true,(595377/1000000)⟩, ⟨25,4,false,(804931/1000000)⟩, ⟨26,0,true,(137303/1000000)⟩, ⟨27,11,true,(137303/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((68713/500000),(472799/1000000)), ((128227/1000000),(44689/125000)), ((595377/1000000),(804931/1000000)), ((595377/1000000),(804931/1000000)), ((595377/1000000),(804931/1000000)), ((595377/1000000),(862697/1000000)), ((342191/500000),(833963/1000000)), ((288743/1000000),(551227/1000000)), ((220599/1000000),(108041/200000)), ((329191/1000000),(674123/1000000)), ((435191/500000),1), ((137303/1000000),(393029/1000000)), ((64103/500000),(490347/1000000)), ((385221/500000),1)]
def cutGroup8 : List Cut := [⟨28,5,false,(862697/1000000)⟩, ⟨29,12,true,(64103/500000)⟩, ⟨30,1,true,(64103/500000)⟩, ⟨31,3,false,(804931/1000000)⟩, ⟨31,4,true,(595377/1000000)⟩, ⟨33,2,true,(595377/1000000)⟩, ⟨0,0,true,(68713/500000)⟩, ⟨1,1,true,(128227/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((68713/500000),(472799/1000000)), ((128227/1000000),(86433/250000)), ((595377/1000000),(801379/1000000)), ((299247/500000),(804931/1000000)), ((595377/1000000),(804931/1000000)), ((595377/1000000),(862697/1000000)), ((342191/500000),(833963/1000000)), ((288743/1000000),(551227/1000000)), ((220599/1000000),(108041/200000)), ((329191/1000000),(674123/1000000)), ((874377/1000000),1), ((13743/100000),(48773/125000)), ((128227/1000000),(482821/1000000)), ((385221/500000),1)]
def cutGroup9 : List Cut := [⟨3,11,false,(48773/125000)⟩, ⟨4,12,true,(128227/1000000)⟩, ⟨5,11,true,(13743/100000)⟩, ⟨6,1,false,(86433/250000)⟩, ⟨7,12,false,(482821/1000000)⟩, ⟨9,2,false,(801379/1000000)⟩, ⟨9,10,true,(874377/1000000)⟩, ⟨11,3,true,(299247/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((68713/500000),(93703/200000)), ((128227/1000000),(86433/250000)), ((595377/1000000),(801379/1000000)), ((299247/500000),(804931/1000000)), ((595377/1000000),(804931/1000000)), ((595377/1000000),(86257/100000)), ((342191/500000),(207231/250000)), ((73253/250000),(551227/1000000)), ((220599/1000000),(535301/1000000)), ((332137/1000000),(2086/3125)), ((874377/1000000),1), ((13743/100000),(48773/125000)), ((128227/1000000),(482821/1000000)), ((193843/250000),1)]
def cutGroup10 : List Cut := [⟨12,5,false,(86257/100000)⟩, ⟨12,13,true,(193843/250000)⟩, ⟨14,0,false,(93703/200000)⟩, ⟨15,6,false,(207231/250000)⟩, ⟨16,8,false,(535301/1000000)⟩, ⟨17,7,true,(73253/250000)⟩, ⟨18,9,false,(2086/3125)⟩, ⟨20,9,true,(332137/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((34539/250000),(93703/200000)), ((128227/1000000),(86433/250000)), ((595377/1000000),(801379/1000000)), ((299247/500000),(804931/1000000)), ((595377/1000000),(801379/1000000)), ((299247/500000),(215461/250000)), ((688377/1000000),(207231/250000)), ((73253/250000),(540293/1000000)), ((221227/1000000),(535301/1000000)), ((332137/1000000),(2086/3125)), ((874377/1000000),1), ((34539/250000),(48773/125000)), ((128227/1000000),(482821/1000000)), ((193843/250000),1)]
def cutGroup11 : List Cut := [⟨21,7,false,(540293/1000000)⟩, ⟨22,8,true,(221227/1000000)⟩, ⟨23,6,true,(688377/1000000)⟩, ⟨24,5,true,(299247/500000)⟩, ⟨25,4,false,(801379/1000000)⟩, ⟨26,0,true,(34539/250000)⟩, ⟨27,11,true,(34539/250000)⟩, ⟨28,5,false,(215461/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨29,12,true,(32127/250000)⟩, ⟨30,1,true,(32127/250000)⟩, ⟨31,3,false,(801379/1000000)⟩, ⟨31,4,true,(299247/500000)⟩, ⟨33,2,true,(299247/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS hFPR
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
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
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  exact coordinate_bounds p hbox hs hstate52


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-90935265759/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((5642297357/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-176577375351/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((36540629143/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-96462115429/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-153187300707/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-470406379/62500000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((13685637279/250000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-191609111863/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-89006572141/1000000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-63193/1000000))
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
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((2457585413/125000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-60359915707/1000000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-2203942293/100000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-16282710291/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb17 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,0,9) false) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht15 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨578, false, (632652137211/1000000000000)⟩, ⟨136, false, (260978415831/500000000000)⟩, ⟨358, false, (200753/500000)⟩, ⟨135, false, (801379/1000000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨126, false, (168270324987/250000000000)⟩, ⟨258, false, (100820076773/125000000000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨124, false, (42703688189/50000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨16, false, (18746323491/31250000000)⟩, ⟨58, false, (215461/250000)⟩, ⟨48, false, (663223/1000000)⟩, ⟨45, false, (146583617257/250000000000)⟩, ⟨39, false, (94671037619/125000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨35, false, (801379/1000000)⟩, ⟨34, false, (5744259527/7812500000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (143774878503/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (59443094259/500000000000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨349, true, (10770631677/31250000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (43857353869/125000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (102447950271/250000000000)⟩, ⟨249, true, (391791497397/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨245, true, (289122062787/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (30200107203/250000000000)⟩, ⟨35, true, (299247/500000)⟩, ⟨34, true, (103416382743/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (24664139463/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,8) true (632652137211/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((632652137211/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (260978415831/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((260978415831/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (200753/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((200753/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (801379/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((801379/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (82565606029/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((82565606029/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (200753/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((200753/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (168270324987/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((168270324987/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (100820076773/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((100820076773/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (184607158267/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((184607158267/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (217873/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((217873/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (144498384679/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((144498384679/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (42703688189/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((42703688189/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (672871/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((672871/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (539224689109/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((539224689109/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (18746323491/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((18746323491/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (215461/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((215461/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (663223/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((663223/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (146583617257/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((146583617257/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (94671037619/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((94671037619/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (222942354861/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((222942354861/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (801379/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((801379/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (5744259527/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((5744259527/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (143774878503/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-143774878503/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (59443094259/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-59443094259/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (17434393971/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-17434393971/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (299247/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-299247/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (10770631677/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-10770631677/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (43857353869/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-43857353869/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (102447950271/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-102447950271/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (391791497397/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-391791497397/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (299247/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-299247/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (289122062787/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-289122062787/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (30200107203/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-30200107203/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (299247/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-299247/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (103416382743/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-103416382743/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (24664139463/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-24664139463/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,7,8⟩
def clause : Clause := [[(1,[45, 78]), (-1,[47, 58]), (-1,[48, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,7,8⟩
def clause : Clause := [[(-1,[24, 478]), (-1,[47, 248]), (1,[48, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,5,6⟩
def clause : Clause := [[(1,[234, 456]), (-1,[245, 346]), (-1,[246, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(1,[234, 469]), (-1,[246, 349]), (-1,[249, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(1,[135, 169]), (-1,[136, 159]), (-1,[139, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (1,[68, 578]), (-1,[78, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 5 6 7 8
def clause : Clause := [[(1,[567, 248]), (-1,[678, 245]), (-1,[578, 246]), (-1,[568, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 6 0 4 5 7
def clause : Clause := [[(-1,[45, 167]), (1,[457, 16]), (-1,[57, 146]), (-1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 6 2 5 7 9
def clause : Clause := [[(-1,[257, 169]), (1,[579, 126]), (-1,[279, 156]), (-1,[259, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (5,7,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (-1,[(0,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [[(-1,[234, 137]), (-1,[123, 347]), (1,[237, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [[(1,[36, 456]), (-1,[46, 356]), (-1,[56, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 6 8 2 3 5 7
def clause : Clause := [[(-1,[235, 678]), (1,[357, 268]), (-1,[257, 368]), (-1,[237, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 1 2 5 7 8
def clause : Clause := [[(-1,[257, 138]), (-1,[578, 123]), (1,[278, 135]), (-1,[258, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,7,2,3,8) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.1
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.2
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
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
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [67, 65, 33], ⟨45, true, (152443/500000)⟩⟩, ⟨.polynomial 1, [76, 65, 74, 69, 21], ⟨28, true, (24519/200000)⟩⟩, ⟨.polynomial 2, [72, 67, 71, 69, 19], ⟨37, true, (160541/1000000)⟩⟩, ⟨.polynomial 3, [70, 67, 69, 68, 20], ⟨78, true, (15433/100000)⟩⟩, ⟨.polynomial 4, [79, 49, 73, 63, 25], ⟨235, true, (26239/100000)⟩⟩, ⟨.polynomial 5, [75, 45, 74, 48, 10], ⟨36, true, (58611/250000)⟩⟩, ⟨.polynomial 6, [65, 46, 1, 49, 11], ⟨236, true, (125401/1000000)⟩⟩, ⟨.polynomial 7, [51, 47, 50, 48, 12], ⟨136, true, (299377/1000000)⟩⟩]
def state0 : List Endpoint := [⟨136, true, (299377/1000000)⟩, ⟨236, true, (125401/1000000)⟩, ⟨36, true, (58611/250000)⟩, ⟨235, true, (26239/100000)⟩, ⟨78, true, (15433/100000)⟩, ⟨37, true, (160541/1000000)⟩, ⟨28, true, (24519/200000)⟩, ⟨45, true, (152443/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [82, 37, 75, 62, 24], ⟨247, true, (61063/500000)⟩⟩, ⟨.polynomial 9, [66, 52, 64, 54, 22], ⟨456, true, (97983/1000000)⟩⟩, ⟨.polynomial 10, [66, 53, 65, 54, 23], ⟨146, true, (55729/250000)⟩⟩, ⟨.polynomial 11, [66, 53, 64, 54, 24], ⟨469, true, (25403/200000)⟩⟩, ⟨.polynomial 12, [56, 39, 49, 46, 15], ⟨149, true, (35309/250000)⟩⟩, ⟨.polynomial 13, [57, 37, 51, 2, 14], ⟨147, true, (40843/250000)⟩⟩, ⟨.polynomial 14, [55, 38, 52, 42, 15], ⟨157, true, (157871/1000000)⟩⟩, ⟨.polynomial 15, [7, 42, 52, 43, 18], ⟨169, true, (134853/1000000)⟩⟩]
def state1 : List Endpoint := [⟨169, true, (134853/1000000)⟩, ⟨157, true, (157871/1000000)⟩, ⟨147, true, (40843/250000)⟩, ⟨149, true, (35309/250000)⟩, ⟨469, true, (25403/200000)⟩, ⟨146, true, (55729/250000)⟩, ⟨456, true, (97983/1000000)⟩, ⟨247, true, (61063/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [14, 55, 80, 74, 23], ⟨38, true, (30607/250000)⟩⟩, ⟨.polynomial 17, [81, 39, 13, 43, 17], ⟨68, true, (3897/31250)⟩⟩, ⟨.polynomial 18, [40, 75, 43, 73, 44, 9, 28], ⟨567, true, (111061/1000000)⟩⟩, ⟨.polynomial 19, [94, 9, 88, 74, 92, 62, 31], ⟨46, true, (16853/125000)⟩⟩, ⟨.polynomial 20, [93, 49, 70, 87, 18, 53, 35], ⟨247, true, (14509/100000)⟩⟩, ⟨.polynomial 21, [20, 45, 86, 10, 88, 49, 35], ⟨457, true, (31601/250000)⟩⟩, ⟨.polynomial 22, [73, 6, 68, 50, 71, 46, 28], ⟨579, true, (96913/1000000)⟩⟩, ⟨.polynomial 23, [92, 45, 62, 84, 6, 4, 38], ⟨367, true, (22093/200000)⟩⟩]
def state2 : List Endpoint := [⟨367, true, (22093/200000)⟩, ⟨579, true, (96913/1000000)⟩, ⟨457, true, (31601/250000)⟩, ⟨247, true, (14509/100000)⟩, ⟨46, true, (16853/125000)⟩, ⟨567, true, (111061/1000000)⟩, ⟨68, true, (3897/31250)⟩, ⟨38, true, (30607/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [69, 48, 58, 0, 65, 55, 28], ⟨567, true, (30541/250000)⟩⟩, ⟨.polynomial 25, [70, 48, 59, 60, 69, 2, 28], ⟨479, true, (136537/1000000)⟩⟩, ⟨.polynomial 26, [20, 6, 69], ⟨34, true, (115567/250000)⟩⟩, ⟨.polynomial 27, [94, 92, 5], ⟨45, true, (78101/250000)⟩⟩, ⟨.polynomial 28, [95, 91, 14], ⟨14, true, (87343/250000)⟩⟩, ⟨.polynomial 29, [96, 89, 3], ⟨49, true, (322537/1000000)⟩⟩, ⟨.polynomial 30, [23, 85, 73], ⟨234, true, (311401/1000000)⟩⟩, ⟨.polynomial 31, [82, 77, 8], ⟨259, true, (282913/1000000)⟩⟩]
def state3 : List Endpoint := [⟨259, true, (282913/1000000)⟩, ⟨234, true, (311401/1000000)⟩, ⟨49, true, (322537/1000000)⟩, ⟨14, true, (87343/250000)⟩, ⟨45, true, (78101/250000)⟩, ⟨34, true, (115567/250000)⟩, ⟨479, true, (136537/1000000)⟩, ⟨567, true, (30541/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨259, true, (282913/1000000)⟩, ⟨234, true, (311401/1000000)⟩, ⟨49, true, (322537/1000000)⟩, ⟨14, true, (87343/250000)⟩, ⟨45, true, (78101/250000)⟩, ⟨34, true, (115567/250000)⟩, ⟨567, true, (30541/250000)⟩, ⟨247, true, (14509/100000)⟩, ⟨46, true, (16853/125000)⟩, ⟨68, true, (3897/31250)⟩, ⟨157, true, (157871/1000000)⟩, ⟨147, true, (40843/250000)⟩, ⟨149, true, (35309/250000)⟩, ⟨469, true, (25403/200000)⟩, ⟨146, true, (55729/250000)⟩, ⟨456, true, (97983/1000000)⟩, ⟨136, true, (299377/1000000)⟩, ⟨37, true, (160541/1000000)⟩, ⟨358, false, (200753/500000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨124, false, (42703688189/50000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨16, false, (18746323491/31250000000)⟩, ⟨48, false, (663223/1000000)⟩, ⟨45, false, (146583617257/250000000000)⟩, ⟨39, false, (94671037619/125000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨35, false, (801379/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (102447950271/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨245, true, (289122062787/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 11, 12, 14, 17, 18, 19, 20, 21, 22, 24, 29, 34, 36, 37, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 56, 58, 59, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 78, 79, 80, 83, 84, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 99, 101, 103, 104, 105, 107] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [47, 45, 15], ⟨345, true, (283983/1000000)⟩⟩, ⟨.polynomial 33, [7, 36, 34], ⟨578, true, (77041/250000)⟩⟩, ⟨.polynomial 34, [0, 20], ⟨357, true, (11701/62500)⟩⟩, ⟨.polynomial 35, [4], ⟨123, true, (311401/1000000)⟩⟩, ⟨.polynomial 36, [52], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 37, [4], ⟨135, false, (716017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [38, 3, 69, 23, 66, 48, 42], ⟨179, true, (22917/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [37, 47, 65, 24, 11, 6, 45], ⟨457, true, (4481/31250)⟩⟩]
def state4 : List Endpoint := [⟨457, true, (4481/31250)⟩, ⟨179, true, (22917/200000)⟩, ⟨135, false, (716017/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (311401/1000000)⟩, ⟨357, true, (11701/62500)⟩, ⟨578, true, (77041/250000)⟩, ⟨345, true, (283983/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,3, false⟩, [37, 0, 71, 72, 13, 73], ⟨37, true, (673/4000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [37, 46, 18, 17, 78, 10, 66], ⟨236, true, (26813/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [37, 44, 69, 71, 12, 22, 23], ⟨479, true, (159531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 58, 65, 1, 77, 2, 75], ⟨67, true, (52989/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [38, 59, 66, 2, 8, 31], ⟨136, false, (121787/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [39, 60, 67, 3, 69, 12], ⟨456, true, (98843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [40, 61, 68, 4, 67, 60, 53], ⟨156, true, (36013/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [39, 26, 66, 22, 15, 53, 51], ⟨579, true, (129327/1000000)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (129327/1000000)⟩, ⟨156, true, (36013/125000)⟩, ⟨456, true, (98843/1000000)⟩, ⟨136, false, (121787/250000)⟩, ⟨67, true, (52989/500000)⟩, ⟨479, true, (159531/1000000)⟩, ⟨236, true, (26813/200000)⟩, ⟨37, true, (673/4000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [39, 53, 66, 70, 84, 20, 78], ⟨56, true, (87787/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [39, 6, 66, 24, 84, 20, 77], ⟨17, true, (60179/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [39, 28, 69, 70, 19, 17, 66], ⟨347, true, (341483/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [40, 29, 70, 71, 9, 64, 35], ⟨367, true, (127771/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [41, 30, 71, 72, 74, 6, 34], ⟨467, true, (110097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [41, 7, 66, 68, 17, 76, 74], ⟨126, true, (400689/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [42, 8, 67, 69, 41, 61], ⟨146, false, (12587/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [42, 37, 39, 70, 24, 19], ⟨236, true, (147987/1000000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (147987/1000000)⟩, ⟨146, false, (12587/31250)⟩, ⟨126, true, (400689/1000000)⟩, ⟨467, true, (110097/1000000)⟩, ⟨367, true, (127771/1000000)⟩, ⟨347, true, (341483/1000000)⟩, ⟨17, true, (60179/500000)⟩, ⟨56, true, (87787/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨236, true, (147987/1000000)⟩, ⟨146, false, (12587/31250)⟩, ⟨126, true, (400689/1000000)⟩, ⟨467, true, (110097/1000000)⟩, ⟨367, true, (127771/1000000)⟩, ⟨347, true, (341483/1000000)⟩, ⟨17, true, (60179/500000)⟩, ⟨56, true, (87787/250000)⟩, ⟨579, true, (129327/1000000)⟩, ⟨156, true, (36013/125000)⟩, ⟨456, true, (98843/1000000)⟩, ⟨136, false, (121787/250000)⟩, ⟨67, true, (52989/500000)⟩, ⟨179, true, (22917/200000)⟩, ⟨135, false, (716017/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (311401/1000000)⟩, ⟨357, true, (11701/62500)⟩, ⟨345, true, (283983/1000000)⟩, ⟨46, true, (16853/125000)⟩, ⟨157, true, (157871/1000000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨124, false, (42703688189/50000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨35, false, (801379/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (102447950271/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨245, true, (289122062787/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21, 23, 32, 34, 43, 44, 45, 46, 47, 48, 49, 50, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 73, 76, 77, 78, 79, 80, 81, 84, 87, 88, 89, 91, 92, 93] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 20, 40, 17, 58, 57, 56], ⟨27, true, (58579/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [12, 33, 5, 41, 17, 3], ⟨127, true, (135943/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [13, 34, 6, 42, 16, 44], ⟨357, false, (212439/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [14, 35, 7, 43, 21, 40, 13], ⟨457, true, (15399/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 36, 8, 44, 47, 13], ⟨157, true, (169257/1000000)⟩⟩, ⟨.polynomial 38, [17, 36], ⟨58, true, (176457/250000)⟩⟩, ⟨.polynomial 39, [9, 38], ⟨134, true, (709947/1000000)⟩⟩, ⟨.polynomial 40, [6, 60, 53], ⟨25, true, (151579/500000)⟩⟩]
def state7 : List Endpoint := [⟨25, true, (151579/500000)⟩, ⟨134, true, (709947/1000000)⟩, ⟨58, true, (176457/250000)⟩, ⟨157, true, (169257/1000000)⟩, ⟨457, true, (15399/100000)⟩, ⟨357, false, (212439/500000)⟩, ⟨127, true, (135943/1000000)⟩, ⟨27, true, (58579/500000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 0, [62, 61, 4], ⟨45, true, (33999/100000)⟩⟩, ⟨.polynomial 41, [9, 57, 53], ⟨234, true, (333987/1000000)⟩⟩, ⟨.polynomial 42, [56, 55, 18], ⟨259, true, (315327/1000000)⟩⟩, ⟨.polynomial 43, [55, 53, 21], ⟨345, true, (284843/1000000)⟩⟩, ⟨.polynomial 44, [52, 16, 44], ⟨136, true, (313771/1000000)⟩⟩, ⟨.polynomial 45, [53, 51, 26], ⟨139, true, (60117/200000)⟩⟩, ⟨.polynomial 46, [4, 57, 30, 2, 35], ⟨235, true, (349527/1000000)⟩⟩, ⟨.polynomial 47, [5, 55, 31, 20, 36], ⟨237, true, (166411/1000000)⟩⟩]
def state8 : List Endpoint := [⟨237, true, (166411/1000000)⟩, ⟨235, true, (349527/1000000)⟩, ⟨139, true, (60117/200000)⟩, ⟨136, true, (313771/1000000)⟩, ⟨345, true, (284843/1000000)⟩, ⟨259, true, (315327/1000000)⟩, ⟨234, true, (333987/1000000)⟩, ⟨45, true, (33999/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 10, [65, 60, 64, 9, 44], ⟨146, true, (112833/500000)⟩⟩, ⟨.polynomial 48, [5, 51, 60, 53, 32], ⟨359, true, (53693/200000)⟩⟩, ⟨.polynomial 12, [11, 52, 4, 55, 32], ⟨149, true, (165401/1000000)⟩⟩, ⟨.polynomial 13, [12, 51, 59, 2, 30], ⟨147, true, (35723/200000)⟩⟩, ⟨.polynomial 49, [39, 62, 27, 64, 49], ⟨456, true, (101361/1000000)⟩⟩, ⟨.polynomial 50, [69, 8, 23, 65, 22], ⟨236, true, (164963/1000000)⟩⟩, ⟨.polynomial 51, [12, 28, 15, 21, 38, 76, 48], ⟨37, true, (178361/1000000)⟩⟩, ⟨.polynomial 52, [73, 63, 19, 39, 69, 16, 37], ⟨247, true, (39347/200000)⟩⟩]
def state9 : List Endpoint := [⟨247, true, (39347/200000)⟩, ⟨37, true, (178361/1000000)⟩, ⟨236, true, (164963/1000000)⟩, ⟨456, true, (101361/1000000)⟩, ⟨147, true, (35723/200000)⟩, ⟨149, true, (165401/1000000)⟩, ⟨359, true, (53693/200000)⟩, ⟨146, true, (112833/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [58, 68, 5, 66, 60, 11, 39], ⟨369, true, (34779/200000)⟩⟩, ⟨.polynomial 19, [83, 4, 80, 73, 17, 69, 52], ⟨46, true, (13863/100000)⟩⟩, ⟨.polynomial 54, [60, 70, 12, 5, 8, 9, 40], ⟨469, true, (69621/500000)⟩⟩, ⟨.polynomial 24, [15, 59, 64, 31, 70, 30, 48], ⟨567, true, (13887/100000)⟩⟩, ⟨.polynomial 55, [13, 59, 74, 67, 12, 61, 25], ⟨268, true, (16661/125000)⟩⟩, ⟨.polynomial 25, [17, 42, 66, 67, 22, 37, 43], ⟨479, true, (196459/1000000)⟩⟩, ⟨.polynomial 28, [84, 36, 10], ⟨14, true, (391973/1000000)⟩⟩, ⟨.polynomial 30, [9, 79, 75], ⟨234, true, (350963/1000000)⟩⟩]
def state10 : List Endpoint := [⟨234, true, (350963/1000000)⟩, ⟨14, true, (391973/1000000)⟩, ⟨479, true, (196459/1000000)⟩, ⟨268, true, (16661/125000)⟩, ⟨567, true, (13887/100000)⟩, ⟨469, true, (69621/500000)⟩, ⟨46, true, (13863/100000)⟩, ⟨369, true, (34779/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [8, 77, 2], ⟨249, true, (243097/500000)⟩⟩, ⟨.polynomial 32, [77, 75, 12], ⟨345, true, (287361/1000000)⟩⟩, ⟨.polynomial 57, [78, 9, 7], ⟨349, true, (406137/1000000)⟩⟩, ⟨.polynomial 33, [7, 68, 66], ⟨578, true, (32487/100000)⟩⟩, ⟨.polynomial 58, [41, 58], ⟨357, true, (103729/500000)⟩⟩, ⟨.polynomial 35, [5], ⟨123, true, (350963/1000000)⟩⟩, ⟨.polynomial 36, [31], ⟨145, false, (290053/1000000)⟩⟩, ⟨.polynomial 37, [5], ⟨135, false, (712639/1000000)⟩⟩]
def state11 : List Endpoint := [⟨135, false, (712639/1000000)⟩, ⟨145, false, (290053/1000000)⟩, ⟨123, true, (350963/1000000)⟩, ⟨357, true, (103729/500000)⟩, ⟨578, true, (32487/100000)⟩, ⟨349, true, (406137/1000000)⟩, ⟨345, true, (287361/1000000)⟩, ⟨249, true, (243097/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 3, 93, 17, 92, 26, 74], ⟨179, true, (11709/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [69, 85, 89, 19, 40, 18, 95], ⟨67, true, (6993/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [70, 86, 90, 20, 4, 63], ⟨136, false, (120081/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [71, 87, 91, 21, 10, 8], ⟨469, true, (1539/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [72, 88, 92, 22, 33, 26, 80], ⟨569, true, (161607/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [70, 80, 16, 93, 37, 36, 39], ⟨56, true, (376441/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [71, 81, 17, 94, 92, 42, 10], ⟨567, true, (36093/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [71, 17, 92, 23, 103, 16, 99], ⟨17, true, (15613/125000)⟩⟩]
def state12 : List Endpoint := [⟨17, true, (15613/125000)⟩, ⟨567, true, (36093/250000)⟩, ⟨56, true, (376441/1000000)⟩, ⟨569, true, (161607/1000000)⟩, ⟨469, true, (1539/10000)⟩, ⟨136, false, (120081/250000)⟩, ⟨67, true, (6993/62500)⟩, ⟨179, true, (11709/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨17, true, (15613/125000)⟩, ⟨567, true, (36093/250000)⟩, ⟨56, true, (376441/1000000)⟩, ⟨569, true, (161607/1000000)⟩, ⟨469, true, (1539/10000)⟩, ⟨136, false, (120081/250000)⟩, ⟨67, true, (6993/62500)⟩, ⟨179, true, (11709/100000)⟩, ⟨135, false, (712639/1000000)⟩, ⟨145, false, (290053/1000000)⟩, ⟨123, true, (350963/1000000)⟩, ⟨357, true, (103729/500000)⟩, ⟨349, true, (406137/1000000)⟩, ⟨345, true, (287361/1000000)⟩, ⟨234, true, (350963/1000000)⟩, ⟨46, true, (13863/100000)⟩, ⟨369, true, (34779/200000)⟩, ⟨247, true, (39347/200000)⟩, ⟨236, true, (164963/1000000)⟩, ⟨456, true, (101361/1000000)⟩, ⟨149, true, (165401/1000000)⟩, ⟨359, true, (53693/200000)⟩, ⟨146, true, (112833/500000)⟩, ⟨136, true, (313771/1000000)⟩, ⟨25, true, (151579/500000)⟩, ⟨134, true, (709947/1000000)⟩, ⟨157, true, (169257/1000000)⟩, ⟨127, true, (135943/1000000)⟩, ⟨156, true, (36013/125000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨124, false, (42703688189/50000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨35, false, (801379/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (102447950271/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨245, true, (289122062787/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 22, 23, 24, 26, 27, 29, 30, 31, 35, 40, 41, 43, 46, 57, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [31, 26, 27, 54, 14, 13, 25], ⟨347, true, (355161/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [32, 27, 28, 55, 19, 51, 24], ⟨367, true, (137299/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [33, 28, 29, 56, 58, 21, 24], ⟨467, true, (111247/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [33, 22, 53, 55, 13, 60, 58], ⟨126, true, (105481/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [33, 26, 27, 56, 18, 14], ⟨236, true, (86453/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 31, 53, 16, 70, 29, 69], ⟨27, true, (4817/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 46, 4, 54, 16, 2], ⟨127, true, (29929/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 47, 5, 55, 15, 57], ⟨357, false, (26167/62500)⟩⟩]
def state13 : List Endpoint := [⟨357, false, (26167/62500)⟩, ⟨127, true, (29929/200000)⟩, ⟨27, true, (4817/40000)⟩, ⟨236, true, (86453/500000)⟩, ⟨126, true, (105481/250000)⟩, ⟨467, true, (111247/1000000)⟩, ⟨367, true, (137299/1000000)⟩, ⟨347, true, (355161/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [13, 48, 6, 56, 21, 53, 27], ⟨457, true, (39559/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [14, 49, 7, 57, 21, 29, 13], ⟨479, true, (8241/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 50, 8, 58, 61, 38], ⟨157, true, (85831/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 51, 9, 59, 32, 53, 14], ⟨579, true, (140257/1000000)⟩⟩, ⟨.polynomial 38, [18, 51], ⟨58, true, (355869/500000)⟩⟩, ⟨.polynomial 39, [10, 53], ⟨134, true, (711097/1000000)⟩⟩, ⟨.polynomial 40, [8, 75, 68], ⟨25, true, (12257/40000)⟩⟩, ⟨.polynomial 0, [77, 76, 6], ⟨45, true, (86059/250000)⟩⟩]
def state14 : List Endpoint := [⟨45, true, (86059/250000)⟩, ⟨25, true, (12257/40000)⟩, ⟨134, true, (711097/1000000)⟩, ⟨58, true, (355869/500000)⟩, ⟨579, true, (140257/1000000)⟩, ⟨157, true, (85831/500000)⟩, ⟨479, true, (8241/40000)⟩, ⟨457, true, (39559/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [11, 72, 68], ⟨234, true, (179453/500000)⟩⟩, ⟨.polynomial 59, [34, 70, 7], ⟨249, true, (6197/12500)⟩⟩, ⟨.polynomial 60, [72, 11, 7], ⟨125, true, (414307/1000000)⟩⟩, ⟨.polynomial 42, [73, 72, 7], ⟨259, true, (326257/1000000)⟩⟩, ⟨.polynomial 61, [72, 36, 24], ⟨349, true, (84159/200000)⟩⟩, ⟨.polynomial 44, [69, 19, 61], ⟨136, true, (323299/1000000)⟩⟩, ⟨.polynomial 45, [70, 68, 29], ⟨139, true, (30309/100000)⟩⟩, ⟨.polynomial 62, [24, 64, 62], ⟨578, true, (82593/250000)⟩⟩]
def state15 : List Endpoint := [⟨578, true, (82593/250000)⟩, ⟨139, true, (30309/100000)⟩, ⟨136, true, (323299/1000000)⟩, ⟨349, true, (84159/200000)⟩, ⟨259, true, (326257/1000000)⟩, ⟨125, true, (414307/1000000)⟩, ⟨249, true, (6197/12500)⟩, ⟨234, true, (179453/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 46, [7, 75, 34, 37, 53], ⟨235, true, (382309/1000000)⟩⟩, ⟨.polynomial 63, [8, 3, 35, 77, 54], ⟨236, true, (180067/1000000)⟩⟩, ⟨.polynomial 47, [9, 74, 36, 25, 55], ⟨237, true, (38279/200000)⟩⟩, ⟨.polynomial 10, [84, 79, 83, 13, 63], ⟨146, true, (28233/125000)⟩⟩, ⟨.polynomial 11, [84, 7, 10, 80, 64], ⟨469, true, (79039/500000)⟩⟩, ⟨.polynomial 48, [42, 71, 80, 73, 38], ⟨359, true, (4438/15625)⟩⟩, ⟨.polynomial 12, [16, 72, 7, 75, 38], ⟨149, true, (41737/250000)⟩⟩, ⟨.polynomial 13, [17, 71, 79, 3, 36], ⟨147, true, (181413/1000000)⟩⟩]
def state16 : List Endpoint := [⟨147, true, (181413/1000000)⟩, ⟨149, true, (41737/250000)⟩, ⟨359, true, (4438/15625)⟩, ⟨469, true, (79039/500000)⟩, ⟨146, true, (28233/125000)⟩, ⟨237, true, (38279/200000)⟩, ⟨236, true, (180067/1000000)⟩, ⟨235, true, (382309/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 49, [47, 82, 34, 84, 69], ⟨456, true, (10743/100000)⟩⟩, ⟨.polynomial 51, [16, 33, 19, 27, 43, 95, 67], ⟨37, true, (190969/1000000)⟩⟩, ⟨.polynomial 52, [92, 82, 25, 44, 88, 20, 42], ⟨247, true, (104229/500000)⟩⟩, ⟨.polynomial 53, [77, 87, 4, 85, 79, 13, 44], ⟨369, true, (187007/1000000)⟩⟩, ⟨.polynomial 19, [101, 3, 99, 92, 21, 88, 71], ⟨46, true, (1749/12500)⟩⟩, ⟨.polynomial 55, [12, 76, 91, 84, 10, 78, 29], ⟨268, true, (29619/200000)⟩⟩, ⟨.polynomial 25, [51, 45, 83, 84, 24, 26, 46], ⟨479, true, (656/3125)⟩⟩, ⟨.polynomial 28, [101, 39, 7], ⟨14, true, (399317/1000000)⟩⟩]
def state17 : List Endpoint := [⟨14, true, (399317/1000000)⟩, ⟨479, true, (656/3125)⟩, ⟨268, true, (29619/200000)⟩, ⟨46, true, (1749/12500)⟩, ⟨369, true, (187007/1000000)⟩, ⟨247, true, (104229/500000)⟩, ⟨37, true, (190969/1000000)⟩, ⟨456, true, (10743/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨14, true, (399317/1000000)⟩, ⟨479, true, (656/3125)⟩, ⟨268, true, (29619/200000)⟩, ⟨46, true, (1749/12500)⟩, ⟨369, true, (187007/1000000)⟩, ⟨247, true, (104229/500000)⟩, ⟨37, true, (190969/1000000)⟩, ⟨456, true, (10743/100000)⟩, ⟨149, true, (41737/250000)⟩, ⟨359, true, (4438/15625)⟩, ⟨469, true, (79039/500000)⟩, ⟨146, true, (28233/125000)⟩, ⟨236, true, (180067/1000000)⟩, ⟨578, true, (82593/250000)⟩, ⟨139, true, (30309/100000)⟩, ⟨136, true, (323299/1000000)⟩, ⟨259, true, (326257/1000000)⟩, ⟨125, true, (414307/1000000)⟩, ⟨45, true, (86059/250000)⟩, ⟨25, true, (12257/40000)⟩, ⟨134, true, (711097/1000000)⟩, ⟨58, true, (355869/500000)⟩, ⟨157, true, (85831/500000)⟩, ⟨457, true, (39559/250000)⟩, ⟨127, true, (29929/200000)⟩, ⟨27, true, (4817/40000)⟩, ⟨347, true, (355161/1000000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨124, false, (42703688189/50000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨35, false, (801379/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 16, 17, 18, 20, 21, 24, 25, 26, 27, 29, 31, 33, 34, 39, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 101, 102, 103, 104, 105] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [12, 53, 50], ⟨234, true, (366067/1000000)⟩⟩, ⟨.polynomial 56, [6, 52, 2], ⟨249, true, (255689/500000)⟩⟩, ⟨.polynomial 32, [52, 50, 9], ⟨345, true, (29343/100000)⟩⟩, ⟨.polynomial 57, [53, 7, 13], ⟨349, true, (87617/200000)⟩⟩, ⟨.polynomial 58, [30, 32], ⟨357, true, (215767/1000000)⟩⟩, ⟨.polynomial 35, [4], ⟨123, true, (366067/1000000)⟩⟩, ⟨.polynomial 36, [26], ⟨145, false, (288903/1000000)⟩⟩, ⟨.polynomial 37, [4], ⟨135, false, (70657/100000)⟩⟩]
def state18 : List Endpoint := [⟨135, false, (70657/100000)⟩, ⟨145, false, (288903/1000000)⟩, ⟨123, true, (366067/1000000)⟩, ⟨357, true, (215767/1000000)⟩, ⟨349, true, (87617/200000)⟩, ⟨345, true, (29343/100000)⟩, ⟨249, true, (255689/500000)⟩, ⟨234, true, (366067/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [44, 3, 65, 14, 64, 22, 48], ⟨179, true, (5869/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 59, 62, 21, 34, 15, 67], ⟨67, true, (57313/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [44, 60, 63, 22, 4, 37], ⟨136, false, (477719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [45, 61, 64, 23, 9, 7], ⟨469, true, (163753/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [46, 62, 65, 24, 29, 61, 55], ⟨156, true, (288883/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [47, 63, 66, 25, 29, 22, 55], ⟨569, true, (166177/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [45, 55, 16, 67, 33, 32, 35], ⟨56, true, (23833/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [46, 56, 17, 68, 67, 38, 28], ⟨567, true, (36977/250000)⟩⟩]
def state19 : List Endpoint := [⟨567, true, (36977/250000)⟩, ⟨56, true, (23833/62500)⟩, ⟨569, true, (166177/1000000)⟩, ⟨156, true, (288883/1000000)⟩, ⟨469, true, (163753/1000000)⟩, ⟨136, false, (477719/1000000)⟩, ⟨67, true, (57313/500000)⟩, ⟨179, true, (5869/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [46, 17, 67, 21, 76, 16, 72], ⟨17, true, (15711/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [46, 39, 41, 69, 16, 14, 37], ⟨347, true, (181459/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [47, 40, 42, 70, 30, 66, 33], ⟨367, true, (35561/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [48, 41, 43, 71, 72, 26, 30], ⟨467, true, (112657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [48, 27, 68, 70, 14, 74, 37], ⟨126, true, (431077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [48, 32, 36, 71, 20, 15], ⟨236, true, (46143/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 44, 68, 17, 83, 41, 82], ⟨27, true, (121091/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [12, 61, 4, 69, 17, 2], ⟨127, true, (9699/62500)⟩⟩]
def state20 : List Endpoint := [⟨127, true, (9699/62500)⟩, ⟨27, true, (121091/1000000)⟩, ⟨236, true, (46143/250000)⟩, ⟨126, true, (431077/1000000)⟩, ⟨467, true, (112657/1000000)⟩, ⟨367, true, (35561/250000)⟩, ⟨347, true, (181459/500000)⟩, ⟨17, true, (15711/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [13, 62, 5, 70, 16, 72], ⟨357, false, (413363/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [14, 63, 6, 71, 22, 68, 32], ⟨457, true, (163563/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 64, 7, 72, 46, 37], ⟨147, true, (91201/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [16, 65, 8, 73, 23, 35, 15], ⟨479, true, (218109/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 66, 9, 74, 77, 15], ⟨157, true, (691/4000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 67, 10, 75, 38, 69, 15], ⟨579, true, (72217/500000)⟩⟩, ⟨.polynomial 38, [20, 67], ⟨58, true, (178619/250000)⟩⟩, ⟨.polynomial 39, [11, 69], ⟨134, true, (712507/1000000)⟩⟩]
def state21 : List Endpoint := [⟨134, true, (712507/1000000)⟩, ⟨58, true, (178619/250000)⟩, ⟨579, true, (72217/500000)⟩, ⟨157, true, (691/4000)⟩, ⟨479, true, (218109/1000000)⟩, ⟨147, true, (91201/500000)⟩, ⟨457, true, (163563/1000000)⟩, ⟨357, false, (413363/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨134, true, (712507/1000000)⟩, ⟨58, true, (178619/250000)⟩, ⟨579, true, (72217/500000)⟩, ⟨157, true, (691/4000)⟩, ⟨479, true, (218109/1000000)⟩, ⟨147, true, (91201/500000)⟩, ⟨457, true, (163563/1000000)⟩, ⟨357, false, (413363/1000000)⟩, ⟨127, true, (9699/62500)⟩, ⟨27, true, (121091/1000000)⟩, ⟨236, true, (46143/250000)⟩, ⟨367, true, (35561/250000)⟩, ⟨347, true, (181459/500000)⟩, ⟨17, true, (15711/125000)⟩, ⟨567, true, (36977/250000)⟩, ⟨56, true, (23833/62500)⟩, ⟨469, true, (163753/1000000)⟩, ⟨136, false, (477719/1000000)⟩, ⟨179, true, (5869/50000)⟩, ⟨135, false, (70657/100000)⟩, ⟨145, false, (288903/1000000)⟩, ⟨123, true, (366067/1000000)⟩, ⟨345, true, (29343/100000)⟩, ⟨46, true, (1749/12500)⟩, ⟨369, true, (187007/1000000)⟩, ⟨247, true, (104229/500000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨124, false, (42703688189/50000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨35, false, (801379/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 20, 21, 23, 24, 25, 26, 29, 35, 36, 37, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 40, [9, 56, 51], ⟨25, true, (307091/1000000)⟩⟩, ⟨.polynomial 0, [58, 57, 7], ⟨45, true, (349563/1000000)⟩⟩, ⟨.polynomial 64, [59, 15, 7], ⟨14, true, (40109/100000)⟩⟩, ⟨.polynomial 41, [13, 55, 52], ⟨234, true, (92643/250000)⟩⟩, ⟨.polynomial 59, [29, 54, 8], ⟨249, true, (519567/1000000)⟩⟩, ⟨.polynomial 60, [56, 13, 8], ⟨125, true, (210467/500000)⟩⟩, ⟨.polynomial 42, [57, 56, 8], ⟨259, true, (165217/500000)⟩⟩, ⟨.polynomial 61, [56, 31, 23], ⟨349, true, (5547/12500)⟩⟩]
def state22 : List Endpoint := [⟨349, true, (5547/12500)⟩, ⟨259, true, (165217/500000)⟩, ⟨125, true, (210467/500000)⟩, ⟨249, true, (519567/1000000)⟩, ⟨234, true, (92643/250000)⟩, ⟨14, true, (40109/100000)⟩, ⟨45, true, (349563/1000000)⟩, ⟨25, true, (307091/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 44, [53, 19, 45], ⟨136, true, (82061/250000)⟩⟩, ⟨.polynomial 45, [54, 52, 27], ⟨139, true, (15169/50000)⟩⟩, ⟨.polynomial 62, [24, 48, 46], ⟨578, true, (83477/250000)⟩⟩, ⟨.polynomial 46, [7, 59, 32, 33, 37], ⟨235, true, (398713/1000000)⟩⟩, ⟨.polynomial 63, [8, 3, 33, 61, 38], ⟨236, true, (37711/200000)⟩⟩, ⟨.polynomial 47, [9, 58, 34, 25, 39], ⟨237, true, (40529/200000)⟩⟩, ⟨.polynomial 65, [10, 56, 67, 36, 40], ⟨245, true, (72737/250000)⟩⟩, ⟨.polynomial 10, [68, 64, 67, 15, 48], ⟨146, true, (56527/250000)⟩⟩]
def state23 : List Endpoint := [⟨146, true, (56527/250000)⟩, ⟨245, true, (72737/250000)⟩, ⟨237, true, (40529/200000)⟩, ⟨236, true, (37711/200000)⟩, ⟨235, true, (398713/1000000)⟩, ⟨578, true, (83477/250000)⟩, ⟨139, true, (15169/50000)⟩, ⟨136, true, (82061/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 11, [68, 8, 11, 65, 49], ⟨469, true, (2596/15625)⟩⟩, ⟨.polynomial 48, [39, 56, 65, 58, 37], ⟨359, true, (71779/250000)⟩⟩, ⟨.polynomial 66, [77, 18, 15, 39, 49], ⟨13, true, (249497/1000000)⟩⟩, ⟨.polynomial 12, [19, 58, 9, 61, 38], ⟨149, true, (168639/1000000)⟩⟩, ⟨.polynomial 13, [20, 57, 65, 4, 37], ⟨147, true, (45681/250000)⟩⟩, ⟨.polynomial 49, [44, 68, 36, 70, 55], ⟨456, true, (54359/500000)⟩⟩, ⟨.polynomial 51, [18, 35, 22, 31, 43, 79, 53], ⟨37, true, (39083/200000)⟩⟩, ⟨.polynomial 67, [22, 68, 74, 4, 79, 44, 42], ⟨27, true, (121441/1000000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (121441/1000000)⟩, ⟨37, true, (39083/200000)⟩, ⟨456, true, (54359/500000)⟩, ⟨147, true, (45681/250000)⟩, ⟨149, true, (168639/1000000)⟩, ⟨13, true, (249497/1000000)⟩, ⟨359, true, (71779/250000)⟩, ⟨469, true, (2596/15625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 52, [9, 69, 30, 45, 75, 24, 43], ⟨247, true, (13551/62500)⟩⟩, ⟨.polynomial 53, [64, 74, 5, 72, 66, 16, 45], ⟨369, true, (189887/1000000)⟩⟩, ⟨.polynomial 19, [86, 4, 84, 78, 25, 75, 58], ⟨46, true, (14019/100000)⟩⟩, ⟨.polynomial 68, [23, 30, 27, 78, 48, 33, 58], ⟨357, true, (55661/250000)⟩⟩, ⟨.polynomial 55, [16, 64, 79, 72, 14, 66, 35], ⟨268, true, (156219/1000000)⟩⟩, ⟨.polynomial 69, [5, 85, 80], ⟨25, true, (307441/1000000)⟩⟩, ⟨.polynomial 28, [87, 43, 9], ⟨14, true, (100353/250000)⟩⟩, ⟨.polynomial 30, [18, 83, 80], ⟨234, true, (74911/200000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (74911/200000)⟩, ⟨14, true, (100353/250000)⟩, ⟨25, true, (307441/1000000)⟩, ⟨268, true, (156219/1000000)⟩, ⟨357, true, (55661/250000)⟩, ⟨46, true, (14019/100000)⟩, ⟨369, true, (189887/1000000)⟩, ⟨247, true, (13551/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 56, [7, 82, 36], ⟨249, true, (21117/40000)⟩⟩, ⟨.polynomial 32, [82, 80, 11], ⟨345, true, (147359/500000)⟩⟩, ⟨.polynomial 57, [83, 8, 17], ⟨349, true, (449031/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨123, true, (74911/200000)⟩⟩, ⟨.polynomial 36, [36], ⟨145, false, (287493/1000000)⟩⟩, ⟨.polynomial 37, [3], ⟨135, false, (352641/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 10, 94, 15, 93, 28, 77], ⟨179, true, (58707/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [72, 88, 91, 26, 15, 16, 96], ⟨67, true, (7223/62500)⟩⟩]
def state26 : List Endpoint := [⟨67, true, (7223/62500)⟩, ⟨179, true, (58707/500000)⟩, ⟨135, false, (352641/500000)⟩, ⟨145, false, (287493/1000000)⟩, ⟨123, true, (74911/200000)⟩, ⟨349, true, (449031/1000000)⟩, ⟨345, true, (147359/500000)⟩, ⟨249, true, (21117/40000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨67, true, (7223/62500)⟩, ⟨179, true, (58707/500000)⟩, ⟨135, false, (352641/500000)⟩, ⟨145, false, (287493/1000000)⟩, ⟨123, true, (74911/200000)⟩, ⟨349, true, (449031/1000000)⟩, ⟨345, true, (147359/500000)⟩, ⟨249, true, (21117/40000)⟩, ⟨234, true, (74911/200000)⟩, ⟨14, true, (100353/250000)⟩, ⟨25, true, (307441/1000000)⟩, ⟨268, true, (156219/1000000)⟩, ⟨46, true, (14019/100000)⟩, ⟨369, true, (189887/1000000)⟩, ⟨247, true, (13551/62500)⟩, ⟨27, true, (121441/1000000)⟩, ⟨456, true, (54359/500000)⟩, ⟨149, true, (168639/1000000)⟩, ⟨359, true, (71779/250000)⟩, ⟨146, true, (56527/250000)⟩, ⟨236, true, (37711/200000)⟩, ⟨578, true, (83477/250000)⟩, ⟨136, true, (82061/250000)⟩, ⟨259, true, (165217/500000)⟩, ⟨125, true, (210467/500000)⟩, ⟨45, true, (349563/1000000)⟩, ⟨134, true, (712507/1000000)⟩, ⟨58, true, (178619/250000)⟩, ⟨157, true, (691/4000)⟩, ⟨479, true, (218109/1000000)⟩, ⟨457, true, (163563/1000000)⟩, ⟨127, true, (9699/62500)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨124, false, (42703688189/50000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨35, false, (801379/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 22, 24, 27, 29, 31, 33, 34, 38, 40, 41, 43, 44, 46, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [39, 55, 58, 20, 4, 32], ⟨136, false, (14883/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [40, 56, 59, 21, 8, 6], ⟨469, true, (33699/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [41, 57, 60, 22, 26, 56, 50], ⟨156, true, (145013/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [42, 58, 61, 23, 26, 21, 50], ⟨569, true, (167429/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [40, 50, 15, 62, 14, 29, 31], ⟨56, true, (192159/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [41, 51, 16, 63, 62, 35, 26], ⟨567, true, (75417/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [41, 35, 62, 20, 71, 15, 67], ⟨17, true, (125911/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [41, 35, 38, 64, 15, 13, 33], ⟨347, true, (91503/250000)⟩⟩]
def state27 : List Endpoint := [⟨347, true, (91503/250000)⟩, ⟨17, true, (125911/1000000)⟩, ⟨567, true, (75417/500000)⟩, ⟨56, true, (192159/500000)⟩, ⟨569, true, (167429/1000000)⟩, ⟨156, true, (145013/500000)⟩, ⟨469, true, (33699/200000)⟩, ⟨136, false, (14883/31250)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [42, 36, 39, 65, 28, 61, 30], ⟨367, true, (144981/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [43, 37, 40, 66, 67, 25, 28], ⟨467, true, (113067/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [43, 26, 63, 65, 14, 69, 34], ⟨126, true, (27323/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [43, 30, 33, 66, 19, 15], ⟨236, true, (38219/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 55, 3, 63, 16, 1], ⟨127, true, (158507/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 56, 4, 64, 15, 66], ⟨357, false, (411677/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [13, 57, 5, 65, 20, 62, 30], ⟨457, true, (20627/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 58, 6, 66, 41, 34], ⟨147, true, (91643/500000)⟩⟩]
def state28 : List Endpoint := [⟨147, true, (91643/500000)⟩, ⟨457, true, (20627/125000)⟩, ⟨357, false, (411677/1000000)⟩, ⟨127, true, (158507/1000000)⟩, ⟨236, true, (38219/200000)⟩, ⟨126, true, (27323/62500)⟩, ⟨467, true, (113067/1000000)⟩, ⟨367, true, (144981/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [15, 59, 7, 67, 21, 33, 14], ⟨479, true, (223319/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 60, 8, 68, 71, 14], ⟨157, true, (2711/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 61, 9, 69, 36, 63, 14], ⟨579, true, (145439/1000000)⟩⟩, ⟨.polynomial 38, [19, 61], ⟨58, true, (357709/500000)⟩⟩, ⟨.polynomial 39, [10, 63], ⟨134, true, (712917/1000000)⟩⟩, ⟨.polynomial 0, [84, 83, 6], ⟨45, true, (43877/125000)⟩⟩, ⟨.polynomial 64, [85, 15, 6], ⟨14, true, (402197/1000000)⟩⟩, ⟨.polynomial 41, [11, 81, 78], ⟨234, true, (75419/200000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (75419/200000)⟩, ⟨14, true, (402197/1000000)⟩, ⟨45, true, (43877/125000)⟩, ⟨134, true, (712917/1000000)⟩, ⟨58, true, (357709/500000)⟩, ⟨579, true, (145439/1000000)⟩, ⟨157, true, (2711/15625)⟩, ⟨479, true, (223319/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 59, [38, 80, 7], ⟨249, true, (106627/200000)⟩⟩, ⟨.polynomial 60, [82, 12, 7], ⟨125, true, (425011/1000000)⟩⟩, ⟨.polynomial 42, [83, 82, 7], ⟨259, true, (331439/1000000)⟩⟩, ⟨.polynomial 61, [82, 40, 25], ⟨349, true, (225691/500000)⟩⟩, ⟨.polynomial 44, [79, 19, 71], ⟨136, true, (330981/1000000)⟩⟩, ⟨.polynomial 45, [80, 78, 30], ⟨139, true, (151707/500000)⟩⟩, ⟨.polynomial 62, [24, 74, 72], ⟨578, true, (168417/500000)⟩⟩, ⟨.polynomial 46, [7, 85, 35, 37, 63], ⟨235, true, (203521/500000)⟩⟩]
def state30 : List Endpoint := [⟨235, true, (203521/500000)⟩, ⟨578, true, (168417/500000)⟩, ⟨139, true, (151707/500000)⟩, ⟨136, true, (330981/1000000)⟩, ⟨349, true, (225691/500000)⟩, ⟨259, true, (331439/1000000)⟩, ⟨125, true, (425011/1000000)⟩, ⟨249, true, (106627/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨235, true, (203521/500000)⟩, ⟨578, true, (168417/500000)⟩, ⟨139, true, (151707/500000)⟩, ⟨136, true, (330981/1000000)⟩, ⟨349, true, (225691/500000)⟩, ⟨259, true, (331439/1000000)⟩, ⟨125, true, (425011/1000000)⟩, ⟨249, true, (106627/200000)⟩, ⟨234, true, (75419/200000)⟩, ⟨14, true, (402197/1000000)⟩, ⟨45, true, (43877/125000)⟩, ⟨134, true, (712917/1000000)⟩, ⟨58, true, (357709/500000)⟩, ⟨157, true, (2711/15625)⟩, ⟨479, true, (223319/1000000)⟩, ⟨457, true, (20627/125000)⟩, ⟨357, false, (411677/1000000)⟩, ⟨127, true, (158507/1000000)⟩, ⟨347, true, (91503/250000)⟩, ⟨17, true, (125911/1000000)⟩, ⟨56, true, (192159/500000)⟩, ⟨136, false, (14883/31250)⟩, ⟨135, false, (352641/500000)⟩, ⟨145, false, (287493/1000000)⟩, ⟨123, true, (74911/200000)⟩, ⟨345, true, (147359/500000)⟩, ⟨25, true, (307441/1000000)⟩, ⟨46, true, (14019/100000)⟩, ⟨27, true, (121441/1000000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨124, false, (42703688189/50000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨35, false, (801379/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 24, 25, 27, 31, 34, 35, 36, 38, 42, 44, 47, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 63, [8, 3, 24, 52, 29], ⟨236, true, (38671/200000)⟩⟩, ⟨.polynomial 47, [9, 49, 25, 19, 30], ⟨237, true, (104257/500000)⟩⟩, ⟨.polynomial 65, [10, 47, 58, 27, 31], ⟨245, true, (293259/1000000)⟩⟩, ⟨.polynomial 10, [59, 55, 58, 14, 39], ⟨146, true, (113089/500000)⟩⟩, ⟨.polynomial 11, [59, 8, 11, 56, 40], ⟨469, true, (169799/1000000)⟩⟩, ⟨.polynomial 48, [30, 47, 56, 49, 28], ⟨359, true, (288941/1000000)⟩⟩, ⟨.polynomial 66, [68, 17, 15, 30, 40], ⟨13, true, (254013/1000000)⟩⟩, ⟨.polynomial 12, [18, 49, 9, 52, 29], ⟨149, true, (169009/1000000)⟩⟩]
def state31 : List Endpoint := [⟨149, true, (169009/1000000)⟩, ⟨13, true, (254013/1000000)⟩, ⟨359, true, (288941/1000000)⟩, ⟨469, true, (169799/1000000)⟩, ⟨146, true, (113089/500000)⟩, ⟨245, true, (293259/1000000)⟩, ⟨237, true, (104257/500000)⟩, ⟨236, true, (38671/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 13, [19, 48, 56, 4, 29], ⟨147, true, (9169/50000)⟩⟩, ⟨.polynomial 49, [36, 59, 29, 61, 46], ⟨456, true, (54699/500000)⟩⟩, ⟨.polynomial 51, [18, 29, 21, 38, 34, 70, 44], ⟨37, true, (197747/1000000)⟩⟩, ⟨.polynomial 67, [37, 59, 65, 4, 70, 35, 33], ⟨27, true, (3857/31250)⟩⟩, ⟨.polynomial 52, [9, 60, 27, 36, 66, 23, 34], ⟨247, true, (220311/1000000)⟩⟩, ⟨.polynomial 53, [55, 65, 5, 63, 57, 16, 36], ⟨369, true, (11989/62500)⟩⟩, ⟨.polynomial 19, [77, 4, 75, 69, 40, 66, 49], ⟨46, true, (35083/250000)⟩⟩, ⟨.polynomial 68, [23, 28, 26, 69, 39, 30, 49], ⟨357, true, (226603/1000000)⟩⟩]
def state32 : List Endpoint := [⟨357, true, (226603/1000000)⟩, ⟨46, true, (35083/250000)⟩, ⟨369, true, (11989/62500)⟩, ⟨247, true, (220311/1000000)⟩, ⟨27, true, (3857/31250)⟩, ⟨37, true, (197747/1000000)⟩, ⟨456, true, (54699/500000)⟩, ⟨147, true, (9169/50000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 55, [16, 55, 70, 63, 14, 57, 32], ⟨268, true, (80033/500000)⟩⟩, ⟨.polynomial 69, [5, 76, 71], ⟨25, true, (19339/62500)⟩⟩, ⟨.polynomial 28, [78, 37, 9], ⟨14, true, (402291/1000000)⟩⟩, ⟨.polynomial 30, [18, 74, 71], ⟨234, true, (75871/200000)⟩⟩, ⟨.polynomial 56, [7, 73, 34], ⟨249, true, (53663/100000)⟩⟩, ⟨.polynomial 32, [73, 71, 11], ⟨345, true, (147699/500000)⟩⟩, ⟨.polynomial 57, [74, 8, 17], ⟨349, true, (454623/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨123, true, (75871/200000)⟩⟩]
def state33 : List Endpoint := [⟨123, true, (75871/200000)⟩, ⟨349, true, (454623/1000000)⟩, ⟨345, true, (147699/500000)⟩, ⟨249, true, (53663/100000)⟩, ⟨234, true, (75871/200000)⟩, ⟨14, true, (402291/1000000)⟩, ⟨25, true, (19339/62500)⟩, ⟨268, true, (80033/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 36, [35], ⟨145, false, (287083/1000000)⟩⟩, ⟨.polynomial 37, [3], ⟨135, false, (352301/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 10, 85, 15, 84, 28, 68], ⟨179, true, (58709/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [63, 79, 82, 26, 15, 16, 87], ⟨67, true, (14539/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [64, 80, 83, 27, 4, 57], ⟨136, false, (118857/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [65, 81, 84, 28, 8, 6], ⟨469, true, (170961/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [66, 82, 85, 29, 36, 81, 75], ⟨156, true, (290729/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [67, 83, 86, 30, 36, 25, 75], ⟨569, true, (167917/1000000)⟩⟩]
def state34 : List Endpoint := [⟨569, true, (167917/1000000)⟩, ⟨156, true, (290729/1000000)⟩, ⟨469, true, (170961/1000000)⟩, ⟨136, false, (118857/250000)⟩, ⟨67, true, (14539/125000)⟩, ⟨179, true, (58709/500000)⟩, ⟨135, false, (352301/500000)⟩, ⟨145, false, (287083/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [65, 75, 15, 87, 14, 42, 44], ⟨56, true, (386267/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [66, 76, 16, 88, 87, 48, 34], ⟨567, true, (9511/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [66, 48, 87, 21, 96, 15, 92], ⟨17, true, (25201/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [66, 48, 52, 89, 15, 13, 46], ⟨347, true, (91927/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [67, 49, 53, 90, 35, 86, 39], ⟨367, true, (146551/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [68, 50, 54, 91, 92, 27, 33], ⟨467, true, (28323/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [68, 28, 88, 90, 14, 94, 44], ⟨126, true, (27543/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [68, 35, 42, 91, 19, 15], ⟨236, true, (194801/1000000)⟩⟩]
def state35 : List Endpoint := [⟨236, true, (194801/1000000)⟩, ⟨126, true, (27543/62500)⟩, ⟨467, true, (28323/250000)⟩, ⟨367, true, (146551/1000000)⟩, ⟨347, true, (91927/250000)⟩, ⟨17, true, (25201/200000)⟩, ⟨567, true, (9511/62500)⟩, ⟨56, true, (386267/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨236, true, (194801/1000000)⟩, ⟨126, true, (27543/62500)⟩, ⟨467, true, (28323/250000)⟩, ⟨367, true, (146551/1000000)⟩, ⟨347, true, (91927/250000)⟩, ⟨17, true, (25201/200000)⟩, ⟨567, true, (9511/62500)⟩, ⟨56, true, (386267/1000000)⟩, ⟨569, true, (167917/1000000)⟩, ⟨156, true, (290729/1000000)⟩, ⟨469, true, (170961/1000000)⟩, ⟨136, false, (118857/250000)⟩, ⟨67, true, (14539/125000)⟩, ⟨179, true, (58709/500000)⟩, ⟨135, false, (352301/500000)⟩, ⟨145, false, (287083/1000000)⟩, ⟨123, true, (75871/200000)⟩, ⟨349, true, (454623/1000000)⟩, ⟨345, true, (147699/500000)⟩, ⟨25, true, (19339/62500)⟩, ⟨46, true, (35083/250000)⟩, ⟨369, true, (11989/62500)⟩, ⟨247, true, (220311/1000000)⟩, ⟨27, true, (3857/31250)⟩, ⟨456, true, (54699/500000)⟩, ⟨149, true, (169009/1000000)⟩, ⟨359, true, (288941/1000000)⟩, ⟨146, true, (113089/500000)⟩, ⟨134, true, (712917/1000000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨124, false, (42703688189/50000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨35, false, (801379/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 25, 26, 27, 28, 30, 32, 34, 36, 51, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 40, 3, 48, 16, 1], ⟨127, true, (160411/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 41, 4, 49, 15, 51], ⟨357, false, (6418/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [13, 42, 5, 50, 20, 47, 26], ⟨457, true, (165801/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 43, 6, 51, 31, 30], ⟨147, true, (183699/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [15, 44, 7, 52, 21, 29, 14], ⟨479, true, (11263/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 45, 8, 53, 56, 14], ⟨157, true, (173943/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 46, 9, 54, 32, 48, 14], ⟨579, true, (145983/1000000)⟩⟩, ⟨.polynomial 38, [19, 46], ⟨58, true, (358081/500000)⟩⟩]
def state36 : List Endpoint := [⟨58, true, (358081/500000)⟩, ⟨579, true, (145983/1000000)⟩, ⟨157, true, (173943/1000000)⟩, ⟨479, true, (11263/50000)⟩, ⟨147, true, (183699/1000000)⟩, ⟨457, true, (165801/1000000)⟩, ⟨357, false, (6418/15625)⟩, ⟨127, true, (160411/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 39, [10, 48], ⟨134, true, (356571/500000)⟩⟩, ⟨.polynomial 0, [69, 68, 6], ⟨45, true, (351801/1000000)⟩⟩, ⟨.polynomial 64, [70, 15, 6], ⟨14, true, (25169/62500)⟩⟩, ⟨.polynomial 41, [11, 66, 63], ⟨234, true, (380801/1000000)⟩⟩, ⟨.polynomial 59, [34, 65, 7], ⟨249, true, (538571/1000000)⟩⟩, ⟨.polynomial 60, [67, 12, 7], ⟨125, true, (213677/500000)⟩⟩, ⟨.polynomial 42, [68, 67, 7], ⟨259, true, (331983/1000000)⟩⟩, ⟨.polynomial 61, [67, 36, 25], ⟨349, true, (91157/200000)⟩⟩]
def state37 : List Endpoint := [⟨349, true, (91157/200000)⟩, ⟨259, true, (331983/1000000)⟩, ⟨125, true, (213677/500000)⟩, ⟨249, true, (538571/1000000)⟩, ⟨234, true, (380801/1000000)⟩, ⟨14, true, (25169/62500)⟩, ⟨45, true, (351801/1000000)⟩, ⟨134, true, (356571/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 44, [64, 19, 56], ⟨136, true, (332551/1000000)⟩⟩, ⟨.polynomial 45, [65, 63, 30], ⟨139, true, (151709/500000)⟩⟩, ⟨.polynomial 62, [24, 59, 57], ⟨578, true, (5284/15625)⟩⟩, ⟨.polynomial 46, [7, 70, 35, 37, 48], ⟨235, true, (205877/500000)⟩⟩, ⟨.polynomial 63, [8, 3, 36, 72, 49], ⟨236, true, (39221/200000)⟩⟩, ⟨.polynomial 47, [9, 69, 37, 25, 50], ⟨237, true, (211839/1000000)⟩⟩, ⟨.polynomial 10, [78, 74, 77, 13, 58], ⟨146, true, (226217/1000000)⟩⟩, ⟨.polynomial 11, [78, 7, 10, 75, 59], ⟨469, true, (21437/125000)⟩⟩]
def state38 : List Endpoint := [⟨469, true, (21437/125000)⟩, ⟨146, true, (226217/1000000)⟩, ⟨237, true, (211839/1000000)⟩, ⟨236, true, (39221/200000)⟩, ⟨235, true, (205877/500000)⟩, ⟨578, true, (5284/15625)⟩, ⟨139, true, (151709/500000)⟩, ⟨136, true, (332551/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 70, [43, 42, 14, 4, 62], ⟨245, true, (58963/200000)⟩⟩, ⟨.polynomial 48, [43, 67, 76, 69, 40], ⟨359, true, (144787/500000)⟩⟩, ⟨.polynomial 66, [88, 17, 15, 42, 60], ⟨13, true, (256523/1000000)⟩⟩, ⟨.polynomial 12, [18, 69, 9, 72, 41], ⟨149, true, (169203/1000000)⟩⟩, ⟨.polynomial 13, [19, 68, 76, 5, 39], ⟨147, true, (183751/1000000)⟩⟩, ⟨.polynomial 49, [49, 79, 36, 81, 66], ⟨456, true, (54917/500000)⟩⟩, ⟨.polynomial 51, [18, 35, 21, 53, 46, 90, 64], ⟨37, true, (100273/500000)⟩⟩, ⟨.polynomial 67, [50, 79, 85, 4, 90, 47, 45], ⟨27, true, (124769/1000000)⟩⟩]
def state39 : List Endpoint := [⟨27, true, (124769/1000000)⟩, ⟨37, true, (100273/500000)⟩, ⟨456, true, (54917/500000)⟩, ⟨147, true, (183751/1000000)⟩, ⟨149, true, (169203/1000000)⟩, ⟨13, true, (256523/1000000)⟩, ⟨359, true, (144787/500000)⟩, ⟨245, true, (58963/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 52, [7, 80, 29, 48, 86, 23, 46], ⟨247, true, (111153/500000)⟩⟩, ⟨.polynomial 53, [75, 85, 5, 83, 77, 16, 48], ⟨369, true, (192669/1000000)⟩⟩, ⟨.polynomial 19, [97, 4, 95, 89, 53, 86, 69], ⟨46, true, (140667/1000000)⟩⟩, ⟨.polynomial 68, [23, 29, 26, 89, 51, 32, 69], ⟨357, true, (57213/250000)⟩⟩, ⟨.polynomial 55, [16, 75, 90, 83, 14, 77, 34], ⟨268, true, (81123/500000)⟩⟩, ⟨.polynomial 69, [5, 96, 91], ⟨25, true, (310769/1000000)⟩⟩, ⟨.polynomial 28, [98, 43, 9], ⟨14, true, (100689/250000)⟩⟩, ⟨.polynomial 30, [18, 94, 91], ⟨234, true, (76421/200000)⟩⟩]
def state40 : List Endpoint := [⟨234, true, (76421/200000)⟩, ⟨14, true, (100689/250000)⟩, ⟨25, true, (310769/1000000)⟩, ⟨268, true, (81123/500000)⟩, ⟨357, true, (57213/250000)⟩, ⟨46, true, (140667/1000000)⟩, ⟨369, true, (192669/1000000)⟩, ⟨247, true, (111153/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨234, true, (76421/200000)⟩, ⟨14, true, (100689/250000)⟩, ⟨25, true, (310769/1000000)⟩, ⟨268, true, (81123/500000)⟩, ⟨357, true, (57213/250000)⟩, ⟨46, true, (140667/1000000)⟩, ⟨369, true, (192669/1000000)⟩, ⟨247, true, (111153/500000)⟩, ⟨27, true, (124769/1000000)⟩, ⟨37, true, (100273/500000)⟩, ⟨456, true, (54917/500000)⟩, ⟨149, true, (169203/1000000)⟩, ⟨359, true, (144787/500000)⟩, ⟨469, true, (21437/125000)⟩, ⟨146, true, (226217/1000000)⟩, ⟨236, true, (39221/200000)⟩, ⟨578, true, (5284/15625)⟩, ⟨139, true, (151709/500000)⟩, ⟨136, true, (332551/1000000)⟩, ⟨259, true, (331983/1000000)⟩, ⟨125, true, (213677/500000)⟩, ⟨45, true, (351801/1000000)⟩, ⟨134, true, (356571/500000)⟩, ⟨58, true, (358081/500000)⟩, ⟨157, true, (173943/1000000)⟩, ⟨479, true, (11263/50000)⟩, ⟨457, true, (165801/1000000)⟩, ⟨127, true, (160411/1000000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨124, false, (42703688189/50000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨35, false, (801379/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 19, 21, 22, 23, 25, 26, 30, 31, 32, 34, 35, 37, 39, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 56, [7, 52, 25], ⟨249, true, (270283/500000)⟩⟩, ⟨.polynomial 32, [52, 50, 11], ⟨345, true, (147917/500000)⟩⟩, ⟨.polynomial 57, [53, 8, 15], ⟨349, true, (91433/200000)⟩⟩, ⟨.polynomial 35, [3], ⟨123, true, (76421/200000)⟩⟩, ⟨.polynomial 36, [26], ⟨145, false, (143429/500000)⟩⟩, ⟨.polynomial 37, [3], ⟨135, false, (352083/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [43, 10, 64, 15, 63, 23, 47], ⟨179, true, (117419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 58, 61, 22, 15, 16, 66], ⟨67, true, (117027/1000000)⟩⟩]
def state41 : List Endpoint := [⟨67, true, (117027/1000000)⟩, ⟨179, true, (117419/1000000)⟩, ⟨135, false, (352083/500000)⟩, ⟨145, false, (143429/500000)⟩, ⟨123, true, (76421/200000)⟩, ⟨349, true, (91433/200000)⟩, ⟨345, true, (147917/500000)⟩, ⟨249, true, (270283/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [43, 59, 62, 23, 4, 36], ⟨136, false, (474953/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [44, 60, 63, 24, 8, 6], ⟨469, true, (86039/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [45, 61, 64, 25, 30, 60, 54], ⟨156, true, (291133/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [46, 62, 65, 26, 30, 23, 54], ⟨569, true, (4203/25000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [44, 54, 15, 66, 14, 33, 35], ⟨56, true, (77503/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [45, 55, 16, 67, 66, 39, 29], ⟨567, true, (38221/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [45, 39, 66, 21, 75, 15, 71], ⟨17, true, (25211/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [45, 39, 42, 68, 15, 13, 37], ⟨347, true, (46089/125000)⟩⟩]
def state42 : List Endpoint := [⟨347, true, (46089/125000)⟩, ⟨17, true, (25211/200000)⟩, ⟨567, true, (38221/250000)⟩, ⟨56, true, (77503/200000)⟩, ⟨569, true, (4203/25000)⟩, ⟨156, true, (291133/1000000)⟩, ⟨469, true, (86039/500000)⟩, ⟨136, false, (474953/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [46, 40, 43, 69, 31, 65, 34], ⟨367, true, (147457/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [47, 41, 44, 70, 71, 27, 31], ⟨467, true, (56717/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [47, 28, 67, 69, 14, 73, 38], ⟨126, true, (442707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [47, 33, 37, 70, 19, 15], ⟨236, true, (9847/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 59, 3, 67, 16, 1], ⟨127, true, (32301/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 60, 4, 68, 15, 70], ⟨357, false, (25637/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [13, 61, 5, 69, 20, 66, 32], ⟨457, true, (83141/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 62, 6, 70, 45, 37], ⟨147, true, (91967/500000)⟩⟩]
def state43 : List Endpoint := [⟨147, true, (91967/500000)⟩, ⟨457, true, (83141/500000)⟩, ⟨357, false, (25637/62500)⟩, ⟨127, true, (32301/200000)⟩, ⟨236, true, (9847/50000)⟩, ⟨126, true, (442707/1000000)⟩, ⟨467, true, (56717/500000)⟩, ⟨367, true, (147457/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [15, 63, 7, 71, 21, 35, 14], ⟨479, true, (226151/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 64, 8, 72, 75, 14], ⟨157, true, (43549/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 65, 9, 73, 38, 67, 14], ⟨579, true, (731/5000)⟩⟩, ⟨.polynomial 38, [19, 65], ⟨58, true, (716877/1000000)⟩⟩, ⟨.polynomial 39, [10, 67], ⟨134, true, (178321/250000)⟩⟩, ⟨.polynomial 0, [88, 87, 6], ⟨45, true, (176141/500000)⟩⟩, ⟨.polynomial 64, [89, 15, 6], ⟨14, true, (402989/1000000)⟩⟩, ⟨.polynomial 41, [11, 85, 82], ⟨234, true, (19147/50000)⟩⟩]
def state44 : List Endpoint := [⟨234, true, (19147/50000)⟩, ⟨14, true, (402989/1000000)⟩, ⟨45, true, (176141/500000)⟩, ⟨134, true, (178321/250000)⟩, ⟨58, true, (716877/1000000)⟩, ⟨579, true, (731/5000)⟩, ⟨157, true, (43549/250000)⟩, ⟨479, true, (226151/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨234, true, (19147/50000)⟩, ⟨14, true, (402989/1000000)⟩, ⟨45, true, (176141/500000)⟩, ⟨134, true, (178321/250000)⟩, ⟨58, true, (716877/1000000)⟩, ⟨579, true, (731/5000)⟩, ⟨157, true, (43549/250000)⟩, ⟨479, true, (226151/1000000)⟩, ⟨457, true, (83141/500000)⟩, ⟨357, false, (25637/62500)⟩, ⟨127, true, (32301/200000)⟩, ⟨367, true, (147457/1000000)⟩, ⟨347, true, (46089/125000)⟩, ⟨17, true, (25211/200000)⟩, ⟨567, true, (38221/250000)⟩, ⟨56, true, (77503/200000)⟩, ⟨469, true, (86039/500000)⟩, ⟨136, false, (474953/1000000)⟩, ⟨179, true, (117419/1000000)⟩, ⟨135, false, (352083/500000)⟩, ⟨145, false, (143429/500000)⟩, ⟨123, true, (76421/200000)⟩, ⟨345, true, (147917/500000)⟩, ⟨25, true, (310769/1000000)⟩, ⟨46, true, (140667/1000000)⟩, ⟨369, true, (192669/1000000)⟩, ⟨247, true, (111153/500000)⟩, ⟨27, true, (124769/1000000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨124, false, (42703688189/50000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨35, false, (801379/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 15, 16, 17, 18, 19, 22, 23, 25, 26, 27, 28, 30, 34, 37, 38, 39, 40, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 59, [26, 52, 7], ⟨249, true, (541457/1000000)⟩⟩, ⟨.polynomial 60, [54, 11, 7], ⟨125, true, (428701/1000000)⟩⟩, ⟨.polynomial 42, [55, 54, 7], ⟨259, true, (1661/5000)⟩⟩, ⟨.polynomial 61, [54, 28, 19], ⟨349, true, (457747/1000000)⟩⟩, ⟨.polynomial 44, [51, 15, 43], ⟨136, true, (333457/1000000)⟩⟩, ⟨.polynomial 45, [52, 50, 23], ⟨139, true, (303419/1000000)⟩⟩, ⟨.polynomial 62, [20, 46, 44], ⟨578, true, (84721/250000)⟩⟩, ⟨.polynomial 46, [7, 57, 28, 29, 35], ⟨235, true, (41449/100000)⟩⟩]
def state45 : List Endpoint := [⟨235, true, (41449/100000)⟩, ⟨578, true, (84721/250000)⟩, ⟨139, true, (303419/1000000)⟩, ⟨136, true, (333457/1000000)⟩, ⟨349, true, (457747/1000000)⟩, ⟨259, true, (1661/5000)⟩, ⟨125, true, (428701/1000000)⟩, ⟨249, true, (541457/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 63, [8, 3, 29, 59, 36], ⟨236, true, (197697/1000000)⟩⟩, ⟨.polynomial 47, [9, 56, 30, 21, 37], ⟨237, true, (213769/1000000)⟩⟩, ⟨.polynomial 10, [65, 61, 64, 13, 45], ⟨146, true, (113121/500000)⟩⟩, ⟨.polynomial 11, [65, 7, 10, 62, 46], ⟨469, true, (43083/250000)⟩⟩, ⟨.polynomial 70, [35, 34, 14, 4, 49], ⟨245, true, (296929/1000000)⟩⟩, ⟨.polynomial 48, [35, 54, 63, 56, 33], ⟨359, true, (289943/1000000)⟩⟩, ⟨.polynomial 66, [75, 17, 15, 35, 47], ⟨13, true, (257963/1000000)⟩⟩, ⟨.polynomial 12, [18, 56, 9, 59, 34], ⟨149, true, (169327/1000000)⟩⟩]
def state46 : List Endpoint := [⟨149, true, (169327/1000000)⟩, ⟨13, true, (257963/1000000)⟩, ⟨359, true, (289943/1000000)⟩, ⟨245, true, (296929/1000000)⟩, ⟨469, true, (43083/250000)⟩, ⟨146, true, (113121/500000)⟩, ⟨237, true, (213769/1000000)⟩, ⟨236, true, (197697/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 13, [19, 55, 63, 5, 33], ⟨147, true, (183967/1000000)⟩⟩, ⟨.polynomial 49, [41, 66, 32, 68, 53], ⟨456, true, (22033/200000)⟩⟩, ⟨.polynomial 51, [18, 31, 21, 45, 39, 77, 51], ⟨37, true, (202327/1000000)⟩⟩, ⟨.polynomial 67, [42, 66, 72, 4, 77, 40, 38], ⟨27, true, (62789/500000)⟩⟩, ⟨.polynomial 52, [7, 67, 28, 41, 73, 23, 39], ⟨247, true, (4473/20000)⟩⟩, ⟨.polynomial 53, [62, 72, 5, 70, 64, 16, 41], ⟨369, true, (96577/500000)⟩⟩, ⟨.polynomial 19, [84, 4, 82, 76, 45, 73, 56], ⟨46, true, (70449/500000)⟩⟩, ⟨.polynomial 55, [15, 61, 76, 69, 13, 63, 32], ⟨268, true, (81763/500000)⟩⟩]
def state47 : List Endpoint := [⟨268, true, (81763/500000)⟩, ⟨46, true, (70449/500000)⟩, ⟨369, true, (96577/500000)⟩, ⟨247, true, (4473/20000)⟩, ⟨27, true, (62789/500000)⟩, ⟨37, true, (202327/1000000)⟩, ⟨456, true, (22033/200000)⟩, ⟨147, true, (183967/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 69, [4, 82, 77], ⟨25, true, (155789/500000)⟩⟩, ⟨.polynomial 28, [84, 38, 8], ⟨14, true, (201511/500000)⟩⟩, ⟨.polynomial 30, [17, 80, 77], ⟨234, true, (383697/1000000)⟩⟩, ⟨.polynomial 56, [6, 79, 34], ⟨249, true, (542801/1000000)⟩⟩, ⟨.polynomial 32, [79, 77, 10], ⟨345, true, (59233/200000)⟩⟩, ⟨.polynomial 57, [80, 7, 17], ⟨349, true, (229243/500000)⟩⟩, ⟨.polynomial 35, [3], ⟨123, true, (383697/1000000)⟩⟩, ⟨.polynomial 36, [34], ⟨145, false, (71679/250000)⟩⟩]
def state48 : List Endpoint := [⟨145, false, (71679/250000)⟩, ⟨123, true, (383697/1000000)⟩, ⟨349, true, (229243/500000)⟩, ⟨345, true, (59233/200000)⟩, ⟨249, true, (542801/1000000)⟩, ⟨234, true, (383697/1000000)⟩, ⟨14, true, (201511/500000)⟩, ⟨25, true, (155789/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 37, [3], ⟨135, false, (140767/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [68, 84, 87, 24, 13, 14, 92], ⟨67, true, (58737/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [69, 85, 88, 25, 3, 62], ⟨136, false, (474679/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [70, 86, 89, 26, 7, 5], ⟨469, true, (172691/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [71, 87, 90, 27, 34, 86, 80], ⟨156, true, (58273/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [72, 88, 91, 28, 34, 23, 80], ⟨569, true, (168221/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [70, 80, 14, 92, 13, 40, 42], ⟨56, true, (388307/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [71, 81, 15, 93, 92, 47, 32], ⟨567, true, (9581/62500)⟩⟩]
def state49 : List Endpoint := [⟨567, true, (9581/62500)⟩, ⟨56, true, (388307/1000000)⟩, ⟨569, true, (168221/1000000)⟩, ⟨156, true, (58273/200000)⟩, ⟨469, true, (172691/1000000)⟩, ⟨136, false, (474679/1000000)⟩, ⟨67, true, (58737/500000)⟩, ⟨135, false, (140767/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨567, true, (9581/62500)⟩, ⟨56, true, (388307/1000000)⟩, ⟨569, true, (168221/1000000)⟩, ⟨156, true, (58273/200000)⟩, ⟨469, true, (172691/1000000)⟩, ⟨136, false, (474679/1000000)⟩, ⟨67, true, (58737/500000)⟩, ⟨135, false, (140767/200000)⟩, ⟨145, false, (71679/250000)⟩, ⟨123, true, (383697/1000000)⟩, ⟨349, true, (229243/500000)⟩, ⟨345, true, (59233/200000)⟩, ⟨234, true, (383697/1000000)⟩, ⟨14, true, (201511/500000)⟩, ⟨25, true, (155789/500000)⟩, ⟨46, true, (70449/500000)⟩, ⟨369, true, (96577/500000)⟩, ⟨247, true, (4473/20000)⟩, ⟨27, true, (62789/500000)⟩, ⟨456, true, (22033/200000)⟩, ⟨149, true, (169327/1000000)⟩, ⟨359, true, (289943/1000000)⟩, ⟨146, true, (113121/500000)⟩, ⟨236, true, (197697/1000000)⟩, ⟨139, true, (303419/1000000)⟩, ⟨136, true, (333457/1000000)⟩, ⟨125, true, (428701/1000000)⟩, ⟨134, true, (178321/250000)⟩, ⟨157, true, (43549/250000)⟩, ⟨479, true, (226151/1000000)⟩, ⟨127, true, (32301/200000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨124, false, (42703688189/50000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨35, false, (801379/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 22, 24, 26, 29, 31, 34, 35, 38, 43, 46, 47, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [34, 29, 54, 17, 63, 13, 59], ⟨17, true, (126083/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [34, 29, 31, 56, 13, 12, 28], ⟨347, true, (369347/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [35, 30, 32, 57, 25, 53, 27], ⟨367, true, (73991/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [36, 31, 33, 58, 59, 22, 25], ⟨467, true, (22707/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [36, 23, 55, 57, 13, 61, 30], ⟨126, true, (221937/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [36, 27, 30, 58, 17, 14], ⟨236, true, (99091/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 48, 3, 55, 15, 1], ⟨127, true, (162139/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 49, 4, 56, 14, 58], ⟨357, false, (409821/1000000)⟩⟩]
def state50 : List Endpoint := [⟨357, false, (409821/1000000)⟩, ⟨127, true, (162139/1000000)⟩, ⟨236, true, (99091/500000)⟩, ⟨126, true, (221937/500000)⟩, ⟨467, true, (22707/200000)⟩, ⟨367, true, (73991/500000)⟩, ⟨347, true, (369347/1000000)⟩, ⟨17, true, (126083/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [13, 50, 5, 57, 19, 55, 27], ⟨457, true, (83307/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 51, 6, 58, 36, 31], ⟨147, true, (184073/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [15, 52, 7, 59, 20, 30, 14], ⟨479, true, (113319/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 53, 8, 60, 63, 14], ⟨157, true, (87171/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 54, 9, 61, 33, 56, 14], ⟨579, true, (73161/500000)⟩⟩, ⟨.polynomial 38, [19, 54], ⟨58, true, (179331/250000)⟩⟩, ⟨.polynomial 39, [10, 56], ⟨134, true, (142677/200000)⟩⟩, ⟨.polynomial 0, [76, 75, 6], ⟨45, true, (176307/500000)⟩⟩]
def state51 : List Endpoint := [⟨45, true, (176307/500000)⟩, ⟨134, true, (142677/200000)⟩, ⟨58, true, (179331/250000)⟩, ⟨579, true, (73161/500000)⟩, ⟨157, true, (87171/500000)⟩, ⟨479, true, (113319/500000)⟩, ⟨147, true, (184073/1000000)⟩, ⟨457, true, (83307/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 64, [77, 15, 6], ⟨14, true, (100789/250000)⟩⟩, ⟨.polynomial 41, [11, 73, 70], ⟨234, true, (192091/500000)⟩⟩, ⟨.polynomial 59, [35, 72, 7], ⟨249, true, (67911/125000)⟩⟩, ⟨.polynomial 60, [74, 12, 7], ⟨125, true, (429481/1000000)⟩⟩, ⟨.polynomial 42, [75, 74, 7], ⟨259, true, (166161/500000)⟩⟩, ⟨.polynomial 61, [74, 37, 25], ⟨349, true, (91769/200000)⟩⟩, ⟨.polynomial 44, [71, 19, 64], ⟨136, true, (166991/500000)⟩⟩, ⟨.polynomial 62, [23, 66, 64], ⟨578, true, (10603/31250)⟩⟩]
def state52 : List Endpoint := [⟨578, true, (10603/31250)⟩, ⟨136, true, (166991/500000)⟩, ⟨349, true, (91769/200000)⟩, ⟨259, true, (166161/500000)⟩, ⟨125, true, (429481/1000000)⟩, ⟨249, true, (67911/125000)⟩, ⟨234, true, (192091/500000)⟩, ⟨14, true, (100789/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 46, [6, 76, 33, 35, 55], ⟨235, true, (83223/200000)⟩⟩, ⟨.polynomial 63, [7, 2, 34, 78, 56], ⟨236, true, (99311/500000)⟩⟩, ⟨.polynomial 47, [8, 75, 35, 24, 57], ⟨237, true, (42983/200000)⟩⟩, ⟨.polynomial 10, [84, 80, 83, 12, 65], ⟨146, true, (226259/1000000)⟩⟩, ⟨.polynomial 11, [84, 6, 9, 81, 66], ⟨469, true, (172837/1000000)⟩⟩, ⟨.polynomial 70, [43, 40, 13, 4, 69], ⟨245, true, (298243/1000000)⟩⟩, ⟨.polynomial 48, [41, 74, 82, 76, 38], ⟨359, true, (145097/500000)⟩⟩, ⟨.polynomial 66, [94, 16, 14, 40, 67], ⟨13, true, (647/2500)⟩⟩]
def state53 : List Endpoint := [⟨13, true, (647/2500)⟩, ⟨359, true, (145097/500000)⟩, ⟨245, true, (298243/1000000)⟩, ⟨469, true, (172837/1000000)⟩, ⟨146, true, (226259/1000000)⟩, ⟨237, true, (42983/200000)⟩, ⟨236, true, (99311/500000)⟩, ⟨235, true, (83223/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨13, true, (647/2500)⟩, ⟨359, true, (145097/500000)⟩, ⟨245, true, (298243/1000000)⟩, ⟨469, true, (172837/1000000)⟩, ⟨146, true, (226259/1000000)⟩, ⟨237, true, (42983/200000)⟩, ⟨236, true, (99311/500000)⟩, ⟨235, true, (83223/200000)⟩, ⟨578, true, (10603/31250)⟩, ⟨136, true, (166991/500000)⟩, ⟨259, true, (166161/500000)⟩, ⟨125, true, (429481/1000000)⟩, ⟨234, true, (192091/500000)⟩, ⟨45, true, (176307/500000)⟩, ⟨134, true, (142677/200000)⟩, ⟨58, true, (179331/250000)⟩, ⟨157, true, (87171/500000)⟩, ⟨479, true, (113319/500000)⟩, ⟨457, true, (83307/500000)⟩, ⟨357, false, (409821/1000000)⟩, ⟨127, true, (162139/1000000)⟩, ⟨17, true, (126083/1000000)⟩, ⟨56, true, (388307/1000000)⟩, ⟨136, false, (474679/1000000)⟩, ⟨135, false, (140767/200000)⟩, ⟨145, false, (71679/250000)⟩, ⟨123, true, (383697/1000000)⟩, ⟨25, true, (155789/500000)⟩, ⟨46, true, (70449/500000)⟩, ⟨27, true, (62789/500000)⟩, ⟨139, true, (303419/1000000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨124, false, (42703688189/50000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨35, false, (801379/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 20, 21, 23, 24, 25, 31, 33, 37, 39, 40, 41, 46, 47, 50, 56, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 12, [14, 44, 30, 47, 24], ⟨149, true, (8471/50000)⟩⟩, ⟨.polynomial 13, [15, 43, 50, 5, 24], ⟨147, true, (5753/31250)⟩⟩, ⟨.polynomial 49, [30, 53, 24, 55, 41], ⟨456, true, (55189/500000)⟩⟩, ⟨.polynomial 51, [15, 24, 17, 32, 29, 64, 39], ⟨37, true, (203387/1000000)⟩⟩, ⟨.polynomial 67, [31, 53, 59, 4, 64, 30, 28], ⟨27, true, (25213/200000)⟩⟩, ⟨.polynomial 52, [7, 54, 23, 31, 60, 19, 29], ⟨247, true, (224499/1000000)⟩⟩, ⟨.polynomial 53, [50, 59, 5, 57, 52, 15, 31], ⟨369, true, (3869/20000)⟩⟩, ⟨.polynomial 19, [71, 4, 69, 63, 34, 60, 44], ⟨46, true, (1763/12500)⟩⟩]
def state54 : List Endpoint := [⟨46, true, (1763/12500)⟩, ⟨369, true, (3869/20000)⟩, ⟨247, true, (224499/1000000)⟩, ⟨27, true, (25213/200000)⟩, ⟨37, true, (203387/1000000)⟩, ⟨456, true, (55189/500000)⟩, ⟨147, true, (5753/31250)⟩, ⟨149, true, (8471/50000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 55, [15, 49, 63, 56, 13, 51, 27], ⟨268, true, (82151/500000)⟩⟩, ⟨.polynomial 69, [4, 69, 64], ⟨25, true, (62413/200000)⟩⟩, ⟨.polynomial 28, [71, 31, 8], ⟨14, true, (403179/1000000)⟩⟩, ⟨.polynomial 30, [17, 67, 64], ⟨234, true, (192311/500000)⟩⟩, ⟨.polynomial 56, [6, 66, 29], ⟨249, true, (544137/1000000)⟩⟩, ⟨.polynomial 32, [66, 64, 10], ⟨345, true, (148189/500000)⟩⟩, ⟨.polynomial 57, [67, 7, 17], ⟨349, true, (459287/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨123, true, (192311/500000)⟩⟩]
def state55 : List Endpoint := [⟨123, true, (192311/500000)⟩, ⟨349, true, (459287/1000000)⟩, ⟨345, true, (148189/500000)⟩, ⟨249, true, (544137/1000000)⟩, ⟨234, true, (192311/500000)⟩, ⟨14, true, (403179/1000000)⟩, ⟨25, true, (62413/200000)⟩, ⟨268, true, (82151/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 36, [30], ⟨145, false, (57323/200000)⟩⟩, ⟨.polynomial 37, [3], ⟨135, false, (351811/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 71, 74, 24, 13, 14, 79], ⟨67, true, (117741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [57, 72, 75, 25, 3, 50], ⟨136, false, (474519/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [58, 73, 76, 26, 7, 5], ⟨469, true, (8653/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [59, 74, 77, 27, 32, 73, 68], ⟨156, true, (583/2000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [60, 75, 78, 28, 32, 23, 68], ⟨569, true, (33657/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [58, 68, 14, 79, 13, 36, 38], ⟨56, true, (194399/500000)⟩⟩]
def state56 : List Endpoint := [⟨56, true, (194399/500000)⟩, ⟨569, true, (33657/200000)⟩, ⟨156, true, (583/2000)⟩, ⟨469, true, (8653/50000)⟩, ⟨136, false, (474519/1000000)⟩, ⟨67, true, (117741/1000000)⟩, ⟨135, false, (351811/500000)⟩, ⟨145, false, (57323/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [59, 69, 15, 80, 79, 42, 32], ⟨567, true, (30711/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [59, 42, 79, 19, 88, 14, 84], ⟨17, true, (1261/10000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [59, 42, 46, 81, 14, 12, 40], ⟨347, true, (369731/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [60, 43, 47, 82, 33, 78, 36], ⟨367, true, (148287/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [61, 44, 48, 83, 84, 25, 32], ⟨467, true, (56799/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [61, 26, 80, 82, 13, 86, 40], ⟨126, true, (444551/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [61, 34, 39, 83, 18, 14], ⟨236, true, (24863/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 73, 3, 80, 15, 1], ⟨127, true, (162507/1000000)⟩⟩]
def state57 : List Endpoint := [⟨127, true, (162507/1000000)⟩, ⟨236, true, (24863/125000)⟩, ⟨126, true, (444551/1000000)⟩, ⟨467, true, (56799/500000)⟩, ⟨367, true, (148287/1000000)⟩, ⟨347, true, (369731/1000000)⟩, ⟨17, true, (1261/10000)⟩, ⟨567, true, (30711/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨127, true, (162507/1000000)⟩, ⟨236, true, (24863/125000)⟩, ⟨126, true, (444551/1000000)⟩, ⟨467, true, (56799/500000)⟩, ⟨367, true, (148287/1000000)⟩, ⟨347, true, (369731/1000000)⟩, ⟨17, true, (1261/10000)⟩, ⟨567, true, (30711/200000)⟩, ⟨56, true, (194399/500000)⟩, ⟨569, true, (33657/200000)⟩, ⟨156, true, (583/2000)⟩, ⟨469, true, (8653/50000)⟩, ⟨136, false, (474519/1000000)⟩, ⟨67, true, (117741/1000000)⟩, ⟨135, false, (351811/500000)⟩, ⟨145, false, (57323/200000)⟩, ⟨123, true, (192311/500000)⟩, ⟨349, true, (459287/1000000)⟩, ⟨345, true, (148189/500000)⟩, ⟨25, true, (62413/200000)⟩, ⟨46, true, (1763/12500)⟩, ⟨27, true, (25213/200000)⟩, ⟨456, true, (55189/500000)⟩, ⟨149, true, (8471/50000)⟩, ⟨359, true, (145097/500000)⟩, ⟨146, true, (226259/1000000)⟩, ⟨134, true, (142677/200000)⟩, ⟨139, true, (303419/1000000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨124, false, (42703688189/50000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨35, false, (801379/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 24, 27, 29, 31, 33, 36, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 39, 4, 46, 14, 48], ⟨357, false, (409593/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [13, 40, 5, 47, 19, 45, 23], ⟨457, true, (166821/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 41, 6, 48, 28, 27], ⟨147, true, (92079/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [15, 42, 7, 49, 20, 26, 14], ⟨479, true, (226943/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 43, 8, 50, 53, 14], ⟨157, true, (43607/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 44, 9, 51, 29, 46, 14], ⟨579, true, (73201/500000)⟩⟩, ⟨.polynomial 38, [19, 44], ⟨58, true, (717591/1000000)⟩⟩, ⟨.polynomial 39, [10, 46], ⟨134, true, (89181/125000)⟩⟩]
def state58 : List Endpoint := [⟨134, true, (89181/125000)⟩, ⟨58, true, (717591/1000000)⟩, ⟨579, true, (73201/500000)⟩, ⟨157, true, (43607/250000)⟩, ⟨479, true, (226943/1000000)⟩, ⟨147, true, (92079/500000)⟩, ⟨457, true, (166821/1000000)⟩, ⟨357, false, (409593/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 0, [66, 65, 6], ⟨45, true, (352821/1000000)⟩⟩, ⟨.polynomial 64, [67, 15, 6], ⟨14, true, (201629/500000)⟩⟩, ⟨.polynomial 41, [11, 63, 60], ⟨234, true, (48113/125000)⟩⟩, ⟨.polynomial 60, [63, 11, 6], ⟨125, true, (85987/200000)⟩⟩, ⟨.polynomial 42, [64, 63, 6], ⟨259, true, (166201/500000)⟩⟩, ⟨.polynomial 44, [59, 17, 52], ⟨136, true, (334287/1000000)⟩⟩, ⟨.polynomial 62, [21, 54, 52], ⟨578, true, (67911/200000)⟩⟩, ⟨.polynomial 46, [4, 64, 31, 33, 43], ⟨235, true, (417069/1000000)⟩⟩]
def state59 : List Endpoint := [⟨235, true, (417069/1000000)⟩, ⟨578, true, (67911/200000)⟩, ⟨136, true, (334287/1000000)⟩, ⟨259, true, (166201/500000)⟩, ⟨125, true, (85987/200000)⟩, ⟨234, true, (48113/125000)⟩, ⟨14, true, (201629/500000)⟩, ⟨45, true, (352821/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 63, [5, 2, 32, 66, 44], ⟨236, true, (4979/25000)⟩⟩, ⟨.polynomial 47, [6, 63, 33, 22, 45], ⟨237, true, (215589/1000000)⟩⟩, ⟨.polynomial 10, [72, 68, 71, 10, 53], ⟨146, true, (22627/100000)⟩⟩, ⟨.polynomial 70, [38, 37, 10, 3, 56], ⟨245, true, (149517/500000)⟩⟩, ⟨.polynomial 48, [38, 61, 69, 63, 35], ⟨359, true, (58073/200000)⟩⟩, ⟨.polynomial 66, [81, 13, 11, 37, 54], ⟨13, true, (259289/1000000)⟩⟩, ⟨.polynomial 13, [14, 61, 68, 3, 34], ⟨147, true, (184173/1000000)⟩⟩, ⟨.polynomial 49, [43, 71, 31, 73, 59], ⟨456, true, (11051/100000)⟩⟩]
def state60 : List Endpoint := [⟨456, true, (11051/100000)⟩, ⟨147, true, (184173/1000000)⟩, ⟨13, true, (259289/1000000)⟩, ⟨359, true, (58073/200000)⟩, ⟨245, true, (149517/500000)⟩, ⟨146, true, (22627/100000)⟩, ⟨237, true, (215589/1000000)⟩, ⟨236, true, (4979/25000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 51, [13, 30, 16, 45, 40, 82, 57], ⟨37, true, (102009/500000)⟩⟩, ⟨.polynomial 71, [43, 27, 69, 8, 74, 78, 53], ⟨256, true, (269043/1000000)⟩⟩, ⟨.polynomial 67, [45, 72, 78, 4, 83, 42, 40], ⟨27, true, (63177/500000)⟩⟩, ⟨.polynomial 52, [7, 73, 25, 43, 79, 19, 41], ⟨247, true, (56253/250000)⟩⟩, ⟨.polynomial 19, [89, 4, 87, 81, 47, 78, 62], ⟨46, true, (1129/8000)⟩⟩, ⟨.polynomial 55, [13, 67, 81, 74, 11, 69, 28], ⟨268, true, (41191/250000)⟩⟩, ⟨.polynomial 69, [3, 87, 82], ⟨25, true, (156177/500000)⟩⟩, ⟨.polynomial 28, [89, 37, 8], ⟨14, true, (403273/1000000)⟩⟩]
def state61 : List Endpoint := [⟨14, true, (403273/1000000)⟩, ⟨25, true, (156177/500000)⟩, ⟨268, true, (41191/250000)⟩, ⟨46, true, (1129/8000)⟩, ⟨247, true, (56253/250000)⟩, ⟨27, true, (63177/500000)⟩, ⟨256, true, (269043/1000000)⟩, ⟨37, true, (102009/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨14, true, (403273/1000000)⟩, ⟨25, true, (156177/500000)⟩, ⟨268, true, (41191/250000)⟩, ⟨46, true, (1129/8000)⟩, ⟨247, true, (56253/250000)⟩, ⟨27, true, (63177/500000)⟩, ⟨256, true, (269043/1000000)⟩, ⟨37, true, (102009/500000)⟩, ⟨456, true, (11051/100000)⟩, ⟨147, true, (184173/1000000)⟩, ⟨359, true, (58073/200000)⟩, ⟨146, true, (22627/100000)⟩, ⟨236, true, (4979/25000)⟩, ⟨578, true, (67911/200000)⟩, ⟨136, true, (334287/1000000)⟩, ⟨259, true, (166201/500000)⟩, ⟨125, true, (85987/200000)⟩, ⟨45, true, (352821/1000000)⟩, ⟨134, true, (89181/125000)⟩, ⟨58, true, (717591/1000000)⟩, ⟨157, true, (43607/250000)⟩, ⟨479, true, (226943/1000000)⟩, ⟨457, true, (166821/1000000)⟩, ⟨127, true, (162507/1000000)⟩, ⟨139, true, (303419/1000000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨249, false, (217873/250000)⟩, ⟨248, false, (144498384679/250000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 18, 19, 20, 23, 24, 25, 27, 28, 30, 32, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 30, [12, 48, 45], ⟨234, true, (9629/25000)⟩⟩, ⟨.polynomial 72, [7, 3, 36], ⟨258, true, (526807/1000000)⟩⟩, ⟨.polynomial 32, [47, 45, 10], ⟨345, true, (29651/100000)⟩⟩, ⟨.polynomial 35, [2], ⟨123, true, (9629/25000)⟩⟩, ⟨.polynomial 36, [22], ⟨145, false, (35819/125000)⟩⟩, ⟨.polynomial 37, [2], ⟨135, false, (70349/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 51, 54, 18, 11, 13, 59], ⟨67, true, (117899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [38, 52, 55, 19, 3, 32], ⟨136, false, (474427/1000000)⟩⟩]
def state62 : List Endpoint := [⟨136, false, (474427/1000000)⟩, ⟨67, true, (117899/1000000)⟩, ⟨135, false, (70349/100000)⟩, ⟨145, false, (35819/125000)⟩, ⟨123, true, (9629/25000)⟩, ⟨345, true, (29651/100000)⟩, ⟨258, true, (526807/1000000)⟩, ⟨234, true, (9629/25000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [39, 53, 56, 20, 24, 52, 47], ⟨156, true, (145789/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [40, 54, 57, 21, 24, 19, 47], ⟨569, true, (168329/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [39, 47, 12, 58, 11, 27, 29], ⟨56, true, (97273/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [40, 48, 13, 59, 58, 33, 24], ⟨567, true, (76857/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [40, 33, 58, 16, 67, 12, 63], ⟨17, true, (12611/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [40, 33, 36, 60, 12, 10, 31], ⟨347, true, (9249/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [41, 34, 37, 61, 26, 57, 28], ⟨367, true, (29693/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [42, 35, 38, 62, 63, 23, 26], ⟨467, true, (113637/1000000)⟩⟩]
def state63 : List Endpoint := [⟨467, true, (113637/1000000)⟩, ⟨367, true, (29693/200000)⟩, ⟨347, true, (9249/25000)⟩, ⟨17, true, (12611/100000)⟩, ⟨567, true, (76857/500000)⟩, ⟨56, true, (97273/250000)⟩, ⟨569, true, (168329/1000000)⟩, ⟨156, true, (145789/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [42, 24, 59, 61, 12, 65, 32], ⟨126, true, (88989/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [42, 28, 31, 62, 16, 13], ⟨236, true, (49831/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [43, 27, 59, 4, 44, 13], ⟨457, false, (304773/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 53, 4, 60, 15, 2], ⟨127, true, (81361/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 54, 5, 61, 14, 63], ⟨357, false, (25591/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [13, 55, 6, 62, 18, 60, 29], ⟨457, true, (83473/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 56, 7, 63, 66, 13], ⟨157, true, (174477/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 57, 8, 64, 33, 59, 13], ⟨579, true, (29291/200000)⟩⟩]
def state64 : List Endpoint := [⟨579, true, (29291/200000)⟩, ⟨157, true, (174477/1000000)⟩, ⟨457, true, (83473/500000)⟩, ⟨357, false, (25591/62500)⟩, ⟨127, true, (81361/500000)⟩, ⟨457, false, (304773/1000000)⟩, ⟨236, true, (49831/250000)⟩, ⟨126, true, (88989/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 38, [17, 57], ⟨58, true, (717749/1000000)⟩⟩, ⟨.polynomial 39, [9, 59], ⟨134, true, (713487/1000000)⟩⟩, ⟨.polynomial 0, [79, 78, 4], ⟨45, true, (176473/500000)⟩⟩, ⟨.polynomial 73, [14, 20, 61], ⟨16, true, (337009/1000000)⟩⟩, ⟨.polynomial 41, [10, 76, 73], ⟨234, true, (96331/250000)⟩⟩, ⟨.polynomial 60, [76, 9, 6], ⟨125, true, (430199/1000000)⟩⟩, ⟨.polynomial 42, [77, 76, 6], ⟨259, true, (66491/200000)⟩⟩, ⟨.polynomial 44, [72, 16, 65], ⟨136, true, (66893/200000)⟩⟩]
def state65 : List Endpoint := [⟨136, true, (66893/200000)⟩, ⟨259, true, (66491/200000)⟩, ⟨125, true, (430199/1000000)⟩, ⟨234, true, (96331/250000)⟩, ⟨16, true, (337009/1000000)⟩, ⟨45, true, (176473/500000)⟩, ⟨134, true, (713487/1000000)⟩, ⟨58, true, (717749/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨136, true, (66893/200000)⟩, ⟨259, true, (66491/200000)⟩, ⟨125, true, (430199/1000000)⟩, ⟨234, true, (96331/250000)⟩, ⟨16, true, (337009/1000000)⟩, ⟨45, true, (176473/500000)⟩, ⟨134, true, (713487/1000000)⟩, ⟨58, true, (717749/1000000)⟩, ⟨157, true, (174477/1000000)⟩, ⟨357, false, (25591/62500)⟩, ⟨127, true, (81361/500000)⟩, ⟨457, false, (304773/1000000)⟩, ⟨467, true, (113637/1000000)⟩, ⟨347, true, (9249/25000)⟩, ⟨17, true, (12611/100000)⟩, ⟨567, true, (76857/500000)⟩, ⟨56, true, (97273/250000)⟩, ⟨136, false, (474427/1000000)⟩, ⟨135, false, (70349/100000)⟩, ⟨123, true, (9629/25000)⟩, ⟨345, true, (29651/100000)⟩, ⟨258, true, (526807/1000000)⟩, ⟨25, true, (156177/500000)⟩, ⟨46, true, (1129/8000)⟩, ⟨139, true, (303419/1000000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨235, false, (672871/1000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨36, false, (222942354861/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨145, true, (17434393971/100000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (299247/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (299247/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 16, 18, 19, 20, 21, 24, 26, 28, 29, 30, 33, 35, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 74, [12, 35, 31], ⟨478, true, (299637/1000000)⟩⟩, ⟨.polynomial 62, [16, 34, 32], ⟨578, true, (169857/500000)⟩⟩, ⟨.polynomial 46, [5, 43, 21, 22, 27], ⟨235, true, (104407/250000)⟩⟩, ⟨.polynomial 63, [6, 3, 22, 45, 28], ⟨236, true, (99737/500000)⟩⟩, ⟨.polynomial 47, [7, 42, 23, 17, 29], ⟨237, true, (13499/62500)⟩⟩, ⟨.polynomial 75, [24, 44, 52, 46, 33], ⟨138, true, (242423/1000000)⟩⟩, ⟨.polynomial 10, [52, 48, 51, 12, 35], ⟨146, true, (226277/1000000)⟩⟩, ⟨.polynomial 12, [13, 41, 31, 43, 25], ⟨149, true, (169517/1000000)⟩⟩]
def state66 : List Endpoint := [⟨149, true, (169517/1000000)⟩, ⟨146, true, (226277/1000000)⟩, ⟨138, true, (242423/1000000)⟩, ⟨237, true, (13499/62500)⟩, ⟨236, true, (99737/500000)⟩, ⟨235, true, (104407/250000)⟩, ⟨578, true, (169857/500000)⟩, ⟨478, true, (299637/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 13, [14, 40, 46, 1, 25], ⟨147, true, (92109/500000)⟩⟩, ⟨.polynomial 49, [32, 49, 25, 51, 39], ⟨456, true, (110589/1000000)⟩⟩, ⟨.polynomial 76, [60, 8, 59, 9, 21], ⟨78, true, (97547/500000)⟩⟩, ⟨.polynomial 77, [55, 5, 9, 30, 32, 49, 29], ⟨278, true, (287683/1000000)⟩⟩, ⟨.polynomial 19, [65, 2, 63, 57, 34, 54, 40], ⟨46, true, (17647/125000)⟩⟩, ⟨.polynomial 78, [18, 44, 62, 48, 63, 46, 24], ⟨68, true, (20557/125000)⟩⟩, ⟨.polynomial 55, [11, 45, 58, 51, 9, 47, 23], ⟨268, true, (33007/200000)⟩⟩, ⟨.polynomial 28, [65, 29, 6], ⟨14, true, (6302/15625)⟩⟩]
def state67 : List Endpoint := [⟨14, true, (6302/15625)⟩, ⟨268, true, (33007/200000)⟩, ⟨68, true, (20557/125000)⟩, ⟨46, true, (17647/125000)⟩, ⟨278, true, (287683/1000000)⟩, ⟨78, true, (97547/500000)⟩, ⟨456, true, (110589/1000000)⟩, ⟨147, true, (92109/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨14, true, (6302/15625)⟩, ⟨268, true, (33007/200000)⟩, ⟨68, true, (20557/125000)⟩, ⟨46, true, (17647/125000)⟩, ⟨278, true, (287683/1000000)⟩, ⟨78, true, (97547/500000)⟩, ⟨456, true, (110589/1000000)⟩, ⟨149, true, (169517/1000000)⟩, ⟨146, true, (226277/1000000)⟩, ⟨236, true, (99737/500000)⟩, ⟨136, true, (66893/200000)⟩, ⟨259, true, (66491/200000)⟩, ⟨125, true, (430199/1000000)⟩, ⟨16, true, (337009/1000000)⟩, ⟨134, true, (713487/1000000)⟩, ⟨58, true, (717749/1000000)⟩, ⟨157, true, (174477/1000000)⟩, ⟨127, true, (81361/500000)⟩, ⟨134, false, (82565606029/100000000000)⟩, ⟨345, false, (200753/500000)⟩, ⟨125, false, (184607158267/250000000000)⟩, ⟨234, false, (539224689109/1000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (299247/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 16, 17, 18, 20, 22, 23, 24, 26, 41, 42, 43, 45, 48, 50, 51, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 79, [3, 2, 24], ⟨48, true, (49829/125000)⟩⟩, ⟨.polynomial 30, [10, 32, 29], ⟨234, true, (192737/500000)⟩⟩, ⟨.polynomial 80, [33, 3, 26], ⟨248, true, (70207/200000)⟩⟩, ⟨.polynomial 32, [31, 30, 9], ⟨345, true, (296589/1000000)⟩⟩, ⟨.polynomial 35, [2], ⟨123, true, (192737/500000)⟩⟩, ⟨.polynomial 36, [19], ⟨145, false, (286513/1000000)⟩⟩, ⟨.polynomial 37, [2], ⟨135, false, (703411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [28, 35, 38, 16, 2, 25], ⟨136, false, (118593/250000)⟩⟩]
def state68 : List Endpoint := [⟨136, false, (118593/250000)⟩, ⟨135, false, (703411/1000000)⟩, ⟨145, false, (286513/1000000)⟩, ⟨123, true, (192737/500000)⟩, ⟨345, true, (296589/1000000)⟩, ⟨248, true, (70207/200000)⟩, ⟨234, true, (192737/500000)⟩, ⟨48, true, (49829/125000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [28, 24, 25, 38, 6, 4, 22], ⟨347, true, (23131/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [29, 25, 26, 39, 18, 36, 19], ⟨367, true, (18571/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [29, 16, 37, 38, 5, 42, 22], ⟨126, true, (222587/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [30, 17, 38, 39, 4, 5], ⟨156, false, (443917/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [30, 20, 22, 40, 10, 7], ⟨236, true, (19957/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [5, 35, 3, 38, 8, 2], ⟨127, true, (162847/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [6, 36, 4, 39, 7, 41], ⟨357, false, (409373/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [7, 37, 5, 40, 29, 23], ⟨147, true, (184239/1000000)⟩⟩]
def state69 : List Endpoint := [⟨147, true, (184239/1000000)⟩, ⟨357, false, (409373/1000000)⟩, ⟨127, true, (162847/1000000)⟩, ⟨236, true, (19957/100000)⟩, ⟨156, false, (443917/1000000)⟩, ⟨126, true, (222587/500000)⟩, ⟨367, true, (18571/125000)⟩, ⟨347, true, (23131/62500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-717749/1000000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-6302/15625),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-192737/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-66491/200000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor9 : Polynomial := [((703411/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor10 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-713487/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-19957/100000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-337009/1000000),[])]
def factor14 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-23131/62500),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-20557/125000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-97547/500000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-287683/1000000),[])]
def factor24 : Polynomial := [(1,[5]),(-1,[3])]
def factor25 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor31 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-49829/125000),[])]
def factor32 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-70207/200000),[])]
def factor33 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-169517/1000000),[])]
def factor34 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-184239/1000000),[])]
def factor35 : Polynomial := [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6]), ((443917/1000000),[])]
def factor36 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-162847/1000000),[])]
def factor38 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((409373/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨58, true, (717749/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((717749/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (6302/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((6302/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨234, true, (192737/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((192737/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (66491/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((66491/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (296589/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((296589/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (713487/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((713487/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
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
  · have he := hb (⟨236, true, (19957/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((19957/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (337009/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((337009/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (23131/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((23131/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (20557/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((20557/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (97547/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((97547/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (287683/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((287683/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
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
  · have he := p.projected_budgets.2.t8
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation30.terms (by simpa [CoordinateRelation30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨48, true, (49829/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((49829/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (70207/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((70207/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (169517/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((169517/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (184239/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((184239/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, false, (443917/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,6)) ≤ (((443917/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (162847/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((162847/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (409373/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((409373/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((5853/40000),(108523/250000)), ((132919/1000000),(32901/125000)), ((129599/200000),(47961/62500)), ((319889/500000),(367843/500000)), ((319889/500000),(367843/500000)), ((319889/500000),(211499/250000)), ((366721/500000),(803549/1000000)), ((79677/250000),(235337/500000)), ((228449/1000000),(29359/62500)), ((347323/1000000),(633967/1000000)), ((1843/2000),1), ((5853/40000),(342441/1000000)), ((132919/1000000),(414313/1000000)), ((824301/1000000),1)]

def box0 : Box := [((138213/1000000),(114629/250000)), ((64259/500000),(160183/500000)), ((609531/1000000),(801379/1000000)), ((299247/500000),(801379/1000000)), ((299247/500000),(801379/1000000)), ((299247/500000),(215461/250000)), ((688377/1000000),(207231/250000)), ((73253/250000),(540293/1000000)), ((221227/1000000),(535301/1000000)), ((332137/1000000),(2086/3125)), ((874377/1000000),1), ((27643/200000),(378881/1000000)), ((64259/500000),(482821/1000000)), ((193843/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(138213/1000000)⟩, ⟨1,1,true,(64259/500000)⟩, ⟨2,11,false,(378881/1000000)⟩, ⟨3,0,false,(114629/250000)⟩, ⟨4,12,true,(64259/500000)⟩, ⟨5,11,true,(27643/200000)⟩, ⟨6,1,false,(160183/500000)⟩, ⟨6,2,true,(609531/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((138213/1000000),(114629/250000)), ((64259/500000),(160183/500000)), ((609531/1000000),(795729/1000000)), ((38653/62500),(801379/1000000)), ((299247/500000),(95799/125000)), ((299247/500000),(213551/250000)), ((688377/1000000),(207231/250000)), ((29911/100000),(540293/1000000)), ((221227/1000000),(535301/1000000)), ((332137/1000000),(2086/3125)), ((884349/1000000),1), ((27643/200000),(378881/1000000)), ((64259/500000),(117231/250000)), ((787171/1000000),1)]
def cutGroup1 : List Cut := [⟨7,12,false,(117231/250000)⟩, ⟨8,2,false,(795729/1000000)⟩, ⟨8,10,true,(884349/1000000)⟩, ⟨9,4,false,(95799/125000)⟩, ⟨10,3,true,(38653/62500)⟩, ⟨11,5,false,(213551/250000)⟩, ⟨11,13,true,(787171/1000000)⟩, ⟨12,7,true,(29911/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((138213/1000000),(223821/500000)), ((64259/500000),(160183/500000)), ((609531/1000000),(795729/1000000)), ((38653/62500),(801379/1000000)), ((299247/500000),(95799/125000)), ((299247/500000),(213551/250000)), ((688377/1000000),(82381/100000)), ((30267/100000),(66581/125000)), ((221227/1000000),(63007/125000)), ((337453/1000000),(82127/125000)), ((884349/1000000),1), ((27643/200000),(378881/1000000)), ((64259/500000),(117231/250000)), ((787171/1000000),1)]
def cutGroup2 : List Cut := [⟨13,0,false,(223821/500000)⟩, ⟨14,6,false,(82381/100000)⟩, ⟨15,8,false,(63007/125000)⟩, ⟨16,9,false,(82127/125000)⟩, ⟨17,7,true,(30267/100000)⟩, ⟨18,9,true,(333307/1000000)⟩, ⟨19,9,true,(337453/1000000)⟩, ⟨20,7,false,(66581/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((69693/500000),(223821/500000)), ((130103/1000000),(160183/500000)), ((609531/1000000),(795729/1000000)), ((38653/62500),(801379/1000000)), ((299247/500000),(95799/125000)), ((38653/62500),(213551/250000)), ((174163/250000),(82381/100000)), ((30267/100000),(66581/125000)), ((110759/500000),(63007/125000)), ((344857/1000000),(82127/125000)), ((884349/1000000),1), ((69693/500000),(378881/1000000)), ((130103/1000000),(117231/250000)), ((787171/1000000),1)]
def cutGroup3 : List Cut := [⟨21,8,true,(110759/500000)⟩, ⟨22,6,true,(174163/250000)⟩, ⟨23,9,true,(344857/1000000)⟩, ⟨24,5,true,(38653/62500)⟩, ⟨25,0,true,(69693/500000)⟩, ⟨26,11,true,(69693/500000)⟩, ⟨27,12,true,(130103/1000000)⟩, ⟨28,1,true,(130103/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((69859/500000),(223821/500000)), ((130163/1000000),(160183/500000)), ((38653/62500),(795729/1000000)), ((38653/62500),(95799/125000)), ((38653/62500),(95799/125000)), ((38653/62500),(213551/250000)), ((174163/250000),(82381/100000)), ((30267/100000),(66581/125000)), ((110759/500000),(63007/125000)), ((344857/1000000),(82127/125000)), ((884349/1000000),1), ((13973/100000),(4597/12500)), ((130163/1000000),(117231/250000)), ((787171/1000000),1)]
def cutGroup4 : List Cut := [⟨29,3,false,(95799/125000)⟩, ⟨29,4,true,(38653/62500)⟩, ⟨30,2,true,(38653/62500)⟩, ⟨0,0,true,(69859/500000)⟩, ⟨1,1,true,(130163/1000000)⟩, ⟨31,11,false,(4597/12500)⟩, ⟨4,12,true,(130163/1000000)⟩, ⟨5,11,true,(13973/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((69859/500000),(223821/500000)), ((130163/1000000),(292757/1000000)), ((126627/200000),(779397/1000000)), ((631949/1000000),(95799/125000)), ((38653/62500),(46673/62500)), ((38653/62500),(213551/250000)), ((174163/250000),(82381/100000)), ((30267/100000),(66581/125000)), ((110759/500000),(63007/125000)), ((344857/1000000),(82127/125000)), ((453403/500000),1), ((13973/100000),(90707/250000)), ((130163/1000000),(433937/1000000)), ((787171/1000000),1)]
def cutGroup5 : List Cut := [⟨6,1,false,(292757/1000000)⟩, ⟨6,2,true,(126627/200000)⟩, ⟨32,11,false,(90707/250000)⟩, ⟨7,12,false,(433937/1000000)⟩, ⟨8,2,false,(779397/1000000)⟩, ⟨8,10,true,(453403/500000)⟩, ⟨9,4,false,(46673/62500)⟩, ⟨10,3,true,(631949/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((69859/500000),(44009/100000)), ((130163/1000000),(292757/1000000)), ((126627/200000),(779397/1000000)), ((631949/1000000),(95799/125000)), ((38653/62500),(46673/62500)), ((38653/62500),(33967/40000)), ((174163/250000),(204543/250000)), ((307393/1000000),(66581/125000)), ((110759/500000),(48561/100000)), ((344857/1000000),(649809/1000000)), ((453403/500000),1), ((13973/100000),(90707/250000)), ((130163/1000000),(433937/1000000)), ((809489/1000000),1)]
def cutGroup6 : List Cut := [⟨33,13,true,(394861/500000)⟩, ⟨11,5,false,(33967/40000)⟩, ⟨11,13,true,(809489/1000000)⟩, ⟨12,7,true,(307393/1000000)⟩, ⟨13,0,false,(44009/100000)⟩, ⟨14,6,false,(204543/250000)⟩, ⟨15,8,false,(48561/100000)⟩, ⟨16,9,false,(649809/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((28649/200000),(44009/100000)), ((130163/1000000),(292757/1000000)), ((126627/200000),(779397/1000000)), ((631949/1000000),(95799/125000)), ((38653/62500),(46673/62500)), ((631949/1000000),(33967/40000)), ((359401/500000),(204543/250000)), ((307393/1000000),(62409/125000)), ((223163/1000000),(48561/100000)), ((345671/1000000),(646599/1000000)), ((453403/500000),1), ((28649/200000),(90707/250000)), ((130163/1000000),(433937/1000000)), ((809489/1000000),1)]
def cutGroup7 : List Cut := [⟨34,9,false,(646599/1000000)⟩, ⟨20,7,false,(62409/125000)⟩, ⟨21,8,true,(223163/1000000)⟩, ⟨22,6,true,(359401/500000)⟩, ⟨23,9,true,(345671/1000000)⟩, ⟨24,5,true,(631949/1000000)⟩, ⟨25,0,true,(28649/200000)⟩, ⟨26,11,true,(28649/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((71797/500000),(44009/100000)), ((65903/500000),(292757/1000000)), ((126627/200000),(779397/1000000)), ((631949/1000000),(46673/62500)), ((631949/1000000),(46673/62500)), ((631949/1000000),(33967/40000)), ((359401/500000),(204543/250000)), ((307393/1000000),(62409/125000)), ((223163/1000000),(48561/100000)), ((345671/1000000),(646599/1000000)), ((453403/500000),1), ((28649/200000),(43517/125000)), ((65903/500000),(433937/1000000)), ((809489/1000000),1)]
def cutGroup8 : List Cut := [⟨27,12,true,(131741/1000000)⟩, ⟨28,1,true,(131741/1000000)⟩, ⟨29,3,false,(46673/62500)⟩, ⟨29,4,true,(631949/1000000)⟩, ⟨0,0,true,(71797/500000)⟩, ⟨1,1,true,(65903/500000)⟩, ⟨31,11,false,(43517/125000)⟩, ⟨4,12,true,(65903/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((71797/500000),(44009/100000)), ((65903/500000),(32901/125000)), ((129599/200000),(47961/62500)), ((631949/1000000),(46673/62500)), ((631949/1000000),(367843/500000)), ((631949/1000000),(33967/40000)), ((359401/500000),(204543/250000)), ((307393/1000000),(62409/125000)), ((223163/1000000),(48561/100000)), ((345671/1000000),(646599/1000000)), ((1843/2000),1), ((143609/1000000),(342441/1000000)), ((65903/500000),(414313/1000000)), ((809489/1000000),1)]
def cutGroup9 : List Cut := [⟨5,11,true,(143609/1000000)⟩, ⟨6,1,false,(32901/125000)⟩, ⟨6,2,true,(129599/200000)⟩, ⟨32,11,false,(342441/1000000)⟩, ⟨7,12,false,(414313/1000000)⟩, ⟨8,2,false,(47961/62500)⟩, ⟨8,10,true,(1843/2000)⟩, ⟨9,4,false,(367843/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((71797/500000),(108523/250000)), ((65903/500000),(32901/125000)), ((129599/200000),(47961/62500)), ((319889/500000),(46673/62500)), ((631949/1000000),(367843/500000)), ((631949/1000000),(211499/250000)), ((359401/500000),(803549/1000000)), ((79677/250000),(62409/125000)), ((223163/1000000),(1183/2500)), ((345671/1000000),(646599/1000000)), ((1843/2000),1), ((143609/1000000),(342441/1000000)), ((65903/500000),(414313/1000000)), ((824301/1000000),1)]
def cutGroup10 : List Cut := [⟨10,3,true,(319889/500000)⟩, ⟨11,5,false,(211499/250000)⟩, ⟨11,13,true,(824301/1000000)⟩, ⟨12,7,true,(314001/1000000)⟩, ⟨13,0,false,(108523/250000)⟩, ⟨14,6,false,(803549/1000000)⟩, ⟨35,7,true,(79677/250000)⟩, ⟨15,8,false,(1183/2500)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((71797/500000),(108523/250000)), ((65903/500000),(32901/125000)), ((129599/200000),(47961/62500)), ((319889/500000),(46673/62500)), ((631949/1000000),(367843/500000)), ((631949/1000000),(211499/250000)), ((366721/500000),(803549/1000000)), ((79677/250000),(235337/500000)), ((228449/1000000),(29359/62500)), ((347323/1000000),(633967/1000000)), ((1843/2000),1), ((143609/1000000),(342441/1000000)), ((65903/500000),(414313/1000000)), ((824301/1000000),1)]
def cutGroup11 : List Cut := [⟨16,9,false,(633967/1000000)⟩, ⟨19,9,true,(347323/1000000)⟩, ⟨20,7,false,(235337/500000)⟩, ⟨36,8,false,(29359/62500)⟩, ⟨21,8,true,(112403/500000)⟩, ⟨22,6,true,(366721/500000)⟩, ⟨37,8,true,(9021/40000)⟩, ⟨38,8,true,(228449/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨24,5,true,(319889/500000)⟩, ⟨25,0,true,(5853/40000)⟩, ⟨26,11,true,(5853/40000)⟩, ⟨27,12,true,(132919/1000000)⟩, ⟨28,1,true,(132919/1000000)⟩, ⟨29,3,false,(367843/500000)⟩, ⟨29,4,true,(319889/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS hFPR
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  exact coordinate_bounds p hbox hs hstate69


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-43804844547/200000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-8145858791/250000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-67759817803/250000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((23576740361/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-53359737213/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-61962722457/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-96182965829/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3100610861/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-10837932759/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-4945205651/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7895677897/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-173041693161/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-19647500651/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-135291742321/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-20249571009/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-26865866979/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((39132745073/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (7,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨136, false, (218296230207/500000000000)⟩, ⟨358, false, (354818837697/1000000000000)⟩, ⟨134, false, (15490313431/20000000000)⟩, ⟨345, false, (179025065931/500000000000)⟩, ⟨125, false, (82865312261/125000000000)⟩, ⟨248, false, (511023725241/1000000000000)⟩, ⟨234, false, (233380566251/500000000000)⟩, ⟨45, false, (268987313283/500000000000)⟩, ⟨35, false, (3050955843/4000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (31071882999/250000000000)⟩, ⟨156, true, (88268940071/250000000000)⟩, ⟨457, true, (3340796803/20000000000)⟩, ⟨456, true, (57731263389/500000000000)⟩, ⟨145, true, (11228895559/50000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (160260862717/250000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨126, true, (96182965829/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (228598118651/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (319889/500000)⟩, ⟨245, true, (97299137523/250000000000)⟩, ⟨123, true, (123089128643/500000000000)⟩, ⟨235, true, (384787/1000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (161107016509/250000000000)⟩, ⟨34, true, (93216015347/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,6) false (218296230207/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((218296230207/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (354818837697/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((354818837697/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (15490313431/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((15490313431/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (179025065931/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((179025065931/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (82865312261/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((82865312261/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (511023725241/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((511023725241/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (233380566251/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((233380566251/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (268987313283/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((268987313283/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (3050955843/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((3050955843/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,7) false (31071882999/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 7 true
              [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8])] ((-31071882999/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (88268940071/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-88268940071/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,7) true (3340796803/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-3340796803/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (57731263389/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-57731263389/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (11228895559/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-11228895559/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (160260862717/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-160260862717/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,6) false (96182965829/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-96182965829/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (228598118651/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-228598118651/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (319889/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-319889/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (97299137523/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-97299137523/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,1) true (123089128643/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-123089128643/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (384787/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-384787/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (161107016509/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-161107016509/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (93216015347/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-93216015347/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,5,6⟩
def clause : Clause := [[(1,[234, 456]), (-1,[245, 346]), (-1,[246, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,3,4,6⟩
def clause : Clause := [[(-1,[235, 456]), (-1,[245, 356]), (1,[256, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 5 6 7 8
def clause : Clause := [[(1,[567, 248]), (-1,[678, 245]), (-1,[578, 246]), (-1,[568, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.supportPent (5,7,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [[(-1,[123, 145]), (1,[124, 135]), (-1,[125, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(-1,[123, 156]), (-1,[125, 136]), (1,[126, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,2,3,5,7⟩
def clause : Clause := [[(-1,[123, 157]), (-1,[125, 137]), (1,[127, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(-1,[346, 156]), (-1,[356, 146]), (1,[136, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (-1,[167, 235]), (1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 6 2 4 5 1
def clause : Clause := [[(1,[245, 136]), (-1,[145, 236]), (-1,[125, 346]), (-1,[124, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 6 2 5 1 7
def clause : Clause := [[(1,[125, 467]), (-1,[157, 246]), (-1,[127, 456]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 1 2 3 4 6
def clause : Clause := [[(1,[234, 156]), (-1,[346, 125]), (-1,[246, 135]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(-1,[245]), (1,[256]), (-1,[246]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(-1,[125]), (1,[126]), (-1,[256]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,7,2,3,8) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C17.terms (by simpa [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C18.terms (by
      have h := p.upper_area.1
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C19.terms (by
      have h := p.upper_area.2
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C20.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C20.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 25, 20], ⟨236, false, (140381/500000)⟩⟩, ⟨.polynomial 1, [21, 19, 16], ⟨345, true, (150731/500000)⟩⟩, ⟨.polynomial 1, [5, 22, 20], ⟨456, false, (172051/1000000)⟩⟩, ⟨.polynomial 2, [15, 14, 12], ⟨578, true, (310287/1000000)⟩⟩, ⟨.polynomial 3, [37, 34, 36, 35, 11], ⟨37, true, (95987/500000)⟩⟩, ⟨.polynomial 4, [26, 23, 25, 24, 8], ⟨136, true, (86691/250000)⟩⟩, ⟨.polynomial 5, [33, 26, 31, 4, 3], ⟨234, true, (186663/500000)⟩⟩, ⟨.polynomial 5, [34, 27, 32, 5, 13], ⟨456, true, (13761/100000)⟩⟩]
def state0 : List Endpoint := [⟨456, true, (13761/100000)⟩, ⟨234, true, (186663/500000)⟩, ⟨136, true, (86691/250000)⟩, ⟨37, true, (95987/500000)⟩, ⟨578, true, (310287/1000000)⟩, ⟨456, false, (172051/1000000)⟩, ⟨345, true, (150731/500000)⟩, ⟨236, false, (140381/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [34, 28, 33, 29, 14], ⟨146, true, (265749/1000000)⟩⟩, ⟨.polynomial 7, [38, 1, 36, 27, 12], ⟨256, true, (9959/40000)⟩⟩, ⟨.polynomial 8, [38, 20, 32, 27, 10], ⟨127, true, (16799/125000)⟩⟩, ⟨.polynomial 9, [30, 21, 28, 24, 11], ⟨157, true, (2647/12500)⟩⟩, ⟨.polynomial 10, [37, 30, 2, 32, 9], ⟨236, true, (3697/20000)⟩⟩, ⟨.polynomial 11, [40, 8, 27, 47, 36, 46, 21], ⟨247, true, (10947/62500)⟩⟩, ⟨.polynomial 12, [23, 41, 10, 39, 25, 0, 19], ⟨567, true, (39793/250000)⟩⟩, ⟨.polynomial 13, [35, 33, 7], ⟨345, true, (32361/100000)⟩⟩]
def state1 : List Endpoint := [⟨345, true, (32361/100000)⟩, ⟨567, true, (39793/250000)⟩, ⟨247, true, (10947/62500)⟩, ⟨236, true, (3697/20000)⟩, ⟨157, true, (2647/12500)⟩, ⟨127, true, (16799/125000)⟩, ⟨256, true, (9959/40000)⟩, ⟨146, true, (265749/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [36, 10, 7], ⟨134, true, (705513/1000000)⟩⟩, ⟨.polynomial 15, [2, 28, 26], ⟨578, true, (86293/250000)⟩⟩, ⟨.polynomial 16, [0, 19], ⟨357, true, (56363/250000)⟩⟩, ⟨.polynomial 17, [12], ⟨123, true, (186663/500000)⟩⟩, ⟨.polynomial 18, [3], ⟨145, false, (294487/1000000)⟩⟩, ⟨.polynomial 19, [5], ⟨135, false, (67639/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [28, 42, 47, 9, 2, 24], ⟨136, false, (78299/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [29, 43, 48, 10, 50, 7], ⟨456, true, (142023/1000000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (142023/1000000)⟩, ⟨136, false, (78299/200000)⟩, ⟨135, false, (67639/100000)⟩, ⟨145, false, (294487/1000000)⟩, ⟨123, true, (186663/500000)⟩, ⟨357, true, (56363/250000)⟩, ⟨578, true, (86293/250000)⟩, ⟨134, true, (705513/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [30, 44, 49, 11, 50, 7], ⟨146, true, (268043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [31, 45, 50, 12, 49, 44, 41], ⟨156, true, (22119/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [30, 14, 15, 49, 19, 10, 9], ⟨347, true, (393067/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [31, 15, 16, 50, 52, 3, 2], ⟨467, true, (63747/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [31, 4, 46, 48, 8, 54, 52], ⟨126, true, (232159/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [32, 5, 47, 49, 12, 48], ⟨136, true, (174877/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,7, true⟩, [33, 6, 48, 50, 3, 11], ⟨367, true, (80327/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [34, 7, 49, 51, 33, 47], ⟨146, false, (313839/1000000)⟩⟩]
def state3 : List Endpoint := [⟨146, false, (313839/1000000)⟩, ⟨367, true, (80327/500000)⟩, ⟨136, true, (174877/500000)⟩, ⟨126, true, (232159/500000)⟩, ⟨467, true, (63747/500000)⟩, ⟨347, true, (393067/1000000)⟩, ⟨156, true, (22119/62500)⟩, ⟨146, true, (268043/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨146, false, (313839/1000000)⟩, ⟨367, true, (80327/500000)⟩, ⟨136, true, (174877/500000)⟩, ⟨126, true, (232159/500000)⟩, ⟨467, true, (63747/500000)⟩, ⟨156, true, (22119/62500)⟩, ⟨146, true, (268043/1000000)⟩, ⟨456, true, (142023/1000000)⟩, ⟨136, false, (78299/200000)⟩, ⟨135, false, (67639/100000)⟩, ⟨145, false, (294487/1000000)⟩, ⟨123, true, (186663/500000)⟩, ⟨345, true, (32361/100000)⟩, ⟨234, true, (186663/500000)⟩, ⟨456, false, (172051/1000000)⟩, ⟨236, false, (140381/500000)⟩, ⟨134, false, (15490313431/20000000000)⟩, ⟨345, false, (179025065931/500000000000)⟩, ⟨234, false, (233380566251/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨145, true, (11228895559/50000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (160260862717/250000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (319889/500000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 16, 25, 29, 31, 34, 35, 38, 42, 48, 49, 50, 51, 52, 55, 57, 58] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [17, 7, 22, 24, 9, 10], ⟨156, false, (401509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [17, 7, 3, 25, 14, 12], ⟨236, true, (53353/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [10, 21, 3, 23, 13, 5], ⟨127, true, (198983/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [11, 22, 4, 24, 12, 25], ⟨357, false, (20809/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [12, 23, 5, 25, 12], ⟨367, false, (41099/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [13, 24, 6, 26, 17, 25, 12], ⟨457, true, (54759/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,6, false⟩, [14, 25, 7, 27, 30, 6], ⟨467, false, (71321/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 26, 8, 28, 30, 12], ⟨157, true, (4727/20000)⟩⟩]
def state4 : List Endpoint := [⟨157, true, (4727/20000)⟩, ⟨467, false, (71321/500000)⟩, ⟨457, true, (54759/250000)⟩, ⟨367, false, (41099/200000)⟩, ⟨357, false, (20809/62500)⟩, ⟨127, true, (198983/1000000)⟩, ⟨236, true, (53353/250000)⟩, ⟨156, false, (401509/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 20, [12, 27], ⟨134, true, (45459/62500)⟩⟩, ⟨.polynomial 0, [7, 35, 33], ⟨234, true, (99853/250000)⟩⟩, ⟨.polynomial 21, [35, 7, 2], ⟨125, true, (528333/1000000)⟩⟩, ⟨.polynomial 1, [35, 33, 18], ⟨345, true, (328023/1000000)⟩⟩, ⟨.polynomial 22, [2, 35, 23, 0, 28], ⟨235, true, (122173/250000)⟩⟩, ⟨.polynomial 4, [4, 35, 37, 36, 30], ⟨136, true, (14217/40000)⟩⟩, ⟨.polynomial 6, [41, 38, 40, 5, 32], ⟨146, true, (34049/125000)⟩⟩, ⟨.polynomial 23, [26, 35, 4, 6, 24], ⟨124, true, (346043/500000)⟩⟩]
def state5 : List Endpoint := [⟨124, true, (346043/500000)⟩, ⟨146, true, (34049/125000)⟩, ⟨136, true, (14217/40000)⟩, ⟨235, true, (122173/250000)⟩, ⟨345, true, (328023/1000000)⟩, ⟨125, true, (528333/1000000)⟩, ⟨234, true, (99853/250000)⟩, ⟨134, true, (45459/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 24, [27, 21, 5, 2, 25], ⟨126, true, (236479/500000)⟩⟩, ⟨.polynomial 25, [28, 9, 6, 38, 26], ⟨127, true, (203093/1000000)⟩⟩, ⟨.polynomial 26, [9, 37, 39, 3, 26], ⟨147, true, (14843/62500)⟩⟩, ⟨.polynomial 27, [45, 5, 2, 43, 19], ⟨236, true, (122737/500000)⟩⟩, ⟨.polynomial 27, [46, 6, 3, 44, 35], ⟨146, true, (137197/500000)⟩⟩, ⟨.polynomial 27, [36, 21, 47, 7, 45], ⟨126, false, (592039/1000000)⟩⟩, ⟨.polynomial 28, [2, 27, 5, 44, 30], ⟨256, true, (66851/200000)⟩⟩, ⟨.polynomial 29, [47, 28, 45, 2, 31], ⟨456, true, (37313/250000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (37313/250000)⟩, ⟨256, true, (66851/200000)⟩, ⟨126, false, (592039/1000000)⟩, ⟨146, true, (137197/500000)⟩, ⟨236, true, (122737/500000)⟩, ⟨147, true, (14843/62500)⟩, ⟨127, true, (203093/1000000)⟩, ⟨126, true, (236479/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 30, [10, 49, 43, 11, 45, 1, 19], ⟨125, true, (53329/100000)⟩⟩, ⟨.polynomial 31, [45, 5, 0, 49, 9, 47, 33], ⟨245, true, (431903/1000000)⟩⟩, ⟨.polynomial 32, [18, 52, 8, 2, 51, 5, 19], ⟨125, true, (1091/2000)⟩⟩, ⟨.polynomial 33, [51, 0, 53, 50, 7, 47, 26], ⟨234, true, (51517/125000)⟩⟩, ⟨.polynomial 34, [0, 20, 19, 53, 39, 22, 24], ⟨124, true, (148267/200000)⟩⟩, ⟨.polynomial 35, [9, 55, 53], ⟨234, true, (215737/500000)⟩⟩, ⟨.polynomial 36, [4, 56, 44], ⟨256, true, (88213/250000)⟩⟩, ⟨.polynomial 37, [0, 9, 30], ⟨125, false, (80087/125000)⟩⟩]
def state7 : List Endpoint := [⟨125, false, (80087/125000)⟩, ⟨256, true, (88213/250000)⟩, ⟨234, true, (215737/500000)⟩, ⟨124, true, (148267/200000)⟩, ⟨234, true, (51517/125000)⟩, ⟨125, true, (1091/2000)⟩, ⟨245, true, (431903/1000000)⟩, ⟨125, true, (53329/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨125, false, (80087/125000)⟩, ⟨234, true, (215737/500000)⟩, ⟨124, true, (148267/200000)⟩, ⟨456, true, (37313/250000)⟩, ⟨236, true, (122737/500000)⟩, ⟨147, true, (14843/62500)⟩, ⟨127, true, (203093/1000000)⟩, ⟨134, true, (45459/62500)⟩, ⟨157, true, (4727/20000)⟩, ⟨134, false, (15490313431/20000000000)⟩, ⟨234, false, (233380566251/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 2, 3, 8, 12, 13, 14, 23, 24, 48, 50, 51, 53, 54, 56, 57, 58] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 13, [14, 13, 3], ⟨345, true, (83813/250000)⟩⟩, ⟨.polynomial 17, [2], ⟨123, true, (215737/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [12, 16, 18, 6, 0, 11], ⟨136, false, (37991/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [13, 17, 19, 7, 5, 10], ⟨146, true, (292627/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [4, 12, 10, 19, 5, 3, 11], ⟨347, true, (427661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,6, false⟩, [14, 10, 17, 0, 2, 1], ⟨167, false, (44691/500000)⟩⟩]
def state8 : List Endpoint := [⟨167, false, (44691/500000)⟩, ⟨347, true, (427661/1000000)⟩, ⟨146, true, (292627/1000000)⟩, ⟨136, false, (37991/100000)⟩, ⟨123, true, (215737/500000)⟩, ⟨345, true, (83813/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS hFPR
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  exact false_of_endpoints (index := areaIndex (1,6,7))
    (l := 17) (u := 0) (low := (93/1000)) (high := (44691/500000))
    hstate8 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : False := by
  have hbox := BoundsRmmmpmppmm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS hFPR
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS hFPR
  exact Stage2.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS hFPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmppmmp
