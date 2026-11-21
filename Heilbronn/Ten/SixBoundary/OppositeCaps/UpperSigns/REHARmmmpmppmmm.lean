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

/-! The scalar contradiction of the RE/HA route Rmmmpmppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmppmmm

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

def facts : List SFact := [Bracket.fact (6,9,8) true, Bracket.fact (6,9,3) true, Bracket.fact (1,6,8) false, Bracket.fact (7,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) false] ++ base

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
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) false hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (6,9,8) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (1,6,8) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨3, .hull 4, .central false, .hull 2, false, false⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨3, .hull 3, .central false, .hull 2, false, true⟩]) ht13 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨168, false, (419586125091/1000000000000)⟩, ⟨489, false, (81551858913/125000000000)⟩, ⟨148, false, (353652888097/500000000000)⟩, ⟨458, false, (166013617221/500000000000)⟩, ⟨145, false, (414471/1000000)⟩, ⟨139, false, (26307495437/40000000000)⟩, ⟨136, false, (114988453419/200000000000)⟩, ⟨135, false, (840731948731/1000000000000)⟩, ⟨349, false, (396238400871/500000000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨249, false, (874533/1000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨239, false, (148447/200000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨16, false, (633303607573/1000000000000)⟩, ⟨58, false, (21869/25000)⟩, ⟨48, false, (696401/1000000)⟩, ⟨45, false, (605247442119/1000000000000)⟩, ⟨39, false, (822781543/1000000000)⟩, ⟨36, false, (50511094687/100000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨34, false, (388849572693/500000000000)⟩, ⟨24, false, (633437815481/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (255405570143/1000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (20139763203/200000000000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨349, true, (62066443707/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (60903470659/250000000000)⟩, ⟨127, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨249, true, (6959670319/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨245, true, (123805581183/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (585529/1000000)⟩, ⟨34, true, (394752557881/1000000000000)⟩, ⟨28, true, (2369324761/25000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,8) false (419586125091/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 1 6 8 false
              [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((419586125091/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (81551858913/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((81551858913/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (353652888097/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((353652888097/500000000000))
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
    cap_seed hs (4,5,1) true (414471/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((414471/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (26307495437/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((26307495437/40000000000))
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
    cap_seed hs (3,5,1) true (840731948731/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((840731948731/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (396238400871/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((396238400871/500000000000))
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
    cap_seed hs (0,3,6) true (50511094687/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((50511094687/100000000000))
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
    cap_seed hs (0,2,4) true (633437815481/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((633437815481/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,5,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (20139763203/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-20139763203/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (79889961477/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-79889961477/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (60903470659/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-60903470659/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,2,8) true (2369324761/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppmm.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-2369324761/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,8) 6
def clause : Clause := [[(1,[458]), (-1,[456]), (-1,[568]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(-1,[35, 368]), (1,[36, 358]), (-1,[38, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,5,6⟩
def clause : Clause := [[(1,[234, 456]), (-1,[245, 346]), (-1,[246, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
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
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,5,6,8⟩
def clause : Clause := [[(-1,[245, 468]), (-1,[246, 458]), (1,[248, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,5,1,6,8⟩
def clause : Clause := [[(-1,[145, 468]), (1,[456, 148]), (-1,[458, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,4,6,8⟩
def clause : Clause := [[(-1,[345, 568]), (1,[356, 458]), (-1,[358, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨6,4,5,1,7⟩
def clause : Clause := [[(-1,[456, 167]), (1,[146, 567]), (-1,[467, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨6,4,5,1,8⟩
def clause : Clause := [[(1,[456, 168]), (-1,[146, 568]), (-1,[468, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨6,4,5,7,8⟩
def clause : Clause := [[(1,[456, 678]), (-1,[467, 568]), (-1,[468, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨8,3,5,1,6⟩
def clause : Clause := [[(1,[358, 168]), (-1,[138, 568]), (-1,[368, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 3 4 5 6 8
def clause : Clause := [[(-1,[456, 38]), (-1,[568, 34]), (-1,[468, 35]), (1,[458, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 3 0 4 5 7
def clause : Clause := [[(1,[45, 237]), (-1,[457, 23]), (-1,[57, 234]), (-1,[47, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 4 5 1 6 8
def clause : Clause := [[(-1,[156, 348]), (1,[168, 345]), (-1,[568, 134]), (-1,[158, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (-1,[568, 134]), (-1,[468, 135]), (1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(-1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 7 4 5 6 8
def clause : Clause := [[(-1,[456, 378]), (-1,[568, 347]), (-1,[468, 357]), (1,[458, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 5 3 1 6 7
def clause : Clause := [[(1,[136, 457]), (-1,[167, 345]), (-1,[367, 145]), (-1,[137, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(1,[356, 148]), (-1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(1,[124, 578]), (-1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 8 2 3 4 6
def clause : Clause := [[(-1,[234, 568]), (-1,[346, 258]), (-1,[246, 358]), (1,[236, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 8 3 4 6 7
def clause : Clause := [[(-1,[346, 578]), (-1,[467, 358]), (1,[367, 458]), (-1,[347, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (-1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 8 4 5 1 7
def clause : Clause := [[(-1,[145, 678]), (-1,[157, 468]), (-1,[147, 568]), (1,[457, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(-1,[245]), (1,[256]), (-1,[246]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,5,6,8)
def clause : Clause := [[(-1,[456]), (-1,[468]), (1,[458]), (-1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportQuad (5,4,8,3) [6] false 0
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [[(-1,[234, 137]), (-1,[123, 347]), (1,[237, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,2,1,6,8⟩
def clause : Clause := [[(-1,[123, 368]), (1,[236, 138]), (-1,[238, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [[(-1,[123, 145]), (1,[124, 135]), (-1,[125, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(-1,[346, 156]), (-1,[356, 146]), (1,[136, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(1,[356, 168]), (-1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 7 2 3 4 5
def clause : Clause := [[(-1,[234, 57]), (-1,[345, 27]), (1,[245, 37]), (-1,[235, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 7 3 5 6 8
def clause : Clause := [[(1,[356, 78]), (-1,[568, 37]), (-1,[368, 57]), (-1,[358, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(1,[136, 248]), (-1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 4 0 5 6 8
def clause : Clause := [[(-1,[56, 348]), (-1,[568, 34]), (1,[68, 345]), (-1,[58, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (-1,[568, 13]), (-1,[68, 135]), (1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 6 0 2 4 5
def clause : Clause := [[(-1,[24, 356]), (1,[245, 36]), (-1,[45, 236]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 5 7 0 2 3 4
def clause : Clause := [[(-1,[23, 457]), (-1,[234, 57]), (-1,[34, 257]), (1,[24, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 5 7 0 2 3 6
def clause : Clause := [[(-1,[23, 567]), (-1,[236, 57]), (-1,[36, 257]), (1,[26, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 5 7 3 1 6 8
def clause : Clause := [[(1,[136, 578]), (-1,[168, 357]), (-1,[368, 157]), (-1,[138, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 5 8 0 3 4 6
def clause : Clause := [[(-1,[34, 568]), (-1,[346, 58]), (-1,[46, 358]), (1,[36, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 5 8 3 4 1 6
def clause : Clause := [[(-1,[134, 568]), (-1,[146, 358]), (1,[136, 458]), (-1,[346, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 8 2 3 4 5
def clause : Clause := [[(-1,[234, 568]), (1,[345, 268]), (-1,[245, 368]), (-1,[235, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.supportPent (0,2,3,8,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨4,0,2,3,6⟩
def clause : Clause := [[(-1,[24, 346]), (-1,[34, 246]), (1,[46, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(-1,[35, 568]), (-1,[56, 358]), (1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(-1,[235, 145]), (1,[245, 135]), (-1,[125, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(-1,[235, 156]), (-1,[125, 356]), (1,[256, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(-1,[123, 156]), (-1,[125, 136]), (1,[126, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨1,2,3,6,8⟩
def clause : Clause := [[(-1,[123, 168]), (-1,[126, 138]), (1,[128, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨1,3,5,6,8⟩
def clause : Clause := [[(-1,[135, 168]), (1,[136, 158]), (-1,[138, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [[(1,[36, 456]), (-1,[46, 356]), (-1,[56, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (-1,[56, 368]), (1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(-1,[346, 168]), (1,[136, 468]), (-1,[368, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨8,0,2,3,6⟩
def clause : Clause := [[(-1,[28, 368]), (1,[38, 268]), (-1,[68, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 3 4 5 6 8
def clause : Clause := [[(-1,[456, 238]), (-1,[568, 234]), (-1,[468, 235]), (1,[458, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 4 3 5 6 8
def clause : Clause := [[(1,[356, 248]), (-1,[568, 234]), (-1,[368, 245]), (-1,[358, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(1,[136, 258]), (-1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 3 4 2 5 6 8
def clause : Clause := [[(-1,[256, 348]), (-1,[568, 234]), (1,[268, 345]), (-1,[258, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (-1,[568, 123]), (-1,[268, 135]), (1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 1 7 2 3 4 6
def clause : Clause := [[(-1,[234, 167]), (-1,[346, 127]), (-1,[246, 137]), (1,[236, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(-1,[135, 568]), (1,[356, 158]), (-1,[358, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨6,2,3,5,8⟩
def clause : Clause := [[(-1,[236, 568]), (-1,[256, 368]), (1,[268, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨6,3,4,5,8⟩
def clause : Clause := [[(-1,[346, 568]), (1,[356, 468]), (-1,[368, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨8,2,3,1,6⟩
def clause : Clause := [[(-1,[238, 168]), (-1,[128, 368]), (1,[268, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨8,2,4,5,6⟩
def clause : Clause := [[(-1,[248, 568]), (-1,[258, 468]), (1,[268, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨8,2,4,1,6⟩
def clause : Clause := [[(-1,[248, 168]), (-1,[128, 468]), (1,[268, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (-1,[167, 235]), (1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 2 1 4 5 6 8
def clause : Clause := [[(-1,[456, 128]), (-1,[568, 124]), (-1,[468, 125]), (1,[458, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 2 6 4 5 1 8
def clause : Clause := [[(-1,[145, 268]), (-1,[158, 246]), (1,[148, 256]), (-1,[458, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 2 8 3 4 5 6
def clause : Clause := [[(1,[345, 268]), (1,[456, 238]), (-1,[356, 248]), (-1,[346, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [[(-1,[135, 268]), (-1,[156, 238]), (1,[136, 258]), (-1,[356, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (5,4,8,3) [6] false 0 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C55.terms (by simpa [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.1
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have h := p.upper_area.2
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hO := p.occupied_ear 3 0 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 60, 50], ⟨236, false, (423851/1000000)⟩⟩, ⟨.polynomial 1, [4, 35, 31], ⟨456, false, (36507/250000)⟩⟩, ⟨.polynomial 2, [75, 71, 74, 72, 23], ⟨37, true, (75313/500000)⟩⟩, ⟨.polynomial 3, [81, 64, 79, 67, 29], ⟨123, true, (7933/62500)⟩⟩, ⟨.polynomial 4, [82, 56, 76, 68, 29], ⟨235, true, (121711/500000)⟩⟩, ⟨.polynomial 5, [77, 47, 76, 50, 28], ⟨358, true, (124929/1000000)⟩⟩, ⟨.polynomial 6, [2, 54, 69, 57, 23], ⟨138, true, (31297/250000)⟩⟩, ⟨.polynomial 7, [69, 57, 67, 59, 5], ⟨234, true, (335379/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (335379/1000000)⟩, ⟨138, true, (31297/250000)⟩, ⟨358, true, (124929/1000000)⟩, ⟨235, true, (121711/500000)⟩, ⟨123, true, (7933/62500)⟩, ⟨37, true, (75313/500000)⟩, ⟨456, false, (36507/250000)⟩, ⟨236, false, (423851/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 45, 70, 56, 18], ⟨248, true, (281319/1000000)⟩⟩, ⟨.polynomial 9, [70, 59, 69, 60, 26], ⟨146, true, (195123/1000000)⟩⟩, ⟨.polynomial 10, [70, 57, 69, 60, 27], ⟨469, true, (10039/100000)⟩⟩, ⟨.polynomial 11, [72, 48, 2, 50, 13], ⟨245, true, (147257/500000)⟩⟩, ⟨.polynomial 12, [0, 46, 72, 49, 10], ⟨248, true, (1461/4000)⟩⟩, ⟨.polynomial 13, [64, 50, 61, 52, 15], ⟨345, true, (7369/25000)⟩⟩, ⟨.polynomial 13, [65, 51, 62, 53, 24], ⟨148, true, (100603/200000)⟩⟩, ⟨.polynomial 14, [54, 49, 52, 5, 17], ⟨456, true, (3919/40000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (3919/40000)⟩, ⟨148, true, (100603/200000)⟩, ⟨345, true, (7369/25000)⟩, ⟨248, true, (1461/4000)⟩, ⟨245, true, (147257/500000)⟩, ⟨469, true, (10039/100000)⟩, ⟨146, true, (195123/1000000)⟩, ⟨248, true, (281319/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [14, 18, 55, 50, 53], ⟨146, false, (316943/1000000)⟩⟩, ⟨.polynomial 15, [63, 54, 11, 56, 27], ⟨158, true, (442307/1000000)⟩⟩, ⟨.polynomial 16, [4, 49, 64, 54, 22], ⟨359, true, (197521/1000000)⟩⟩, ⟨.polynomial 17, [5, 49, 13, 3, 22], ⟨356, true, (4777/40000)⟩⟩, ⟨.polynomial 18, [71, 51, 63, 59, 27], ⟨149, true, (2028/15625)⟩⟩, ⟨.polynomial 19, [72, 49, 65, 11, 27], ⟨147, true, (7191/50000)⟩⟩, ⟨.polynomial 20, [68, 50, 66, 54, 28], ⟨157, true, (5441/40000)⟩⟩, ⟨.polynomial 21, [22, 21, 83, 3, 73], ⟨256, false, (68263/125000)⟩⟩]
def state2 : List Endpoint := [⟨256, false, (68263/125000)⟩, ⟨157, true, (5441/40000)⟩, ⟨147, true, (7191/50000)⟩, ⟨149, true, (2028/15625)⟩, ⟨356, true, (4777/40000)⟩, ⟨359, true, (197521/1000000)⟩, ⟨158, true, (442307/1000000)⟩, ⟨146, false, (316943/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [8, 52, 59, 56, 7], ⟨567, true, (103691/1000000)⟩⟩, ⟨.polynomial 23, [15, 55, 59, 57, 25], ⟨456, true, (49929/500000)⟩⟩, ⟨.polynomial 24, [61, 56, 60, 1, 24], ⟨678, true, (25053/200000)⟩⟩, ⟨.polynomial 25, [20, 57, 69, 9, 27], ⟨358, true, (125783/1000000)⟩⟩, ⟨.polynomial 26, [2, 99, 58, 101, 62, 100, 31], ⟨36, true, (18909/62500)⟩⟩, ⟨.polynomial 27, [67, 107, 98, 21, 99, 24, 50], ⟨237, true, (104409/1000000)⟩⟩, ⟨.polynomial 28, [16, 84, 69, 93, 76, 17, 39], ⟨258, true, (178841/500000)⟩⟩, ⟨.polynomial 29, [63, 79, 61, 82, 13, 81, 31], ⟨345, true, (77117/250000)⟩⟩]
def state3 : List Endpoint := [⟨345, true, (77117/250000)⟩, ⟨258, true, (178841/500000)⟩, ⟨237, true, (104409/1000000)⟩, ⟨36, true, (18909/62500)⟩, ⟨358, true, (125783/1000000)⟩, ⟨678, true, (25053/200000)⟩, ⟨456, true, (49929/500000)⟩, ⟨567, true, (103691/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [6, 25, 62, 83, 66, 78, 35], ⟨136, true, (396043/1000000)⟩⟩, ⟨.polynomial 31, [21, 73, 69, 3, 89, 82, 45], ⟨357, true, (131431/1000000)⟩⟩, ⟨.polynomial 32, [8, 75, 64, 83, 68, 0, 37], ⟨367, true, (14293/100000)⟩⟩, ⟨.polynomial 33, [63, 3, 0, 74, 79, 9, 41], ⟨457, true, (10577/100000)⟩⟩, ⟨.polynomial 34, [66, 87, 78, 75, 8, 26, 38], ⟨356, true, (73479/500000)⟩⟩, ⟨.polynomial 35, [115, 11, 109, 97, 114, 87, 53], ⟨46, true, (24167/200000)⟩⟩, ⟨.polynomial 36, [115, 71, 7, 108, 112, 2, 57], ⟨247, true, (138471/1000000)⟩⟩, ⟨.polynomial 37, [24, 96, 93, 3, 26, 16, 53], ⟨578, true, (141989/1000000)⟩⟩]
def state4 : List Endpoint := [⟨578, true, (141989/1000000)⟩, ⟨247, true, (138471/1000000)⟩, ⟨46, true, (24167/200000)⟩, ⟨356, true, (73479/500000)⟩, ⟨457, true, (10577/100000)⟩, ⟨367, true, (14293/100000)⟩, ⟨357, true, (131431/1000000)⟩, ⟨136, true, (396043/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨578, true, (141989/1000000)⟩, ⟨247, true, (138471/1000000)⟩, ⟨46, true, (24167/200000)⟩, ⟨356, true, (73479/500000)⟩, ⟨136, true, (396043/1000000)⟩, ⟨258, true, (178841/500000)⟩, ⟨36, true, (18909/62500)⟩, ⟨358, true, (125783/1000000)⟩, ⟨678, true, (25053/200000)⟩, ⟨456, true, (49929/500000)⟩, ⟨256, false, (68263/125000)⟩, ⟨157, true, (5441/40000)⟩, ⟨147, true, (7191/50000)⟩, ⟨149, true, (2028/15625)⟩, ⟨359, true, (197521/1000000)⟩, ⟨469, true, (10039/100000)⟩, ⟨146, true, (195123/1000000)⟩, ⟨234, true, (335379/1000000)⟩, ⟨138, true, (31297/250000)⟩, ⟨37, true, (75313/500000)⟩, ⟨456, false, (36507/250000)⟩, ⟨236, false, (423851/1000000)⟩, ⟨168, false, (419586125091/1000000000000)⟩, ⟨489, false, (81551858913/125000000000)⟩, ⟨148, false, (353652888097/500000000000)⟩, ⟨458, false, (166013617221/500000000000)⟩, ⟨139, false, (26307495437/40000000000)⟩, ⟨135, false, (840731948731/1000000000000)⟩, ⟨349, false, (396238400871/500000000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨249, false, (874533/1000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨239, false, (148447/200000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨16, false, (633303607573/1000000000000)⟩, ⟨48, false, (696401/1000000)⟩, ⟨45, false, (605247442119/1000000000000)⟩, ⟨39, false, (822781543/1000000000)⟩, ⟨36, false, (50511094687/100000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (585529/1000000)⟩, ⟨28, true, (2369324761/25000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 7, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 29, 30, 32, 33, 37, 38, 39, 40, 41, 42, 43, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 74, 75, 76, 79, 80, 82, 83, 84, 86, 88, 89, 90, 91, 93, 95, 96, 97, 98, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [17, 47, 60, 5, 67, 7, 25], ⟨236, true, (57339/250000)⟩⟩, ⟨.polynomial 39, [61, 1, 51, 8, 60, 48, 26], ⟨367, true, (153149/1000000)⟩⟩, ⟨.polynomial 40, [54, 56, 59, 51, 63, 49, 24], ⟨345, true, (159509/500000)⟩⟩, ⟨.polynomial 40, [55, 57, 60, 52, 64, 50, 33], ⟨168, true, (64591/200000)⟩⟩, ⟨.polynomial 41, [56, 12, 15, 53, 16, 51, 26], ⟨457, true, (3429/31250)⟩⟩, ⟨.polynomial 42, [2, 49, 57, 58, 66, 51, 32], ⟨479, true, (32433/250000)⟩⟩, ⟨.polynomial 43, [12, 8, 66], ⟨34, true, (516379/1000000)⟩⟩, ⟨.polynomial 44, [82, 81, 2], ⟨45, true, (18483/62500)⟩⟩]
def state5 : List Endpoint := [⟨45, true, (18483/62500)⟩, ⟨34, true, (516379/1000000)⟩, ⟨479, true, (32433/250000)⟩, ⟨457, true, (3429/31250)⟩, ⟨168, true, (64591/200000)⟩, ⟨345, true, (159509/500000)⟩, ⟨367, true, (153149/1000000)⟩, ⟨236, true, (57339/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [83, 81, 20], ⟨14, true, (16491/50000)⟩⟩, ⟨.polynomial 46, [84, 79, 3], ⟨49, true, (78933/250000)⟩⟩, ⟨.polynomial 47, [9, 77, 70], ⟨234, true, (103839/250000)⟩⟩, ⟨.polynomial 48, [78, 21, 31], ⟨245, false, (149783/250000)⟩⟩, ⟨.polynomial 49, [72, 15, 21], ⟨345, true, (42477/125000)⟩⟩, ⟨.polynomial 50, [73, 11, 63], ⟨347, true, (339149/1000000)⟩⟩, ⟨.polynomial 51, [23, 63, 61], ⟨458, true, (142929/500000)⟩⟩, ⟨.polynomial 52, [31, 64, 11], ⟨148, true, (305539/500000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (305539/500000)⟩, ⟨458, true, (142929/500000)⟩, ⟨347, true, (339149/1000000)⟩, ⟨345, true, (42477/125000)⟩, ⟨245, false, (149783/250000)⟩, ⟨234, true, (103839/250000)⟩, ⟨49, true, (78933/250000)⟩, ⟨14, true, (16491/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 52, [32, 40, 65], ⟨168, false, (419183/1000000)⟩⟩, ⟨.polynomial 53, [4, 42], ⟨358, true, (65321/500000)⟩⟩, ⟨.polynomial 54, [4, 48], ⟨357, true, (201741/1000000)⟩⟩, ⟨.polynomial 55, [8], ⟨123, true, (103839/250000)⟩⟩, ⟨.polynomial 56, [81], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 57, [8], ⟨135, false, (82523/125000)⟩⟩, ⟨.polynomial 58, [], ⟨23, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 4, 97, 42, 95, 78, 71], ⟨179, true, (28267/250000)⟩⟩]
def state7 : List Endpoint := [⟨179, true, (28267/250000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (82523/125000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (103839/250000)⟩, ⟨357, true, (201741/1000000)⟩, ⟨358, true, (65321/500000)⟩, ⟨168, false, (419183/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [65, 77, 94, 43, 16, 11, 75], ⟨457, true, (35953/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,3, false⟩, [65, 0, 99, 100, 18, 102], ⟨37, true, (84657/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [64, 71, 97, 99, 16, 39, 41], ⟨479, true, (13633/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 87, 94, 26, 106, 1, 102], ⟨67, true, (104637/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,8, true⟩, [65, 88, 95, 27, 106, 104, 67], ⟨68, false, (45537/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,8, true⟩, [66, 89, 96, 28, 98, 62], ⟨268, false, (51137/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [67, 90, 97, 29, 10, 59], ⟨136, false, (520619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [68, 91, 98, 30, 97, 88, 83], ⟨156, true, (260551/1000000)⟩⟩]
def state8 : List Endpoint := [⟨156, true, (260551/1000000)⟩, ⟨136, false, (520619/1000000)⟩, ⟨268, false, (51137/125000)⟩, ⟨68, false, (45537/100000)⟩, ⟨67, true, (104637/1000000)⟩, ⟨479, true, (13633/100000)⟩, ⟨37, true, (84657/500000)⟩, ⟨457, true, (35953/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨156, true, (260551/1000000)⟩, ⟨136, false, (520619/1000000)⟩, ⟨268, false, (51137/125000)⟩, ⟨68, false, (45537/100000)⟩, ⟨67, true, (104637/1000000)⟩, ⟨479, true, (13633/100000)⟩, ⟨179, true, (28267/250000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (82523/125000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (103839/250000)⟩, ⟨357, true, (201741/1000000)⟩, ⟨358, true, (65321/500000)⟩, ⟨168, false, (419183/1000000)⟩, ⟨148, true, (305539/500000)⟩, ⟨458, true, (142929/500000)⟩, ⟨345, true, (42477/125000)⟩, ⟨245, false, (149783/250000)⟩, ⟨234, true, (103839/250000)⟩, ⟨14, true, (16491/50000)⟩, ⟨34, true, (516379/1000000)⟩, ⟨168, true, (64591/200000)⟩, ⟨236, true, (57339/250000)⟩, ⟨247, true, (138471/1000000)⟩, ⟨46, true, (24167/200000)⟩, ⟨356, true, (73479/500000)⟩, ⟨136, true, (396043/1000000)⟩, ⟨456, true, (49929/500000)⟩, ⟨157, true, (5441/40000)⟩, ⟨147, true, (7191/50000)⟩, ⟨359, true, (197521/1000000)⟩, ⟨146, true, (195123/1000000)⟩, ⟨138, true, (31297/250000)⟩, ⟨456, false, (36507/250000)⟩, ⟨236, false, (423851/1000000)⟩, ⟨489, false, (81551858913/125000000000)⟩, ⟨148, false, (353652888097/500000000000)⟩, ⟨458, false, (166013617221/500000000000)⟩, ⟨139, false, (26307495437/40000000000)⟩, ⟨349, false, (396238400871/500000000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨125, false, (384896803979/500000000000)⟩, ⟨249, false, (874533/1000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨239, false, (148447/200000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨48, false, (696401/1000000)⟩, ⟨36, false, (50511094687/100000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (197423321399/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (585529/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 28, 31, 33, 34, 35, 36, 41, 43, 44, 46, 48, 50, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 74, 75, 77, 79, 80, 81, 83, 84, 85, 86, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 106, 107, 108, 109, 112, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [48, 63, 70, 22, 67, 30, 56], ⟨569, true, (137303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 30, 67, 24, 68, 57, 55], ⟨579, true, (62037/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [45, 7, 67, 25, 80, 21, 75], ⟨17, true, (14773/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [45, 31, 69, 71, 21, 19, 67], ⟨347, true, (395953/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [46, 32, 70, 72, 26, 29, 30], ⟨367, true, (19161/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [47, 33, 71, 73, 77, 17, 37], ⟨378, true, (25359/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [48, 34, 72, 74, 76, 33, 37], ⟨467, true, (53083/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [48, 34, 32, 70, 17, 78, 76], ⟨126, true, (467397/1000000)⟩⟩]
def state9 : List Endpoint := [⟨126, true, (467397/1000000)⟩, ⟨467, true, (53083/500000)⟩, ⟨378, true, (25359/250000)⟩, ⟨367, true, (19161/100000)⟩, ⟨347, true, (395953/1000000)⟩, ⟨17, true, (14773/125000)⟩, ⟨579, true, (62037/500000)⟩, ⟨569, true, (137303/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, false⟩, [48, 39, 34, 71, 49, 69], ⟨356, false, (103767/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 37, 69, 20, 89, 88, 87], ⟨27, true, (119201/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 62, 5, 70, 20, 2], ⟨127, true, (157689/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 63, 6, 71, 19, 36], ⟨357, false, (398071/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [13, 64, 7, 72, 28, 69, 39], ⟨457, true, (20597/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 65, 8, 73, 77, 44], ⟨147, true, (158827/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 66, 9, 74, 75, 14], ⟨157, true, (75569/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [53, 21, 73, 75, 40, 15, 14], ⟨567, true, (15639/100000)⟩⟩]
def state10 : List Endpoint := [⟨567, true, (15639/100000)⟩, ⟨157, true, (75569/500000)⟩, ⟨147, true, (158827/1000000)⟩, ⟨457, true, (20597/125000)⟩, ⟨357, false, (398071/1000000)⟩, ⟨127, true, (157689/1000000)⟩, ⟨27, true, (119201/1000000)⟩, ⟨356, false, (103767/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [53, 69, 71, 43, 36, 93, 92], ⟨36, true, (349543/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [54, 70, 72, 44, 81, 78, 49], ⟨136, true, (413451/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [55, 71, 73, 45, 14, 29, 12], ⟨367, true, (26503/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 4,1, true⟩, [56, 72, 74, 46, 76, 55], ⟨146, false, (266323/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [56, 41, 75, 51, 38, 30, 92], ⟨236, true, (70643/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 4,5, false⟩, [57, 42, 76, 52, 78, 36], ⟨456, true, (99867/1000000)⟩⟩, ⟨.polynomial 59, [15, 74], ⟨134, true, (22063/31250)⟩⟩, ⟨.polynomial 60, [13, 97, 91], ⟨25, true, (305201/1000000)⟩⟩]
def state11 : List Endpoint := [⟨25, true, (305201/1000000)⟩, ⟨134, true, (22063/31250)⟩, ⟨456, true, (99867/1000000)⟩, ⟨236, true, (70643/250000)⟩, ⟨146, false, (266323/1000000)⟩, ⟨367, true, (26503/125000)⟩, ⟨136, true, (413451/1000000)⟩, ⟨36, true, (349543/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [7, 48, 87], ⟨34, true, (281689/500000)⟩⟩, ⟨.polynomial 62, [100, 99, 12], ⟨45, true, (43847/125000)⟩⟩, ⟨.polynomial 63, [101, 23, 12], ⟨14, true, (370011/1000000)⟩⟩, ⟨.polynomial 64, [101, 31, 11], ⟨56, true, (354027/1000000)⟩⟩, ⟨.polynomial 0, [7, 98, 91], ⟨234, true, (117143/250000)⟩⟩, ⟨.polynomial 65, [97, 18, 14], ⟨125, true, (401827/1000000)⟩⟩, ⟨.polynomial 66, [98, 95, 28], ⟨259, true, (155037/500000)⟩⟩, ⟨.polynomial 67, [94, 56, 9], ⟨345, true, (13593/40000)⟩⟩]
def state12 : List Endpoint := [⟨345, true, (13593/40000)⟩, ⟨259, true, (155037/500000)⟩, ⟨125, true, (401827/1000000)⟩, ⟨234, true, (117143/250000)⟩, ⟨56, true, (354027/1000000)⟩, ⟨14, true, (370011/1000000)⟩, ⟨45, true, (43847/125000)⟩, ⟨34, true, (281689/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨345, true, (13593/40000)⟩, ⟨259, true, (155037/500000)⟩, ⟨125, true, (401827/1000000)⟩, ⟨234, true, (117143/250000)⟩, ⟨56, true, (354027/1000000)⟩, ⟨14, true, (370011/1000000)⟩, ⟨45, true, (43847/125000)⟩, ⟨34, true, (281689/500000)⟩, ⟨25, true, (305201/1000000)⟩, ⟨134, true, (22063/31250)⟩, ⟨456, true, (99867/1000000)⟩, ⟨146, false, (266323/1000000)⟩, ⟨367, true, (26503/125000)⟩, ⟨136, true, (413451/1000000)⟩, ⟨567, true, (15639/100000)⟩, ⟨157, true, (75569/500000)⟩, ⟨457, true, (20597/125000)⟩, ⟨357, false, (398071/1000000)⟩, ⟨127, true, (157689/1000000)⟩, ⟨27, true, (119201/1000000)⟩, ⟨356, false, (103767/500000)⟩, ⟨126, true, (467397/1000000)⟩, ⟨467, true, (53083/500000)⟩, ⟨17, true, (14773/125000)⟩, ⟨579, true, (62037/500000)⟩, ⟨156, true, (260551/1000000)⟩, ⟨136, false, (520619/1000000)⟩, ⟨268, false, (51137/125000)⟩, ⟨68, false, (45537/100000)⟩, ⟨67, true, (104637/1000000)⟩, ⟨179, true, (28267/250000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (82523/125000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (103839/250000)⟩, ⟨168, false, (419183/1000000)⟩, ⟨148, true, (305539/500000)⟩, ⟨245, false, (149783/250000)⟩, ⟨168, true, (64591/200000)⟩, ⟨356, true, (73479/500000)⟩, ⟨456, false, (36507/250000)⟩, ⟨236, false, (423851/1000000)⟩, ⟨489, false, (81551858913/125000000000)⟩, ⟨148, false, (353652888097/500000000000)⟩, ⟨458, false, (166013617221/500000000000)⟩, ⟨349, false, (396238400871/500000000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨249, false, (874533/1000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨239, false, (148447/200000)⟩, ⟨235, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨48, false, (696401/1000000)⟩, ⟨36, false, (50511094687/100000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (585529/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 29, 30, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 45, 46, 49, 53, 57, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 100, 102, 103, 104, 105, 106, 107, 109, 110, 112] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [68, 12, 22], ⟨347, true, (41119/100000)⟩⟩, ⟨.polynomial 69, [66, 64, 31], ⟨139, true, (74767/250000)⟩⟩, ⟨.polynomial 1, [12, 62, 60], ⟨458, true, (285867/1000000)⟩⟩, ⟨.polynomial 70, [82, 9, 11, 10, 59], ⟨24, true, (237333/1000000)⟩⟩, ⟨.polynomial 71, [83, 71, 11, 77, 57], ⟨38, true, (20019/200000)⟩⟩, ⟨.polynomial 72, [8, 71, 39, 5, 51], ⟨235, true, (247263/500000)⟩⟩, ⟨.polynomial 73, [9, 71, 40, 5, 52], ⟨237, true, (63783/250000)⟩⟩, ⟨.polynomial 74, [41, 71, 80, 20, 48], ⟨138, true, (90927/500000)⟩⟩]
def state13 : List Endpoint := [⟨138, true, (90927/500000)⟩, ⟨237, true, (63783/250000)⟩, ⟨235, true, (247263/500000)⟩, ⟨38, true, (20019/200000)⟩, ⟨24, true, (237333/1000000)⟩, ⟨458, true, (285867/1000000)⟩, ⟨139, true, (74767/250000)⟩, ⟨347, true, (41119/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [74, 72, 47, 0, 34], ⟨358, true, (19491/125000)⟩⟩, ⟨.polynomial 9, [81, 77, 80, 18, 62], ⟨146, true, (39391/200000)⟩⟩, ⟨.polynomial 76, [13, 46, 82, 77, 56], ⟨248, true, (202797/500000)⟩⟩, ⟨.polynomial 11, [83, 8, 0, 73, 54], ⟨245, true, (20517/62500)⟩⟩, ⟨.polynomial 77, [89, 9, 18, 3, 59], ⟨58, true, (535813/1000000)⟩⟩, ⟨.polynomial 15, [79, 10, 4, 75, 60], ⟨158, true, (463959/1000000)⟩⟩, ⟨.polynomial 16, [14, 73, 80, 75, 47], ⟨359, true, (56247/200000)⟩⟩, ⟨.polynomial 78, [93, 24, 20, 49, 65], ⟨13, true, (254803/1000000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (254803/1000000)⟩, ⟨359, true, (56247/200000)⟩, ⟨158, true, (463959/1000000)⟩, ⟨58, true, (535813/1000000)⟩, ⟨245, true, (20517/62500)⟩, ⟨248, true, (202797/500000)⟩, ⟨146, true, (39391/200000)⟩, ⟨358, true, (19491/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [66, 48, 50, 78, 25], ⟨125, false, (8887/12500)⟩⟩, ⟨.polynomial 18, [26, 76, 15, 79, 49], ⟨149, true, (171837/1000000)⟩⟩, ⟨.polynomial 19, [27, 75, 83, 8, 44], ⟨147, true, (1613/10000)⟩⟩, ⟨.polynomial 21, [60, 59, 90, 58, 87], ⟨256, false, (518571/1000000)⟩⟩, ⟨.polynomial 80, [91, 33, 41, 88, 31], ⟨236, true, (38449/125000)⟩⟩, ⟨.polynomial 81, [89, 46, 60, 11, 47], ⟨456, true, (51069/500000)⟩⟩, ⟨.polynomial 82, [35, 80, 86, 47, 57], ⟨356, true, (74767/500000)⟩⟩, ⟨.polynomial 26, [1, 18, 81, 30, 83, 100, 67], ⟨36, true, (352597/1000000)⟩⟩]
def state15 : List Endpoint := [⟨36, true, (352597/1000000)⟩, ⟨356, true, (74767/500000)⟩, ⟨456, true, (51069/500000)⟩, ⟨236, true, (38449/125000)⟩, ⟨256, false, (518571/1000000)⟩, ⟨147, true, (1613/10000)⟩, ⟨149, true, (171837/1000000)⟩, ⟨125, false, (8887/12500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 83, [27, 99, 24, 43, 18, 100, 61], ⟨37, true, (108553/500000)⟩⟩, ⟨.polynomial 84, [83, 0, 89, 100, 16, 54, 45], ⟨78, true, (108791/500000)⟩⟩, ⟨.polynomial 85, [64, 29, 90, 98, 18, 97, 52], ⟨248, true, (427749/1000000)⟩⟩, ⟨.polynomial 86, [27, 48, 89, 6, 93, 98, 73], ⟨256, true, (15617/50000)⟩⟩, ⟨.polynomial 87, [32, 95, 86, 35, 15, 96, 75], ⟨68, true, (81519/250000)⟩⟩, ⟨.polynomial 88, [37, 94, 99, 13, 104, 63, 61], ⟨27, true, (68699/500000)⟩⟩, ⟨.polynomial 89, [34, 22, 88, 14, 1, 96, 56], ⟨58, true, (535909/1000000)⟩⟩, ⟨.polynomial 90, [19, 96, 47, 65, 101, 40, 63], ⟨247, true, (249369/1000000)⟩⟩]
def state16 : List Endpoint := [⟨247, true, (249369/1000000)⟩, ⟨58, true, (535909/1000000)⟩, ⟨27, true, (68699/500000)⟩, ⟨68, true, (81519/250000)⟩, ⟨256, true, (15617/50000)⟩, ⟨248, true, (427749/1000000)⟩, ⟨78, true, (108791/500000)⟩, ⟨37, true, (108553/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 91, [20, 24, 29, 66, 5, 98, 78], ⟨258, true, (510453/1000000)⟩⟩, ⟨.polynomial 92, [29, 10, 39, 12, 41, 101, 88], ⟨245, true, (340061/1000000)⟩⟩, ⟨.polynomial 34, [92, 43, 98, 96, 25, 24, 77], ⟨356, true, (78629/500000)⟩⟩, ⟨.polynomial 35, [114, 13, 112, 106, 43, 103, 87], ⟨46, true, (124403/1000000)⟩⟩, ⟨.polynomial 93, [102, 107, 38, 104, 70, 14, 47], ⟨235, true, (252039/500000)⟩⟩, ⟨.polynomial 94, [116, 53, 40, 112, 44, 107, 54], ⟨24, true, (279587/1000000)⟩⟩, ⟨.polynomial 95, [117, 52, 17, 113, 14, 108, 55], ⟨26, true, (95387/500000)⟩⟩, ⟨.polynomial 96, [42, 54, 48, 109, 73, 55, 89], ⟨357, true, (59511/250000)⟩⟩]
def state17 : List Endpoint := [⟨357, true, (59511/250000)⟩, ⟨26, true, (95387/500000)⟩, ⟨24, true, (279587/1000000)⟩, ⟨235, true, (252039/500000)⟩, ⟨46, true, (124403/1000000)⟩, ⟨356, true, (78629/500000)⟩, ⟨245, true, (340061/1000000)⟩, ⟨258, true, (510453/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨357, true, (59511/250000)⟩, ⟨26, true, (95387/500000)⟩, ⟨24, true, (279587/1000000)⟩, ⟨235, true, (252039/500000)⟩, ⟨46, true, (124403/1000000)⟩, ⟨356, true, (78629/500000)⟩, ⟨245, true, (340061/1000000)⟩, ⟨258, true, (510453/1000000)⟩, ⟨247, true, (249369/1000000)⟩, ⟨58, true, (535909/1000000)⟩, ⟨27, true, (68699/500000)⟩, ⟨256, true, (15617/50000)⟩, ⟨78, true, (108791/500000)⟩, ⟨37, true, (108553/500000)⟩, ⟨456, true, (51069/500000)⟩, ⟨256, false, (518571/1000000)⟩, ⟨147, true, (1613/10000)⟩, ⟨149, true, (171837/1000000)⟩, ⟨125, false, (8887/12500)⟩, ⟨359, true, (56247/200000)⟩, ⟨158, true, (463959/1000000)⟩, ⟨146, true, (39391/200000)⟩, ⟨358, true, (19491/125000)⟩, ⟨138, true, (90927/500000)⟩, ⟨237, true, (63783/250000)⟩, ⟨38, true, (20019/200000)⟩, ⟨139, true, (74767/250000)⟩, ⟨347, true, (41119/100000)⟩, ⟨345, true, (13593/40000)⟩, ⟨259, true, (155037/500000)⟩, ⟨125, true, (401827/1000000)⟩, ⟨234, true, (117143/250000)⟩, ⟨34, true, (281689/500000)⟩, ⟨134, true, (22063/31250)⟩, ⟨567, true, (15639/100000)⟩, ⟨157, true, (75569/500000)⟩, ⟨127, true, (157689/1000000)⟩, ⟨467, true, (53083/500000)⟩, ⟨17, true, (14773/125000)⟩, ⟨579, true, (62037/500000)⟩, ⟨136, false, (520619/1000000)⟩, ⟨268, false, (51137/125000)⟩, ⟨68, false, (45537/100000)⟩, ⟨179, true, (28267/250000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (82523/125000)⟩, ⟨168, true, (64591/200000)⟩, ⟨456, false, (36507/250000)⟩, ⟨236, false, (423851/1000000)⟩, ⟨489, false, (81551858913/125000000000)⟩, ⟨148, false, (353652888097/500000000000)⟩, ⟨458, false, (166013617221/500000000000)⟩, ⟨349, false, (396238400871/500000000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨249, false, (874533/1000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨239, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨48, false, (696401/1000000)⟩, ⟨36, false, (50511094687/100000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (585529/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 20, 21, 22, 23, 25, 26, 30, 31, 32, 33, 35, 38, 39, 40, 41, 42, 43, 47, 49, 54, 55, 58, 62, 63, 64, 66, 67, 68, 70, 71, 72, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 97, [46, 0, 70, 35, 23, 34, 40], ⟨578, true, (229291/1000000)⟩⟩, ⟨.polynomial 98, [33, 65, 75, 10, 5, 23, 52], ⟨36, true, (36633/100000)⟩⟩, ⟨.polynomial 38, [33, 66, 76, 9, 79, 24, 53], ⟨236, true, (317897/1000000)⟩⟩, ⟨.polynomial 99, [36, 67, 24, 25, 77, 23, 54], ⟨136, true, (420201/1000000)⟩⟩, ⟨.polynomial 39, [78, 3, 41, 26, 31, 68, 55], ⟨367, true, (45851/200000)⟩⟩, ⟨.polynomial 100, [36, 69, 11, 75, 8, 71, 59], ⟨268, true, (294549/1000000)⟩⟩, ⟨.polynomial 40, [74, 76, 78, 72, 39, 70, 60], ⟨168, true, (325651/1000000)⟩⟩, ⟨.polynomial 42, [35, 50, 75, 76, 40, 46, 52], ⟨479, true, (53349/250000)⟩⟩]
def state18 : List Endpoint := [⟨479, true, (53349/250000)⟩, ⟨168, true, (325651/1000000)⟩, ⟨268, true, (294549/1000000)⟩, ⟨367, true, (45851/200000)⟩, ⟨136, true, (420201/1000000)⟩, ⟨236, true, (317897/1000000)⟩, ⟨36, true, (36633/100000)⟩, ⟨578, true, (229291/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 101, [18, 89, 84], ⟨25, true, (161699/500000)⟩⟩, ⟨.polynomial 43, [7, 13, 83], ⟨34, true, (583733/1000000)⟩⟩, ⟨.polynomial 45, [92, 48, 26], ⟨14, true, (93121/250000)⟩⟩, ⟨.polynomial 47, [8, 88, 85], ⟨234, true, (503897/1000000)⟩⟩, ⟨.polynomial 102, [36, 87, 81], ⟨239, true, (110283/250000)⟩⟩, ⟨.polynomial 48, [90, 28, 60], ⟨245, false, (571599/1000000)⟩⟩, ⟨.polynomial 103, [91, 8, 80], ⟨248, true, (480549/1000000)⟩⟩, ⟨.polynomial 49, [89, 20, 29], ⟨345, true, (88099/250000)⟩⟩]
def state19 : List Endpoint := [⟨345, true, (88099/250000)⟩, ⟨248, true, (480549/1000000)⟩, ⟨245, false, (571599/1000000)⟩, ⟨239, true, (110283/250000)⟩, ⟨234, true, (503897/1000000)⟩, ⟨14, true, (93121/250000)⟩, ⟨34, true, (583733/1000000)⟩, ⟨25, true, (161699/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 104, [90, 12, 37], ⟨134, true, (177539/250000)⟩⟩, ⟨.polynomial 50, [91, 12, 54], ⟨347, true, (428421/1000000)⟩⟩, ⟨.polynomial 105, [19, 60], ⟨28, true, (52927/500000)⟩⟩, ⟨.polynomial 54, [1, 73], ⟨357, true, (50969/200000)⟩⟩, ⟨.polynomial 55, [8], ⟨123, true, (503897/1000000)⟩⟩, ⟨.polynomial 56, [4], ⟨145, false, (72461/250000)⟩⟩, ⟨.polynomial 57, [6], ⟨135, false, (161901/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [85, 3, 104, 36, 103, 49, 88], ⟨179, true, (57617/500000)⟩⟩]
def state20 : List Endpoint := [⟨179, true, (57617/500000)⟩, ⟨135, false, (161901/250000)⟩, ⟨145, false, (72461/250000)⟩, ⟨123, true, (503897/1000000)⟩, ⟨357, true, (50969/200000)⟩, ⟨28, true, (52927/500000)⟩, ⟨347, true, (428421/1000000)⟩, ⟨134, true, (177539/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,4, true⟩, [83, 98, 101, 21, 26, 14], ⟨46, true, (131653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,8, true⟩, [84, 99, 102, 22, 6, 50, 85], ⟨68, false, (226299/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [85, 100, 103, 23, 5, 79], ⟨136, false, (507117/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [86, 101, 104, 24, 14, 79], ⟨369, false, (483507/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [87, 102, 105, 25, 34, 12], ⟨456, true, (105597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [88, 103, 106, 26, 107, 12], ⟨146, true, (197587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [89, 104, 107, 27, 60, 102, 98], ⟨156, true, (16351/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [90, 105, 108, 28, 60, 50, 98], ⟨569, true, (19351/125000)⟩⟩]
def state21 : List Endpoint := [⟨569, true, (19351/125000)⟩, ⟨156, true, (16351/62500)⟩, ⟨146, true, (197587/1000000)⟩, ⟨456, true, (105597/1000000)⟩, ⟨369, false, (483507/1000000)⟩, ⟨136, false, (507117/1000000)⟩, ⟨68, false, (226299/500000)⟩, ⟨46, true, (131653/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨569, true, (19351/125000)⟩, ⟨156, true, (16351/62500)⟩, ⟨146, true, (197587/1000000)⟩, ⟨456, true, (105597/1000000)⟩, ⟨369, false, (483507/1000000)⟩, ⟨136, false, (507117/1000000)⟩, ⟨68, false, (226299/500000)⟩, ⟨46, true, (131653/1000000)⟩, ⟨179, true, (57617/500000)⟩, ⟨135, false, (161901/250000)⟩, ⟨145, false, (72461/250000)⟩, ⟨123, true, (503897/1000000)⟩, ⟨357, true, (50969/200000)⟩, ⟨134, true, (177539/250000)⟩, ⟨345, true, (88099/250000)⟩, ⟨248, true, (480549/1000000)⟩, ⟨245, false, (571599/1000000)⟩, ⟨234, true, (503897/1000000)⟩, ⟨14, true, (93121/250000)⟩, ⟨34, true, (583733/1000000)⟩, ⟨25, true, (161699/500000)⟩, ⟨479, true, (53349/250000)⟩, ⟨168, true, (325651/1000000)⟩, ⟨268, true, (294549/1000000)⟩, ⟨367, true, (45851/200000)⟩, ⟨136, true, (420201/1000000)⟩, ⟨24, true, (279587/1000000)⟩, ⟨356, true, (78629/500000)⟩, ⟨247, true, (249369/1000000)⟩, ⟨27, true, (68699/500000)⟩, ⟨256, true, (15617/50000)⟩, ⟨78, true, (108791/500000)⟩, ⟨147, true, (1613/10000)⟩, ⟨149, true, (171837/1000000)⟩, ⟨125, false, (8887/12500)⟩, ⟨359, true, (56247/200000)⟩, ⟨138, true, (90927/500000)⟩, ⟨237, true, (63783/250000)⟩, ⟨38, true, (20019/200000)⟩, ⟨125, true, (401827/1000000)⟩, ⟨157, true, (75569/500000)⟩, ⟨127, true, (157689/1000000)⟩, ⟨268, false, (51137/125000)⟩, ⟨23, false, (249/1000)⟩, ⟨456, false, (36507/250000)⟩, ⟨236, false, (423851/1000000)⟩, ⟨489, false, (81551858913/125000000000)⟩, ⟨148, false, (353652888097/500000000000)⟩, ⟨458, false, (166013617221/500000000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨249, false, (874533/1000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨239, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨48, false, (696401/1000000)⟩, ⟨36, false, (50511094687/100000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (79889961477/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (585529/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (585529/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 34, 37, 40, 42, 43, 44, 48, 49, 50, 51, 55, 56, 57, 62, 67, 68, 73, 76, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [54, 65, 71, 37, 30, 27, 0], ⟨567, true, (174853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [54, 33, 42, 29, 76, 70, 37], ⟨378, true, (118739/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [54, 64, 25, 75, 31, 80, 33], ⟨67, true, (118803/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [54, 24, 74, 31, 83, 21, 79], ⟨17, true, (122721/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [38, 44, 45, 76, 21, 18, 17], ⟨347, true, (2157/5000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [39, 45, 46, 77, 78, 8, 7], ⟨467, true, (54737/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [56, 9, 33, 76, 17, 80, 45], ⟨126, true, (497531/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, false⟩, [56, 9, 32, 77, 57, 75], ⟨356, false, (206319/1000000)⟩⟩]
def state22 : List Endpoint := [⟨356, false, (206319/1000000)⟩, ⟨126, true, (497531/1000000)⟩, ⟨467, true, (54737/500000)⟩, ⟨347, true, (2157/5000)⟩, ⟨17, true, (122721/1000000)⟩, ⟨67, true, (118803/1000000)⟩, ⟨378, true, (118739/1000000)⟩, ⟨567, true, (174853/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [13, 67, 32, 75, 19, 1], ⟨127, true, (183651/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [14, 68, 33, 76, 18, 36], ⟨357, false, (381237/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [15, 69, 34, 77, 24, 74, 13], ⟨457, true, (21919/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 70, 35, 78, 24, 13], ⟨147, true, (16647/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 71, 36, 79, 80, 13], ⟨157, true, (155357/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 72, 37, 80, 48, 74, 13], ⟨579, true, (27771/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [62, 74, 76, 17, 33, 93, 52], ⟨36, true, (371529/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [63, 75, 77, 18, 28, 83, 51], ⟨136, true, (221449/500000)⟩⟩]
def state23 : List Endpoint := [⟨136, true, (221449/500000)⟩, ⟨36, true, (371529/1000000)⟩, ⟨579, true, (27771/200000)⟩, ⟨157, true, (155357/1000000)⟩, ⟨147, true, (16647/100000)⟩, ⟨457, true, (21919/125000)⟩, ⟨357, false, (381237/1000000)⟩, ⟨127, true, (183651/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [64, 76, 78, 19, 11, 28, 14], ⟨367, true, (244437/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [64, 39, 79, 19, 34, 28, 92], ⟨236, true, (21013/62500)⟩⟩, ⟨.polynomial 61, [3, 25, 88], ⟨34, true, (298091/500000)⟩⟩, ⟨.polynomial 62, [97, 96, 8], ⟨45, true, (45169/125000)⟩⟩, ⟨.polynomial 63, [98, 16, 8], ⟨14, true, (382191/1000000)⟩⟩, ⟨.polynomial 64, [98, 18, 20], ⟨56, true, (12083/31250)⟩⟩, ⟨.polynomial 0, [4, 95, 92], ⟨234, true, (16319/31250)⟩⟩, ⟨.polynomial 65, [95, 14, 10], ⟨125, true, (54001/125000)⟩⟩]
def state24 : List Endpoint := [⟨125, true, (54001/125000)⟩, ⟨234, true, (16319/31250)⟩, ⟨56, true, (12083/31250)⟩, ⟨14, true, (382191/1000000)⟩, ⟨45, true, (45169/125000)⟩, ⟨34, true, (298091/500000)⟩, ⟨236, true, (21013/62500)⟩, ⟨367, true, (244437/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨125, true, (54001/125000)⟩, ⟨234, true, (16319/31250)⟩, ⟨56, true, (12083/31250)⟩, ⟨14, true, (382191/1000000)⟩, ⟨45, true, (45169/125000)⟩, ⟨34, true, (298091/500000)⟩, ⟨367, true, (244437/1000000)⟩, ⟨136, true, (221449/500000)⟩, ⟨579, true, (27771/200000)⟩, ⟨157, true, (155357/1000000)⟩, ⟨457, true, (21919/125000)⟩, ⟨357, false, (381237/1000000)⟩, ⟨356, false, (206319/1000000)⟩, ⟨467, true, (54737/500000)⟩, ⟨567, true, (174853/1000000)⟩, ⟨156, true, (16351/62500)⟩, ⟨146, true, (197587/1000000)⟩, ⟨456, true, (105597/1000000)⟩, ⟨369, false, (483507/1000000)⟩, ⟨136, false, (507117/1000000)⟩, ⟨68, false, (226299/500000)⟩, ⟨179, true, (57617/500000)⟩, ⟨135, false, (161901/250000)⟩, ⟨145, false, (72461/250000)⟩, ⟨123, true, (503897/1000000)⟩, ⟨248, true, (480549/1000000)⟩, ⟨245, false, (571599/1000000)⟩, ⟨25, true, (161699/500000)⟩, ⟨168, true, (325651/1000000)⟩, ⟨24, true, (279587/1000000)⟩, ⟨356, true, (78629/500000)⟩, ⟨27, true, (68699/500000)⟩, ⟨149, true, (171837/1000000)⟩, ⟨268, false, (51137/125000)⟩, ⟨23, false, (249/1000)⟩, ⟨456, false, (36507/250000)⟩, ⟨236, false, (423851/1000000)⟩, ⟨489, false, (81551858913/125000000000)⟩, ⟨148, false, (353652888097/500000000000)⟩, ⟨458, false, (166013617221/500000000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨248, false, (609025655733/1000000000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨239, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨48, false, (696401/1000000)⟩, ⟨36, false, (50511094687/100000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (585529/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 16, 18, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 39, 40, 44, 46, 50, 51, 53, 57, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 66, [61, 60, 8], ⟨259, true, (64971/200000)⟩⟩, ⟨.polynomial 67, [60, 31, 18], ⟨345, true, (71171/200000)⟩⟩, ⟨.polynomial 106, [61, 9, 18], ⟨134, true, (146697/200000)⟩⟩, ⟨.polynomial 68, [62, 9, 16], ⟨347, true, (446911/1000000)⟩⟩, ⟨.polynomial 69, [60, 58, 25], ⟨139, true, (150617/500000)⟩⟩, ⟨.polynomial 1, [22, 57, 55], ⟨458, true, (291597/1000000)⟩⟩, ⟨.polynomial 107, [22, 58, 34], ⟨148, true, (308119/500000)⟩⟩, ⟨.polynomial 108, [76, 32, 36, 70, 52], ⟨28, true, (115917/1000000)⟩⟩]
def state25 : List Endpoint := [⟨28, true, (115917/1000000)⟩, ⟨148, true, (308119/500000)⟩, ⟨458, true, (291597/1000000)⟩, ⟨139, true, (150617/500000)⟩, ⟨347, true, (446911/1000000)⟩, ⟨134, true, (146697/200000)⟩, ⟨345, true, (71171/200000)⟩, ⟨259, true, (64971/200000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 72, [9, 65, 32, 6, 48], ⟨235, true, (577327/1000000)⟩⟩, ⟨.polynomial 73, [10, 65, 33, 5, 49], ⟨237, true, (162911/500000)⟩⟩, ⟨.polynomial 74, [34, 65, 73, 17, 46], ⟨138, true, (103871/500000)⟩⟩, ⟨.polynomial 75, [68, 66, 41, 0, 30], ⟨358, true, (171801/1000000)⟩⟩, ⟨.polynomial 109, [41, 71, 17, 74, 57], ⟨46, true, (133551/1000000)⟩⟩, ⟨.polynomial 110, [7, 45, 66, 6, 50], ⟨145, true, (32929/200000)⟩⟩, ⟨.polynomial 111, [81, 64, 16, 2, 26], ⟨58, true, (292949/500000)⟩⟩, ⟨.polynomial 112, [6, 1, 15, 13, 37], ⟨245, true, (96041/250000)⟩⟩]
def state26 : List Endpoint := [⟨245, true, (96041/250000)⟩, ⟨58, true, (292949/500000)⟩, ⟨145, true, (32929/200000)⟩, ⟨46, true, (133551/1000000)⟩, ⟨358, true, (171801/1000000)⟩, ⟨138, true, (103871/500000)⟩, ⟨237, true, (162911/500000)⟩, ⟨235, true, (577327/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 113, [7, 31, 16, 46, 38], ⟨256, true, (33813/100000)⟩⟩, ⟨.polynomial 16, [15, 68, 74, 70, 40], ⟨359, true, (151027/500000)⟩⟩, ⟨.polynomial 78, [86, 15, 21, 42, 61], ⟨13, true, (302957/1000000)⟩⟩, ⟨.polynomial 79, [43, 5, 19, 16, 41], ⟨124, true, (617407/1000000)⟩⟩, ⟨.polynomial 114, [44, 35, 20, 27, 42], ⟨126, true, (499013/1000000)⟩⟩, ⟨.polynomial 115, [45, 70, 0, 77, 40], ⟨127, true, (183923/1000000)⟩⟩, ⟨.polynomial 116, [46, 50, 1, 11, 41], ⟨128, true, (105601/200000)⟩⟩, ⟨.polynomial 18, [20, 74, 18, 9, 45], ⟨149, true, (181917/1000000)⟩⟩]
def state27 : List Endpoint := [⟨149, true, (181917/1000000)⟩, ⟨128, true, (105601/200000)⟩, ⟨127, true, (183923/1000000)⟩, ⟨126, true, (499013/1000000)⟩, ⟨124, true, (617407/1000000)⟩, ⟨13, true, (302957/1000000)⟩, ⟨359, true, (151027/500000)⟩, ⟨256, true, (33813/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 117, [81, 52, 13, 39, 43], ⟨158, true, (19327/40000)⟩⟩, ⟨.polynomial 118, [12, 55, 27, 84, 60], ⟨36, true, (97517/250000)⟩⟩, ⟨.polynomial 119, [0, 76, 28, 81, 38], ⟨68, true, (175057/500000)⟩⟩, ⟨.polynomial 119, [1, 77, 29, 82, 47], ⟨356, true, (159601/1000000)⟩⟩, ⟨.polynomial 80, [90, 35, 7, 87, 64], ⟨146, true, (206671/1000000)⟩⟩, ⟨.polynomial 81, [88, 44, 1, 0, 48], ⟨456, true, (113021/1000000)⟩⟩, ⟨.polynomial 120, [89, 58, 85, 1, 49], ⟨468, true, (48811/500000)⟩⟩, ⟨.polynomial 121, [23, 86, 4, 94, 64], ⟨38, true, (105943/1000000)⟩⟩]
def state28 : List Endpoint := [⟨38, true, (105943/1000000)⟩, ⟨468, true, (48811/500000)⟩, ⟨456, true, (113021/1000000)⟩, ⟨146, true, (206671/1000000)⟩, ⟨356, true, (159601/1000000)⟩, ⟨68, true, (175057/500000)⟩, ⟨36, true, (97517/250000)⟩, ⟨158, true, (19327/40000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 83, [33, 97, 30, 63, 23, 98, 58], ⟨37, true, (132217/500000)⟩⟩, ⟨.polynomial 122, [3, 96, 83, 34, 2, 24, 72], ⟨236, true, (34767/100000)⟩⟩, ⟨.polynomial 123, [84, 35, 89, 18, 22, 96, 76], ⟨356, true, (1029/6250)⟩⟩, ⟨.polynomial 124, [63, 26, 90, 35, 24, 18, 54], ⟨258, true, (294239/500000)⟩⟩, ⟨.polynomial 86, [34, 15, 22, 2, 93, 98, 76], ⟨256, true, (344281/1000000)⟩⟩, ⟨.polynomial 87, [39, 95, 87, 42, 22, 96, 78], ⟨68, true, (87999/250000)⟩⟩, ⟨.polynomial 125, [1, 96, 88, 39, 2, 97, 79], ⟨268, true, (81617/250000)⟩⟩, ⟨.polynomial 29, [54, 97, 89, 36, 14, 98, 80], ⟨168, true, (331699/1000000)⟩⟩]
def state29 : List Endpoint := [⟨168, true, (331699/1000000)⟩, ⟨268, true, (81617/250000)⟩, ⟨68, true, (87999/250000)⟩, ⟨256, true, (344281/1000000)⟩, ⟨258, true, (294239/500000)⟩, ⟨356, true, (1029/6250)⟩, ⟨236, true, (34767/100000)⟩, ⟨37, true, (132217/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨168, true, (331699/1000000)⟩, ⟨268, true, (81617/250000)⟩, ⟨68, true, (87999/250000)⟩, ⟨256, true, (344281/1000000)⟩, ⟨356, true, (1029/6250)⟩, ⟨236, true, (34767/100000)⟩, ⟨37, true, (132217/500000)⟩, ⟨38, true, (105943/1000000)⟩, ⟨468, true, (48811/500000)⟩, ⟨456, true, (113021/1000000)⟩, ⟨146, true, (206671/1000000)⟩, ⟨36, true, (97517/250000)⟩, ⟨149, true, (181917/1000000)⟩, ⟨128, true, (105601/200000)⟩, ⟨127, true, (183923/1000000)⟩, ⟨124, true, (617407/1000000)⟩, ⟨13, true, (302957/1000000)⟩, ⟨359, true, (151027/500000)⟩, ⟨245, true, (96041/250000)⟩, ⟨46, true, (133551/1000000)⟩, ⟨358, true, (171801/1000000)⟩, ⟨138, true, (103871/500000)⟩, ⟨237, true, (162911/500000)⟩, ⟨235, true, (577327/1000000)⟩, ⟨139, true, (150617/500000)⟩, ⟨347, true, (446911/1000000)⟩, ⟨134, true, (146697/200000)⟩, ⟨259, true, (64971/200000)⟩, ⟨234, true, (16319/31250)⟩, ⟨56, true, (12083/31250)⟩, ⟨45, true, (45169/125000)⟩, ⟨34, true, (298091/500000)⟩, ⟨157, true, (155357/1000000)⟩, ⟨457, true, (21919/125000)⟩, ⟨357, false, (381237/1000000)⟩, ⟨467, true, (54737/500000)⟩, ⟨567, true, (174853/1000000)⟩, ⟨156, true, (16351/62500)⟩, ⟨369, false, (483507/1000000)⟩, ⟨136, false, (507117/1000000)⟩, ⟨68, false, (226299/500000)⟩, ⟨135, false, (161901/250000)⟩, ⟨123, true, (503897/1000000)⟩, ⟨25, true, (161699/500000)⟩, ⟨24, true, (279587/1000000)⟩, ⟨268, false, (51137/125000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (423851/1000000)⟩, ⟨489, false, (81551858913/125000000000)⟩, ⟨148, false, (353652888097/500000000000)⟩, ⟨458, false, (166013617221/500000000000)⟩, ⟨134, false, (420110038523/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨124, false, (430421408129/500000000000)⟩, ⟨239, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨48, false, (696401/1000000)⟩, ⟨36, false, (50511094687/100000000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 20, 21, 22, 24, 27, 28, 29, 30, 31, 35, 36, 37, 39, 41, 42, 44, 45, 49, 50, 51, 53, 54, 55, 58, 59, 60, 62, 64, 67, 69, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 109] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 88, [43, 65, 70, 16, 74, 42, 41], ⟨27, true, (162311/1000000)⟩⟩, ⟨.polynomial 89, [30, 22, 61, 17, 3, 67, 40], ⟨58, true, (77547/125000)⟩⟩, ⟨.polynomial 90, [20, 67, 35, 44, 72, 28, 43], ⟨247, true, (296941/1000000)⟩⟩, ⟨.polynomial 126, [6, 24, 63, 45, 4, 69, 42], ⟨258, true, (76299/125000)⟩⟩, ⟨.polynomial 30, [13, 25, 64, 30, 12, 70, 54], ⟨136, true, (224159/500000)⟩⟩, ⟨.polynomial 92, [49, 9, 35, 10, 48, 73, 62], ⟨245, true, (199697/500000)⟩⟩, ⟨.polynomial 127, [67, 74, 18, 10, 68, 1, 44], ⟨145, true, (10379/62500)⟩⟩, ⟨.polynomial 34, [67, 33, 71, 0, 27, 17, 56], ⟨356, true, (42119/250000)⟩⟩]
def state30 : List Endpoint := [⟨356, true, (42119/250000)⟩, ⟨145, true, (10379/62500)⟩, ⟨245, true, (199697/500000)⟩, ⟨136, true, (224159/500000)⟩, ⟨258, true, (76299/125000)⟩, ⟨247, true, (296941/1000000)⟩, ⟨58, true, (77547/125000)⟩, ⟨27, true, (162311/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 128, [36, 45, 23, 0, 50, 17, 59], ⟨256, true, (354177/1000000)⟩⟩, ⟨.polynomial 94, [85, 42, 37, 83, 40, 79, 43], ⟨24, true, (157799/500000)⟩⟩, ⟨.polynomial 95, [86, 46, 15, 84, 21, 80, 44], ⟨26, true, (222619/1000000)⟩⟩, ⟨.polynomial 96, [39, 43, 37, 81, 53, 44, 64], ⟨357, true, (276127/1000000)⟩⟩, ⟨.polynomial 97, [12, 0, 76, 44, 33, 48, 51], ⟨578, true, (280731/1000000)⟩⟩, ⟨.polynomial 98, [44, 73, 81, 11, 32, 33, 63], ⟨36, true, (204929/500000)⟩⟩, ⟨.polynomial 38, [42, 74, 82, 10, 85, 34, 64], ⟨236, true, (365359/1000000)⟩⟩, ⟨.polynomial 39, [83, 2, 50, 35, 40, 75, 65], ⟨367, true, (52091/200000)⟩⟩]
def state31 : List Endpoint := [⟨367, true, (52091/200000)⟩, ⟨236, true, (365359/1000000)⟩, ⟨36, true, (204929/500000)⟩, ⟨578, true, (280731/1000000)⟩, ⟨357, true, (276127/1000000)⟩, ⟨26, true, (222619/1000000)⟩, ⟨24, true, (157799/500000)⟩, ⟨256, true, (354177/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨367, true, (52091/200000)⟩, ⟨236, true, (365359/1000000)⟩, ⟨36, true, (204929/500000)⟩, ⟨357, true, (276127/1000000)⟩, ⟨26, true, (222619/1000000)⟩, ⟨24, true, (157799/500000)⟩, ⟨256, true, (354177/1000000)⟩, ⟨356, true, (42119/250000)⟩, ⟨145, true, (10379/62500)⟩, ⟨245, true, (199697/500000)⟩, ⟨136, true, (224159/500000)⟩, ⟨247, true, (296941/1000000)⟩, ⟨27, true, (162311/1000000)⟩, ⟨37, true, (132217/500000)⟩, ⟨38, true, (105943/1000000)⟩, ⟨468, true, (48811/500000)⟩, ⟨456, true, (113021/1000000)⟩, ⟨146, true, (206671/1000000)⟩, ⟨149, true, (181917/1000000)⟩, ⟨128, true, (105601/200000)⟩, ⟨127, true, (183923/1000000)⟩, ⟨359, true, (151027/500000)⟩, ⟨46, true, (133551/1000000)⟩, ⟨138, true, (103871/500000)⟩, ⟨237, true, (162911/500000)⟩, ⟨235, true, (577327/1000000)⟩, ⟨139, true, (150617/500000)⟩, ⟨134, true, (146697/200000)⟩, ⟨259, true, (64971/200000)⟩, ⟨234, true, (16319/31250)⟩, ⟨157, true, (155357/1000000)⟩, ⟨68, false, (226299/500000)⟩, ⟨25, true, (161699/500000)⟩, ⟨268, false, (51137/125000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (423851/1000000)⟩, ⟨489, false, (81551858913/125000000000)⟩, ⟨148, false, (353652888097/500000000000)⟩, ⟨458, false, (166013617221/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨239, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨48, false, (696401/1000000)⟩, ⟨35, false, (21548333009/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 22, 23, 24, 25, 26, 28, 29, 30, 33, 35, 37, 38, 39, 40, 42, 43, 44, 48, 56, 59, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 129, [29, 44, 53, 20, 56, 50, 35], ⟨147, true, (87671/500000)⟩⟩, ⟨.polynomial 100, [30, 46, 10, 50, 26, 16, 40], ⟨268, true, (342771/1000000)⟩⟩, ⟨.polynomial 40, [10, 51, 53, 17, 29, 47, 41], ⟨168, true, (169877/500000)⟩⟩, ⟨.polynomial 130, [37, 35, 28], ⟨35, true, (26069/40000)⟩⟩, ⟨.polynomial 43, [6, 26, 57], ⟨34, true, (636409/1000000)⟩⟩, ⟨.polynomial 47, [6, 61, 58], ⟨234, true, (551359/1000000)⟩⟩, ⟨.polynomial 131, [17, 26, 5], ⟨124, true, (328103/500000)⟩⟩, ⟨.polynomial 103, [63, 5, 22], ⟨248, true, (533393/1000000)⟩⟩]
def state32 : List Endpoint := [⟨248, true, (533393/1000000)⟩, ⟨124, true, (328103/500000)⟩, ⟨234, true, (551359/1000000)⟩, ⟨34, true, (636409/1000000)⟩, ⟨35, true, (26069/40000)⟩, ⟨168, true, (169877/500000)⟩, ⟨268, true, (342771/1000000)⟩, ⟨147, true, (87671/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 132, [63, 28, 38], ⟨125, true, (10807/25000)⟩⟩, ⟨.polynomial 49, [62, 16, 25], ⟨345, true, (374497/1000000)⟩⟩, ⟨.polynomial 104, [63, 20, 27], ⟨134, true, (747989/1000000)⟩⟩, ⟨.polynomial 51, [49, 26, 56], ⟨456, false, (70703/500000)⟩⟩, ⟨.polynomial 105, [16, 43], ⟨28, true, (124127/1000000)⟩⟩, ⟨.polynomial 55, [7], ⟨123, true, (551359/1000000)⟩⟩, ⟨.polynomial 56, [22], ⟨134, false, (52121/62500)⟩⟩, ⟨.polynomial 57, [5], ⟨135, false, (625503/1000000)⟩⟩]
def state33 : List Endpoint := [⟨135, false, (625503/1000000)⟩, ⟨134, false, (52121/62500)⟩, ⟨123, true, (551359/1000000)⟩, ⟨28, true, (124127/1000000)⟩, ⟨456, false, (70703/500000)⟩, ⟨134, true, (747989/1000000)⟩, ⟨345, true, (374497/1000000)⟩, ⟨125, true, (10807/25000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 19, 75, 29, 74, 42, 62], ⟨179, true, (115467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,4, true⟩, [58, 70, 73, 18, 22, 12], ⟨46, true, (145177/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 71, 74, 19, 30, 31, 78], ⟨67, true, (8107/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,8, true⟩, [60, 72, 75, 20, 6, 33, 61], ⟨68, false, (448919/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [61, 73, 76, 21, 6, 5], ⟨136, false, (61939/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [62, 74, 77, 22, 30, 11], ⟨456, true, (23603/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [63, 75, 78, 23, 15, 11], ⟨146, true, (107067/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [64, 76, 79, 24, 14, 74, 31], ⟨156, true, (270627/1000000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (270627/1000000)⟩, ⟨146, true, (107067/500000)⟩, ⟨456, true, (23603/200000)⟩, ⟨136, false, (61939/125000)⟩, ⟨68, false, (448919/1000000)⟩, ⟨67, true, (8107/62500)⟩, ⟨46, true, (145177/1000000)⟩, ⟨179, true, (115467/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [65, 77, 80, 25, 52, 45, 71], ⟨569, true, (160237/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,8, true⟩, [66, 78, 81, 26, 44, 48, 62], ⟨168, false, (47423/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [66, 74, 80, 50, 32, 33, 1], ⟨567, true, (185569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [66, 5, 34, 80, 13, 20, 18], ⟨126, true, (69651/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 72, 28, 78, 14, 0], ⟨127, true, (208061/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [8, 73, 29, 79, 8], ⟨367, false, (38689/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [9, 74, 30, 80, 20, 38, 8], ⟨457, true, (11963/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 75, 31, 81, 82, 7], ⟨157, true, (160687/1000000)⟩⟩]
def state35 : List Endpoint := [⟨157, true, (160687/1000000)⟩, ⟨457, true, (11963/62500)⟩, ⟨367, false, (38689/125000)⟩, ⟨127, true, (208061/1000000)⟩, ⟨126, true, (69651/125000)⟩, ⟨567, true, (185569/1000000)⟩, ⟨168, false, (47423/125000)⟩, ⟨569, true, (160237/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨157, true, (160687/1000000)⟩, ⟨457, true, (11963/62500)⟩, ⟨367, false, (38689/125000)⟩, ⟨127, true, (208061/1000000)⟩, ⟨567, true, (185569/1000000)⟩, ⟨168, false, (47423/125000)⟩, ⟨156, true, (270627/1000000)⟩, ⟨146, true, (107067/500000)⟩, ⟨456, true, (23603/200000)⟩, ⟨136, false, (61939/125000)⟩, ⟨68, false, (448919/1000000)⟩, ⟨67, true, (8107/62500)⟩, ⟨46, true, (145177/1000000)⟩, ⟨179, true, (115467/1000000)⟩, ⟨135, false, (625503/1000000)⟩, ⟨134, false, (52121/62500)⟩, ⟨123, true, (551359/1000000)⟩, ⟨456, false, (70703/500000)⟩, ⟨134, true, (747989/1000000)⟩, ⟨248, true, (533393/1000000)⟩, ⟨234, true, (551359/1000000)⟩, ⟨34, true, (636409/1000000)⟩, ⟨35, true, (26069/40000)⟩, ⟨168, true, (169877/500000)⟩, ⟨24, true, (157799/500000)⟩, ⟨356, true, (42119/250000)⟩, ⟨145, true, (10379/62500)⟩, ⟨38, true, (105943/1000000)⟩, ⟨468, true, (48811/500000)⟩, ⟨149, true, (181917/1000000)⟩, ⟨138, true, (103871/500000)⟩, ⟨268, false, (51137/125000)⟩, ⟨236, false, (423851/1000000)⟩, ⟨489, false, (81551858913/125000000000)⟩, ⟨148, false, (353652888097/500000000000)⟩, ⟨458, false, (166013617221/500000000000)⟩, ⟨345, false, (414471/1000000)⟩, ⟨239, false, (148447/200000)⟩, ⟨234, false, (121970141527/200000000000)⟩, ⟨48, false, (696401/1000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 26, 27, 28, 29, 37, 39, 40, 46, 47, 50, 55, 65, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 91, 92] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [35, 41, 28, 8, 21, 22, 27], ⟨36, true, (207497/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [36, 42, 29, 9, 19, 48, 31], ⟨136, true, (23507/50000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 4,1, true⟩, [37, 43, 30, 10, 28, 36], ⟨146, false, (50481/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [37, 26, 31, 10, 23, 19, 55], ⟨236, true, (75287/200000)⟩⟩, ⟨.polynomial 61, [3, 16, 53], ⟨34, true, (653171/1000000)⟩⟩, ⟨.polynomial 62, [59, 58, 6], ⟨45, true, (5897/15625)⟩⟩, ⟨.polynomial 64, [59, 17, 10], ⟨56, true, (408281/1000000)⟩⟩, ⟨.polynomial 0, [3, 58, 56], ⟨234, true, (112487/200000)⟩⟩]
def state36 : List Endpoint := [⟨234, true, (112487/200000)⟩, ⟨56, true, (408281/1000000)⟩, ⟨45, true, (5897/15625)⟩, ⟨34, true, (653171/1000000)⟩, ⟨236, true, (75287/200000)⟩, ⟨146, false, (50481/200000)⟩, ⟨136, true, (23507/50000)⟩, ⟨36, true, (207497/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 65, [58, 11, 8], ⟨125, true, (115437/250000)⟩⟩, ⟨.polynomial 67, [58, 34, 17], ⟨345, true, (379491/1000000)⟩⟩, ⟨.polynomial 106, [59, 8, 17], ⟨134, true, (388637/500000)⟩⟩, ⟨.polynomial 69, [57, 55, 24], ⟨139, true, (301467/1000000)⟩⟩, ⟨.polynomial 1, [20, 40, 53], ⟨458, true, (308637/1000000)⟩⟩, ⟨.polynomial 107, [20, 41, 36], ⟨148, true, (65151/100000)⟩⟩, ⟨.polynomial 72, [6, 61, 30, 4, 29], ⟨235, true, (322901/500000)⟩⟩, ⟨.polynomial 133, [52, 29, 0, 3, 31], ⟨359, false, (244471/500000)⟩⟩]
def state37 : List Endpoint := [⟨359, false, (244471/500000)⟩, ⟨235, true, (322901/500000)⟩, ⟨148, true, (65151/100000)⟩, ⟨458, true, (308637/1000000)⟩, ⟨139, true, (301467/1000000)⟩, ⟨134, true, (388637/500000)⟩, ⟨345, true, (379491/1000000)⟩, ⟨125, true, (115437/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 74, [32, 61, 68, 14, 48], ⟨138, true, (224133/1000000)⟩⟩, ⟨.polynomial 134, [53, 26, 66, 64, 6], ⟨356, false, (24271/125000)⟩⟩, ⟨.polynomial 75, [65, 63, 43, 1, 27], ⟨358, true, (1861/10000)⟩⟩, ⟨.polynomial 109, [43, 68, 14, 70, 57], ⟨46, true, (147733/1000000)⟩⟩, ⟨.polynomial 135, [44, 7, 14, 39, 59], ⟨245, true, (53617/125000)⟩⟩, ⟨.polynomial 7, [0, 70, 72, 11, 59], ⟨456, true, (61641/500000)⟩⟩, ⟨.polynomial 110, [9, 51, 65, 8, 55], ⟨145, true, (17893/100000)⟩⟩, ⟨.polynomial 112, [8, 0, 14, 13, 37], ⟨245, true, (464877/1000000)⟩⟩]
def state38 : List Endpoint := [⟨245, true, (464877/1000000)⟩, ⟨145, true, (17893/100000)⟩, ⟨456, true, (61641/500000)⟩, ⟨245, true, (53617/125000)⟩, ⟨46, true, (147733/1000000)⟩, ⟨358, true, (1861/10000)⟩, ⟨356, false, (24271/125000)⟩, ⟨138, true, (224133/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨245, true, (464877/1000000)⟩, ⟨456, true, (61641/500000)⟩, ⟨46, true, (147733/1000000)⟩, ⟨358, true, (1861/10000)⟩, ⟨356, false, (24271/125000)⟩, ⟨138, true, (224133/1000000)⟩, ⟨359, false, (244471/500000)⟩, ⟨235, true, (322901/500000)⟩, ⟨134, true, (388637/500000)⟩, ⟨345, true, (379491/1000000)⟩, ⟨125, true, (115437/250000)⟩, ⟨234, true, (112487/200000)⟩, ⟨56, true, (408281/1000000)⟩, ⟨146, false, (50481/200000)⟩, ⟨136, true, (23507/50000)⟩, ⟨367, false, (38689/125000)⟩, ⟨168, false, (47423/125000)⟩, ⟨156, true, (270627/1000000)⟩, ⟨136, false, (61939/125000)⟩, ⟨68, false, (448919/1000000)⟩, ⟨135, false, (625503/1000000)⟩, ⟨134, false, (52121/62500)⟩, ⟨123, true, (551359/1000000)⟩, ⟨456, false, (70703/500000)⟩, ⟨248, true, (533393/1000000)⟩, ⟨168, true, (169877/500000)⟩, ⟨268, false, (51137/125000)⟩, ⟨236, false, (423851/1000000)⟩, ⟨148, false, (353652888097/500000000000)⟩, ⟨458, false, (166013617221/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 2, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 21, 22, 26, 29, 30, 33, 34, 38, 39, 40, 41, 43, 47, 55, 56, 58, 59, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 16, [9, 32, 36, 33, 6], ⟨145, true, (183553/1000000)⟩⟩, ⟨.polynomial 17, [10, 32, 4, 2, 30], ⟨356, true, (175393/1000000)⟩⟩, ⟨.polynomial 136, [38, 33, 5, 19, 6], ⟨158, true, (53983/100000)⟩⟩, ⟨.polynomial 79, [25, 2, 13, 11, 23], ⟨124, true, (735581/1000000)⟩⟩, ⟨.polynomial 114, [26, 21, 14, 18, 24], ⟨126, true, (292803/500000)⟩⟩, ⟨.polynomial 116, [27, 30, 0, 10, 23], ⟨128, true, (642931/1000000)⟩⟩, ⟨.polynomial 118, [8, 4, 18, 44, 29], ⟨36, true, (451759/1000000)⟩⟩, ⟨.polynomial 119, [0, 38, 19, 41, 26], ⟨356, true, (178169/1000000)⟩⟩]
def state39 : List Endpoint := [⟨356, true, (178169/1000000)⟩, ⟨36, true, (451759/1000000)⟩, ⟨128, true, (642931/1000000)⟩, ⟨126, true, (292803/500000)⟩, ⟨124, true, (735581/1000000)⟩, ⟨158, true, (53983/100000)⟩, ⟨356, true, (175393/1000000)⟩, ⟨145, true, (183553/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 80, [48, 22, 3, 46, 21], ⟨236, true, (77799/200000)⟩⟩, ⟨.polynomial 80, [49, 23, 4, 47, 36], ⟨146, true, (7239/31250)⟩⟩, ⟨.polynomial 137, [1, 27, 5, 2, 28], ⟨256, true, (84603/200000)⟩⟩, ⟨.polynomial 138, [2, 42, 0, 45, 15], ⟨268, true, (15557/40000)⟩⟩, ⟨.polynomial 138, [3, 43, 1, 46, 38], ⟨356, true, (92297/500000)⟩⟩, ⟨.polynomial 138, [39, 17, 4, 44, 47], ⟨256, false, (58141/125000)⟩⟩, ⟨.polynomial 81, [52, 31, 1, 4, 32], ⟨456, true, (2142/15625)⟩⟩, ⟨.polynomial 81, [33, 38, 53, 32, 5], ⟨356, false, (193829/1000000)⟩⟩]
def state40 : List Endpoint := [⟨356, false, (193829/1000000)⟩, ⟨456, true, (2142/15625)⟩, ⟨256, false, (58141/125000)⟩, ⟨356, true, (92297/500000)⟩, ⟨268, true, (15557/40000)⟩, ⟨256, true, (84603/200000)⟩, ⟨146, true, (7239/31250)⟩, ⟨236, true, (77799/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 139, [54, 47, 50, 1, 0], ⟨468, true, (110397/1000000)⟩⟩, ⟨.polynomial 23, [7, 48, 0, 34, 40], ⟨168, true, (363631/1000000)⟩⟩, ⟨.polynomial 140, [59, 0, 12, 52, 44], ⟨138, true, (114411/500000)⟩⟩, ⟨.polynomial 141, [45, 48, 43, 50, 2], ⟨258, false, (781049/1000000)⟩⟩, ⟨.polynomial 142, [46, 48, 14, 3, 2], ⟨248, false, (12011/20000)⟩⟩, ⟨.polynomial 25, [2, 52, 55, 18, 37], ⟨358, true, (94211/500000)⟩⟩, ⟨.polynomial 122, [51, 49, 53, 33, 5, 29, 7], ⟨238, false, (2499/20000)⟩⟩, ⟨.polynomial 122, [8, 64, 54, 34, 6, 30, 50], ⟨458, true, (321693/1000000)⟩⟩]
def state41 : List Endpoint := [⟨458, true, (321693/1000000)⟩, ⟨238, false, (2499/20000)⟩, ⟨358, true, (94211/500000)⟩, ⟨248, false, (12011/20000)⟩, ⟨258, false, (781049/1000000)⟩, ⟨138, true, (114411/500000)⟩, ⟨168, true, (363631/1000000)⟩, ⟨468, true, (110397/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 122, [9, 65, 55, 35, 7, 31, 53], ⟨236, true, (410659/1000000)⟩⟩, ⟨.polynomial 123, [56, 36, 59, 25, 3, 65, 4], ⟨356, true, (94133/500000)⟩⟩, ⟨.polynomial 85, [8, 37, 60, 22, 7, 66, 5], ⟨136, true, (244949/500000)⟩⟩, ⟨.polynomial 85, [9, 38, 61, 23, 8, 67, 45], ⟨248, true, (296873/500000)⟩⟩, ⟨.polynomial 143, [1, 67, 58, 35, 63, 17, 43], ⟨125, true, (468351/1000000)⟩⟩, ⟨.polynomial 124, [11, 36, 63, 0, 10, 18, 47], ⟨258, true, (757167/1000000)⟩⟩, ⟨.polynomial 144, [15, 24, 61, 26, 13, 1, 59], ⟨126, true, (156803/250000)⟩⟩, ⟨.polynomial 86, [52, 17, 30, 6, 67, 71, 0], ⟨345, false, (411433/1000000)⟩⟩]
def state42 : List Endpoint := [⟨345, false, (411433/1000000)⟩, ⟨126, true, (156803/250000)⟩, ⟨258, true, (757167/1000000)⟩, ⟨125, true, (468351/1000000)⟩, ⟨248, true, (296873/500000)⟩, ⟨136, true, (244949/500000)⟩, ⟨356, true, (94133/500000)⟩, ⟨236, true, (410659/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨345, false, (411433/1000000)⟩, ⟨126, true, (156803/250000)⟩, ⟨258, true, (757167/1000000)⟩, ⟨248, true, (296873/500000)⟩, ⟨356, true, (94133/500000)⟩, ⟨458, true, (321693/1000000)⟩, ⟨238, false, (2499/20000)⟩, ⟨258, false, (781049/1000000)⟩, ⟨138, true, (114411/500000)⟩, ⟨268, true, (15557/40000)⟩, ⟨128, true, (642931/1000000)⟩, ⟨158, true, (53983/100000)⟩, ⟨145, true, (183553/1000000)⟩, ⟨234, true, (112487/200000)⟩, ⟨156, true, (270627/1000000)⟩, ⟨136, false, (61939/125000)⟩, ⟨123, true, (551359/1000000)⟩, ⟨456, false, (70703/500000)⟩, ⟨268, false, (51137/125000)⟩, ⟨148, false, (353652888097/500000000000)⟩, ⟨568, true, (93/1000)⟩, ⟨135, true, (585529/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 4, 6, 8, 9, 12, 13, 20, 26, 29, 31, 43, 49, 50, 54, 55, 58, 60, 63, 68, 69, 70, 72] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 145, [12, 9, 11, 24, 5, 1, 19], ⟨256, true, (228587/500000)⟩⟩, ⟨.polynomial 146, [5, 4, 24, 3, 18, 7, 1], ⟨268, true, (79979/200000)⟩⟩, ⟨.polynomial 146, [6, 5, 25, 4, 2, 20, 19], ⟨238, true, (98179/1000000)⟩⟩, ⟨.polynomial 147, [24, 1, 17, 0, 7, 13, 18], ⟨258, true, (770439/1000000)⟩⟩, ⟨.polynomial 125, [3, 26, 24, 17, 0, 27, 4], ⟨268, true, (404621/1000000)⟩⟩, ⟨.polynomial 126, [12, 20, 25, 21, 0, 26, 13], ⟨256, false, (26993/62500)⟩⟩]
def state43 : List Endpoint := [⟨256, false, (26993/62500)⟩, ⟨268, true, (404621/1000000)⟩, ⟨258, true, (770439/1000000)⟩, ⟨238, true, (98179/1000000)⟩, ⟨268, true, (79979/200000)⟩, ⟨256, true, (228587/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS hFPR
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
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
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  exact false_of_endpoints (index := areaIndex (2,5,6))
    (l := 5) (u := 0) (low := (228587/500000)) (high := (26993/62500))
    hstate43 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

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
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : False := by
  have hbox := BoundsRmmmpmppmm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS
  exact Stage0.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS hFPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmppmmm
