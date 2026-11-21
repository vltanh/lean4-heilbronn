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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmpmppm

/-! The scalar contradiction of the RE/HA route BoundsRmmmpmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmpmppmm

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

def facts : List SFact := [Bracket.fact (6,9,3) true, Bracket.fact (7,8,9) true, Bracket.fact (6,2,5) false, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-487052307953/7843750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((103697654629/1568750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9552345031/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-18558579829/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((98704006709/1255000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-27062525537/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((3059845544657/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((7277/125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((9541573/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((10814086315923/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((242725363021/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb17 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht11 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨478, false, (29616111/50200000)⟩, ⟨145, false, (464017/1000000)⟩, ⟨136, false, (10161662889515743/15750250000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨39, false, (1318957343/1575025000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (48853681251781/251000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (11619687287041/62750000000000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨34, true, (86491248848539/251000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,7,8) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (464017/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((464017/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (10161662889515743/15750250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((10161662889515743/15750250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52010516277/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52010516277/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (464017/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((464017/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (164508751151461/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((164508751151461/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (1318957343/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((1318957343/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (48853681251781/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-48853681251781/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (535983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-535983/1000000))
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
    floor_seed hs (2,1,8) false (11619687287041/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-11619687287041/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (86491248848539/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-86491248848539/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (535983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-535983/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (535983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-535983/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (86491248848539/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-86491248848539/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (10990483723/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10990483723/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 2 3 4 5 6
def clause : Clause := [[(1,[345, 26]), (-1,[456, 23]), (-1,[356, 24]), (-1,[346, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := earSupportTerms (0,2,3,4,5) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C18.terms (by simpa [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C19.terms (by
      have h := p.upper_area.1
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C20.terms (by
      have h := p.upper_area.2
      norm_num [C20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 2 3 4 5 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C22.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C22.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 42, 37], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [66, 62, 65, 63, 18], ⟨37, true, (31237/250000)⟩⟩, ⟨.polynomial 2, [67, 40, 66, 44, 8], ⟨36, true, (176487/1000000)⟩⟩, ⟨.polynomial 3, [57, 45, 56, 46, 16], ⟨146, true, (86659/500000)⟩⟩, ⟨.polynomial 4, [48, 29, 43, 34, 5], ⟨359, true, (163341/1000000)⟩⟩, ⟨.polynomial 5, [48, 30, 40, 38, 8], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [49, 29, 42, 2, 8], ⟨147, true, (125021/1000000)⟩⟩, ⟨.polynomial 7, [46, 30, 43, 33, 9], ⟨157, true, (26329/250000)⟩⟩]
def state0 : List Endpoint := [⟨157, true, (26329/250000)⟩, ⟨147, true, (125021/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨359, true, (163341/1000000)⟩, ⟨146, true, (86659/500000)⟩, ⟨36, true, (176487/1000000)⟩, ⟨37, true, (31237/250000)⟩, ⟨146, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 45, 56, 50, 7], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 9, [41, 80, 47, 79, 51, 78, 15], ⟨26, true, (109521/1000000)⟩⟩, ⟨.polynomial 10, [54, 56, 43, 65, 49, 62, 15], ⟨258, true, (121329/500000)⟩⟩, ⟨.polynomial 11, [82, 43, 75, 64, 80, 53, 23], ⟨46, true, (112143/1000000)⟩⟩, ⟨.polynomial 12, [81, 39, 1, 74, 78, 43, 26], ⟨247, true, (15553/125000)⟩⟩, ⟨.polynomial 13, [57, 35, 46, 47, 56, 37, 16], ⟨479, true, (14543/125000)⟩⟩, ⟨.polynomial 14, [11, 2, 56], ⟨34, true, (38163/100000)⟩⟩, ⟨.polynomial 15, [6, 68, 57], ⟨234, true, (288863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨234, true, (288863/1000000)⟩, ⟨34, true, (38163/100000)⟩, ⟨479, true, (14543/125000)⟩, ⟨247, true, (15553/125000)⟩, ⟨46, true, (112143/1000000)⟩, ⟨258, true, (121329/500000)⟩, ⟨26, true, (109521/1000000)⟩, ⟨236, true, (102863/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [3, 61, 2], ⟨249, true, (41721/125000)⟩⟩, ⟨.polynomial 17, [58, 23], ⟨357, true, (152449/1000000)⟩⟩, ⟨.polynomial 18, [2], ⟨123, true, (288863/1000000)⟩⟩, ⟨.polynomial 19, [62], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 20, [64], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [40, 3, 82, 19, 79, 56, 46], ⟨179, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [40, 56, 78, 20, 85, 66, 52], ⟨457, true, (16789/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,3, false⟩, [40, 0, 84, 85, 8, 87], ⟨37, true, (32551/250000)⟩⟩]
def state2 : List Endpoint := [⟨37, true, (32551/250000)⟩, ⟨457, true, (16789/125000)⟩, ⟨179, true, (22547/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (288863/1000000)⟩, ⟨357, true, (152449/1000000)⟩, ⟨249, true, (41721/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [40, 17, 83, 86, 95, 8, 5], ⟨237, true, (141381/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [41, 18, 84, 87, 15, 78, 73], ⟨267, true, (23743/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [41, 55, 83, 14, 97, 10, 81], ⟨236, true, (11719/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [40, 69, 80, 0, 94, 3, 89], ⟨67, true, (49121/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [41, 70, 81, 1, 39, 37], ⟨126, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,9, false⟩, [42, 71, 82, 2, 39, 37], ⟨269, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [43, 72, 83, 3, 11, 35], ⟨136, false, (23551/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [44, 73, 84, 4, 82, 70, 64], ⟨156, true, (212781/1000000)⟩⟩]
def state3 : List Endpoint := [⟨156, true, (212781/1000000)⟩, ⟨136, false, (23551/40000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨67, true, (49121/500000)⟩, ⟨236, true, (11719/100000)⟩, ⟨267, true, (23743/200000)⟩, ⟨237, true, (141381/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨156, true, (212781/1000000)⟩, ⟨136, false, (23551/40000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨67, true, (49121/500000)⟩, ⟨236, true, (11719/100000)⟩, ⟨267, true, (23743/200000)⟩, ⟨237, true, (141381/1000000)⟩, ⟨179, true, (22547/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (288863/1000000)⟩, ⟨357, true, (152449/1000000)⟩, ⟨249, true, (41721/125000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨157, true, (26329/250000)⟩, ⟨149, true, (2259/20000)⟩, ⟨359, true, (163341/1000000)⟩, ⟨146, true, (86659/500000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 24, 26, 27, 28, 32, 36, 37, 38, 39, 41, 45, 48, 49, 51, 52, 53, 55, 57, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 81, 82, 83, 85, 86, 87, 90, 92, 93, 94, 100, 101, 102, 103] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [25, 44, 52, 5, 49, 17, 35], ⟨569, true, (129121/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [24, 16, 49, 51, 15, 47, 46], ⟨347, true, (326963/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [25, 17, 50, 52, 7, 43, 42], ⟨367, true, (14627/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [26, 18, 51, 53, 55, 39, 21], ⟨467, true, (102039/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [7, 35, 10, 52, 17, 20, 37], ⟨479, true, (12727/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [8, 36, 11, 53, 54, 37, 4], ⟨579, true, (15199/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [8, 35, 53, 12, 65, 62, 61], ⟨17, true, (29129/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [29, 43, 48, 51, 69, 68, 67], ⟨26, true, (146603/1000000)⟩⟩]
def state4 : List Endpoint := [⟨26, true, (146603/1000000)⟩, ⟨17, true, (29129/250000)⟩, ⟨579, true, (15199/125000)⟩, ⟨479, true, (12727/100000)⟩, ⟨467, true, (102039/1000000)⟩, ⟨367, true, (14627/125000)⟩, ⟨347, true, (326963/1000000)⟩, ⟨569, true, (129121/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [30, 44, 49, 52, 19, 61, 59], ⟨126, true, (8739/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [31, 45, 50, 53, 47, 4, 3], ⟨679, true, (105599/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 25, 49, 22, 72, 70, 69], ⟨27, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 42, 8, 50, 56, 29], ⟨147, true, (136997/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 43, 9, 51, 54, 12], ⟨157, true, (118271/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [32, 43, 47, 9, 27, 20, 67], ⟨236, true, (131501/1000000)⟩⟩, ⟨.polynomial 21, [74, 41], ⟨24, true, (36027/200000)⟩⟩, ⟨.polynomial 22, [11, 46], ⟨134, true, (701889/1000000)⟩⟩]
def state5 : List Endpoint := [⟨134, true, (701889/1000000)⟩, ⟨24, true, (36027/200000)⟩, ⟨236, true, (131501/1000000)⟩, ⟨157, true, (118271/1000000)⟩, ⟨147, true, (136997/1000000)⟩, ⟨27, true, (116991/1000000)⟩, ⟨679, true, (105599/1000000)⟩, ⟨126, true, (8739/25000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 23, [5, 73, 66], ⟨25, true, (302991/1000000)⟩⟩, ⟨.polynomial 24, [10, 21, 48], ⟨16, true, (153879/500000)⟩⟩, ⟨.polynomial 25, [4, 70, 62], ⟨234, true, (317501/1000000)⟩⟩, ⟨.polynomial 26, [69, 66, 13], ⟨259, true, (38449/125000)⟩⟩, ⟨.polynomial 27, [59, 17, 51], ⟨136, true, (37877/125000)⟩⟩, ⟨.polynomial 28, [60, 59, 29], ⟨139, true, (59747/200000)⟩⟩, ⟨.polynomial 29, [3, 1, 33, 66, 43], ⟨236, true, (70207/500000)⟩⟩, ⟨.polynomial 3, [76, 67, 75, 7, 48], ⟨146, true, (17443/100000)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (17443/100000)⟩, ⟨236, true, (70207/500000)⟩, ⟨139, true, (59747/200000)⟩, ⟨136, true, (37877/125000)⟩, ⟨259, true, (38449/125000)⟩, ⟨234, true, (317501/1000000)⟩, ⟨16, true, (153879/500000)⟩, ⟨25, true, (302991/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 4, [70, 56, 66, 59, 34], ⟨359, true, (24769/100000)⟩⟩, ⟨.polynomial 30, [36, 13, 78, 64, 46], ⟨127, true, (102019/1000000)⟩⟩, ⟨.polynomial 5, [10, 58, 4, 63, 35], ⟨149, true, (141707/1000000)⟩⟩, ⟨.polynomial 6, [11, 58, 66, 3, 28], ⟨147, true, (138419/1000000)⟩⟩, ⟨.polynomial 31, [9, 21, 12, 17, 39, 86, 52], ⟨37, true, (166541/1000000)⟩⟩, ⟨.polynomial 13, [75, 37, 66, 67, 13, 23, 38], ⟨479, true, (44481/250000)⟩⟩, ⟨.polynomial 15, [7, 82, 74], ⟨234, true, (163207/500000)⟩⟩, ⟨.polynomial 17, [29, 53], ⟨357, true, (178657/1000000)⟩⟩]
def state7 : List Endpoint := [⟨357, true, (178657/1000000)⟩, ⟨234, true, (163207/500000)⟩, ⟨479, true, (44481/250000)⟩, ⟨37, true, (166541/1000000)⟩, ⟨147, true, (138419/1000000)⟩, ⟨149, true, (141707/1000000)⟩, ⟨127, true, (102019/1000000)⟩, ⟨359, true, (24769/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨357, true, (178657/1000000)⟩, ⟨234, true, (163207/500000)⟩, ⟨479, true, (44481/250000)⟩, ⟨37, true, (166541/1000000)⟩, ⟨147, true, (138419/1000000)⟩, ⟨149, true, (141707/1000000)⟩, ⟨127, true, (102019/1000000)⟩, ⟨359, true, (24769/100000)⟩, ⟨146, true, (17443/100000)⟩, ⟨236, true, (70207/500000)⟩, ⟨139, true, (59747/200000)⟩, ⟨136, true, (37877/125000)⟩, ⟨259, true, (38449/125000)⟩, ⟨16, true, (153879/500000)⟩, ⟨25, true, (302991/1000000)⟩, ⟨134, true, (701889/1000000)⟩, ⟨24, true, (36027/200000)⟩, ⟨157, true, (118271/1000000)⟩, ⟨27, true, (116991/1000000)⟩, ⟨679, true, (105599/1000000)⟩, ⟨126, true, (8739/25000)⟩, ⟨26, true, (146603/1000000)⟩, ⟨17, true, (29129/250000)⟩, ⟨156, true, (212781/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 32, 34, 35, 41, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 70, 71, 73, 74, 75, 76, 78, 79, 82, 83, 84, 85, 86, 87, 89, 90, 91, 94] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 18, [1], ⟨123, true, (163207/500000)⟩⟩, ⟨.polynomial 19, [16], ⟨145, false, (298111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [37, 2, 58, 5, 57, 12, 40], ⟨179, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [36, 7, 25, 60, 24, 55, 23], ⟨267, true, (6727/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [36, 51, 56, 13, 22, 7, 61], ⟨67, true, (106743/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [37, 52, 57, 14, 4, 33], ⟨136, false, (583483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [38, 53, 58, 15, 18, 13, 46], ⟨569, true, (36259/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [37, 24, 13, 57, 8, 55, 22], ⟨347, true, (16669/50000)⟩⟩]
def state8 : List Endpoint := [⟨347, true, (16669/50000)⟩, ⟨569, true, (36259/250000)⟩, ⟨136, false, (583483/1000000)⟩, ⟨67, true, (106743/1000000)⟩, ⟨267, true, (6727/50000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨145, false, (298111/1000000)⟩, ⟨123, true, (163207/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [38, 25, 14, 58, 17, 52, 19], ⟨367, true, (61711/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [39, 26, 15, 59, 61, 50, 17], ⟨467, true, (25541/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [35, 47, 6, 16, 22, 48, 3], ⟨579, true, (12797/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [35, 30, 60, 7, 69, 24, 66], ⟨17, true, (120151/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [41, 53, 56, 59, 71, 28, 26], ⟨26, true, (152551/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [42, 54, 57, 60, 12, 66, 64], ⟨126, true, (186029/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [43, 55, 58, 61, 56, 16, 3], ⟨679, true, (117029/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [43, 23, 26, 62, 16, 14], ⟨236, true, (147479/1000000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (147479/1000000)⟩, ⟨679, true, (117029/1000000)⟩, ⟨126, true, (186029/500000)⟩, ⟨26, true, (152551/1000000)⟩, ⟨17, true, (120151/1000000)⟩, ⟨579, true, (12797/100000)⟩, ⟨467, true, (25541/250000)⟩, ⟨367, true, (61711/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [42, 33, 59, 16, 75, 30, 74], ⟨27, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 54, 8, 60, 16, 3], ⟨127, true, (111327/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 55, 9, 61, 63, 41], ⟨157, true, (119343/1000000)⟩⟩, ⟨.polynomial 21, [33, 53], ⟨24, true, (24453/125000)⟩⟩, ⟨.polynomial 22, [10, 57], ⟨134, true, (351007/500000)⟩⟩, ⟨.polynomial 23, [4, 77, 71], ⟨25, true, (153043/500000)⟩⟩, ⟨.polynomial 24, [10, 17, 59], ⟨16, true, (159947/500000)⟩⟩, ⟨.polynomial 25, [7, 75, 70], ⟨234, true, (333479/1000000)⟩⟩]
def state10 : List Endpoint := [⟨234, true, (333479/1000000)⟩, ⟨16, true, (159947/500000)⟩, ⟨25, true, (153043/500000)⟩, ⟨134, true, (351007/500000)⟩, ⟨24, true, (24453/125000)⟩, ⟨157, true, (119343/1000000)⟩, ⟨127, true, (111327/1000000)⟩, ⟨27, true, (60043/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 26, [74, 73, 13], ⟨259, true, (31397/100000)⟩⟩, ⟨.polynomial 27, [68, 16, 62], ⟨136, true, (154711/500000)⟩⟩, ⟨.polynomial 28, [69, 68, 23], ⟨139, true, (300829/1000000)⟩⟩, ⟨.polynomial 29, [3, 1, 26, 74, 55], ⟨236, true, (152359/1000000)⟩⟩, ⟨.polynomial 3, [81, 75, 80, 7, 60], ⟨146, true, (174447/1000000)⟩⟩, ⟨.polynomial 32, [77, 34, 8, 69, 56], ⟨145, true, (63487/500000)⟩⟩, ⟨.polynomial 4, [78, 68, 75, 70, 28], ⟨359, true, (50849/200000)⟩⟩, ⟨.polynomial 5, [10, 69, 4, 1, 57], ⟨149, true, (143529/1000000)⟩⟩]
def state11 : List Endpoint := [⟨149, true, (143529/1000000)⟩, ⟨359, true, (50849/200000)⟩, ⟨145, true, (63487/500000)⟩, ⟨146, true, (174447/1000000)⟩, ⟨236, true, (152359/1000000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨136, true, (154711/500000)⟩, ⟨259, true, (31397/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨149, true, (143529/1000000)⟩, ⟨359, true, (50849/200000)⟩, ⟨145, true, (63487/500000)⟩, ⟨146, true, (174447/1000000)⟩, ⟨236, true, (152359/1000000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨136, true, (154711/500000)⟩, ⟨259, true, (31397/100000)⟩, ⟨234, true, (333479/1000000)⟩, ⟨16, true, (159947/500000)⟩, ⟨25, true, (153043/500000)⟩, ⟨134, true, (351007/500000)⟩, ⟨24, true, (24453/125000)⟩, ⟨157, true, (119343/1000000)⟩, ⟨127, true, (111327/1000000)⟩, ⟨27, true, (60043/500000)⟩, ⟨679, true, (117029/1000000)⟩, ⟨126, true, (186029/500000)⟩, ⟨26, true, (152551/1000000)⟩, ⟨17, true, (120151/1000000)⟩, ⟨579, true, (12797/100000)⟩, ⟨347, true, (16669/50000)⟩, ⟨136, false, (583483/1000000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨123, true, (163207/500000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨345, false, (464017/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 26, 29, 31, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 6, [11, 37, 43, 3, 22], ⟨147, true, (139697/1000000)⟩⟩, ⟨.polynomial 31, [9, 20, 12, 16, 25, 58, 32], ⟨37, true, (11033/62500)⟩⟩, ⟨.polynomial 13, [50, 25, 4, 44, 13, 22, 29], ⟨479, true, (46353/250000)⟩⟩, ⟨.polynomial 15, [7, 55, 50], ⟨234, true, (338359/1000000)⟩⟩, ⟨.polynomial 17, [25, 33], ⟨357, true, (182163/1000000)⟩⟩, ⟨.polynomial 18, [1], ⟨123, true, (338359/1000000)⟩⟩, ⟨.polynomial 19, [8], ⟨134, false, (436513/500000)⟩⟩, ⟨.polynomial 19, [18], ⟨145, false, (148993/500000)⟩⟩]
def state12 : List Endpoint := [⟨145, false, (148993/500000)⟩, ⟨134, false, (436513/500000)⟩, ⟨123, true, (338359/1000000)⟩, ⟨357, true, (182163/1000000)⟩, ⟨234, true, (338359/1000000)⟩, ⟨479, true, (46353/250000)⟩, ⟨37, true, (11033/62500)⟩, ⟨147, true, (139697/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [43, 3, 64, 6, 63, 13, 46], ⟨179, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [42, 8, 28, 66, 27, 61, 26], ⟨267, true, (138513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 57, 62, 14, 25, 8, 67], ⟨67, true, (54293/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [43, 58, 63, 15, 5, 4], ⟨136, false, (579309/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [44, 59, 64, 16, 63, 57, 14], ⟨156, true, (26909/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [45, 60, 65, 17, 20, 14, 53], ⟨569, true, (73429/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [44, 27, 28, 64, 10, 62, 25], ⟨347, true, (335181/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [45, 28, 29, 65, 19, 59, 21], ⟨367, true, (12593/100000)⟩⟩]
def state13 : List Endpoint := [⟨367, true, (12593/100000)⟩, ⟨347, true, (335181/1000000)⟩, ⟨569, true, (73429/500000)⟩, ⟨156, true, (26909/125000)⟩, ⟨136, false, (579309/1000000)⟩, ⟨67, true, (54293/500000)⟩, ⟨267, true, (138513/1000000)⟩, ⟨179, true, (115051/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [46, 29, 30, 66, 68, 57, 19], ⟨467, true, (51083/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [43, 54, 7, 31, 24, 55, 3], ⟨579, true, (129743/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [43, 34, 67, 8, 76, 27, 73], ⟨17, true, (60843/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [48, 60, 63, 66, 78, 31, 29], ⟨26, true, (6251/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [49, 61, 64, 67, 14, 73, 71], ⟨126, true, (75843/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [50, 62, 65, 68, 63, 18, 3], ⟨679, true, (23777/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [15, 25, 28, 69, 18, 16], ⟨236, true, (77983/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [50, 36, 66, 18, 82, 33, 81], ⟨27, true, (24097/200000)⟩⟩]
def state14 : List Endpoint := [⟨27, true, (24097/200000)⟩, ⟨236, true, (77983/500000)⟩, ⟨679, true, (23777/200000)⟩, ⟨126, true, (75843/200000)⟩, ⟨26, true, (6251/40000)⟩, ⟨17, true, (60843/500000)⟩, ⟨579, true, (129743/1000000)⟩, ⟨467, true, (51083/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [12, 61, 8, 67, 18, 3], ⟨127, true, (28799/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 62, 9, 68, 70, 12], ⟨157, true, (120603/1000000)⟩⟩, ⟨.polynomial 21, [36, 60], ⟨24, true, (197623/1000000)⟩⟩, ⟨.polynomial 22, [10, 64], ⟨134, true, (10969/15625)⟩⟩, ⟨.polynomial 23, [4, 84, 78], ⟨25, true, (61297/200000)⟩⟩, ⟨.polynomial 24, [10, 18, 66], ⟨16, true, (40409/125000)⟩⟩, ⟨.polynomial 25, [7, 82, 77], ⟨234, true, (170983/500000)⟩⟩, ⟨.polynomial 26, [81, 80, 13], ⟨259, true, (315743/1000000)⟩⟩]
def state15 : List Endpoint := [⟨259, true, (315743/1000000)⟩, ⟨234, true, (170983/500000)⟩, ⟨16, true, (40409/125000)⟩, ⟨25, true, (61297/200000)⟩, ⟨134, true, (10969/15625)⟩, ⟨24, true, (197623/1000000)⟩, ⟨157, true, (120603/1000000)⟩, ⟨127, true, (28799/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨259, true, (315743/1000000)⟩, ⟨234, true, (170983/500000)⟩, ⟨16, true, (40409/125000)⟩, ⟨25, true, (61297/200000)⟩, ⟨134, true, (10969/15625)⟩, ⟨24, true, (197623/1000000)⟩, ⟨157, true, (120603/1000000)⟩, ⟨127, true, (28799/250000)⟩, ⟨27, true, (24097/200000)⟩, ⟨679, true, (23777/200000)⟩, ⟨126, true, (75843/200000)⟩, ⟨26, true, (6251/40000)⟩, ⟨17, true, (60843/500000)⟩, ⟨579, true, (129743/1000000)⟩, ⟨467, true, (51083/500000)⟩, ⟨367, true, (12593/100000)⟩, ⟨347, true, (335181/1000000)⟩, ⟨136, false, (579309/1000000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨145, false, (148993/500000)⟩, ⟨134, false, (436513/500000)⟩, ⟨123, true, (338359/1000000)⟩, ⟨149, true, (143529/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨345, false, (464017/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 20, 23, 24, 25, 26, 32, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 27, [41, 15, 35], ⟨136, true, (31193/100000)⟩⟩, ⟨.polynomial 28, [42, 41, 19], ⟨139, true, (301051/1000000)⟩⟩, ⟨.polynomial 33, [16, 39, 36], ⟨478, true, (144083/500000)⟩⟩, ⟨.polynomial 29, [4, 2, 24, 48, 23], ⟨236, true, (158227/1000000)⟩⟩, ⟨.polynomial 3, [55, 49, 54, 8, 34], ⟨146, true, (10903/62500)⟩⟩, ⟨.polynomial 32, [51, 27, 9, 43, 31], ⟨145, true, (12759/100000)⟩⟩, ⟨.polynomial 4, [52, 42, 49, 44, 25], ⟨359, true, (15897/62500)⟩⟩, ⟨.polynomial 5, [11, 43, 5, 1, 32], ⟨149, true, (71913/500000)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (71913/500000)⟩, ⟨359, true, (15897/62500)⟩, ⟨145, true, (12759/100000)⟩, ⟨146, true, (10903/62500)⟩, ⟨236, true, (158227/1000000)⟩, ⟨478, true, (144083/500000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨136, true, (31193/100000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 6, [12, 43, 49, 3, 25], ⟨147, true, (4397/31250)⟩⟩, ⟨.polynomial 31, [10, 21, 13, 17, 30, 64, 38], ⟨37, true, (89939/500000)⟩⟩, ⟨.polynomial 13, [56, 28, 4, 50, 14, 23, 35], ⟨479, true, (23413/125000)⟩⟩, ⟨.polynomial 15, [7, 61, 56], ⟨234, true, (344227/1000000)⟩⟩, ⟨.polynomial 17, [28, 39], ⟨357, true, (45787/250000)⟩⟩, ⟨.polynomial 18, [1], ⟨123, true, (344227/1000000)⟩⟩, ⟨.polynomial 19, [8], ⟨134, false, (87241/100000)⟩⟩, ⟨.polynomial 19, [19], ⟨145, false, (4656/15625)⟩⟩]
def state17 : List Endpoint := [⟨145, false, (4656/15625)⟩, ⟨134, false, (87241/100000)⟩, ⟨123, true, (344227/1000000)⟩, ⟨357, true, (45787/250000)⟩, ⟨234, true, (344227/1000000)⟩, ⟨479, true, (23413/125000)⟩, ⟨37, true, (89939/500000)⟩, ⟨147, true, (4397/31250)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [49, 3, 70, 6, 69, 14, 52], ⟨179, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [48, 8, 29, 72, 28, 67, 27], ⟨267, true, (140173/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 63, 68, 14, 26, 8, 73], ⟨67, true, (21823/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [49, 64, 69, 15, 5, 4], ⟨136, false, (14451/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [50, 65, 70, 16, 69, 63, 14], ⟨156, true, (107857/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [51, 66, 71, 17, 21, 14, 59], ⟨569, true, (147123/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [50, 28, 29, 70, 10, 68, 26], ⟨347, true, (5252/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [51, 29, 30, 71, 19, 65, 22], ⟨367, true, (127159/1000000)⟩⟩]
def state18 : List Endpoint := [⟨367, true, (127159/1000000)⟩, ⟨347, true, (5252/15625)⟩, ⟨569, true, (147123/1000000)⟩, ⟨156, true, (107857/500000)⟩, ⟨136, false, (14451/25000)⟩, ⟨67, true, (21823/200000)⟩, ⟨267, true, (140173/1000000)⟩, ⟨179, true, (4603/40000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [48, 59, 6, 31, 24, 60, 2], ⟨579, true, (130301/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [48, 34, 72, 7, 81, 27, 78], ⟨17, true, (122113/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [53, 65, 68, 71, 83, 31, 29], ⟨26, true, (39189/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [54, 66, 69, 72, 13, 78, 76], ⟨126, true, (382731/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [55, 67, 70, 73, 68, 17, 3], ⟨679, true, (7461/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [14, 24, 28, 74, 17, 15], ⟨236, true, (159773/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [55, 36, 71, 17, 87, 33, 86], ⟨27, true, (15067/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 66, 7, 72, 17, 3], ⟨127, true, (116959/1000000)⟩⟩]
def state19 : List Endpoint := [⟨127, true, (116959/1000000)⟩, ⟨27, true, (15067/125000)⟩, ⟨236, true, (159773/1000000)⟩, ⟨679, true, (7461/62500)⟩, ⟨126, true, (382731/1000000)⟩, ⟨26, true, (39189/250000)⟩, ⟨17, true, (122113/1000000)⟩, ⟨579, true, (130301/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨127, true, (116959/1000000)⟩, ⟨27, true, (15067/125000)⟩, ⟨236, true, (159773/1000000)⟩, ⟨679, true, (7461/62500)⟩, ⟨126, true, (382731/1000000)⟩, ⟨26, true, (39189/250000)⟩, ⟨17, true, (122113/1000000)⟩, ⟨579, true, (130301/1000000)⟩, ⟨367, true, (127159/1000000)⟩, ⟨347, true, (5252/15625)⟩, ⟨156, true, (107857/500000)⟩, ⟨136, false, (14451/25000)⟩, ⟨67, true, (21823/200000)⟩, ⟨179, true, (4603/40000)⟩, ⟨145, false, (4656/15625)⟩, ⟨134, false, (87241/100000)⟩, ⟨123, true, (344227/1000000)⟩, ⟨149, true, (71913/500000)⟩, ⟨146, true, (10903/62500)⟩, ⟨478, true, (144083/500000)⟩, ⟨25, true, (61297/200000)⟩, ⟨134, true, (10969/15625)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨345, false, (464017/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 24, 27, 29, 35, 36, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [11, 33, 8, 39, 21, 18], ⟨147, true, (35253/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 34, 9, 40, 42, 11], ⟨157, true, (120939/1000000)⟩⟩, ⟨.polynomial 21, [22, 33], ⟨24, true, (4947/25000)⟩⟩, ⟨.polynomial 23, [4, 55, 49], ⟨25, true, (38317/125000)⟩⟩, ⟨.polynomial 24, [10, 16, 37], ⟨16, true, (81057/250000)⟩⟩, ⟨.polynomial 25, [7, 53, 48], ⟨234, true, (345773/1000000)⟩⟩, ⟨.polynomial 26, [52, 51, 13], ⟨259, true, (316301/1000000)⟩⟩, ⟨.polynomial 27, [46, 15, 40], ⟨136, true, (313159/1000000)⟩⟩]
def state20 : List Endpoint := [⟨136, true, (313159/1000000)⟩, ⟨259, true, (316301/1000000)⟩, ⟨234, true, (345773/1000000)⟩, ⟨16, true, (81057/250000)⟩, ⟨25, true, (38317/125000)⟩, ⟨24, true, (4947/25000)⟩, ⟨157, true, (120939/1000000)⟩, ⟨147, true, (35253/250000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 28, [47, 46, 21], ⟨139, true, (12043/40000)⟩⟩, ⟨.polynomial 29, [3, 1, 25, 52, 24], ⟨236, true, (160813/1000000)⟩⟩, ⟨.polynomial 32, [54, 27, 31, 46, 35], ⟨145, true, (12769/100000)⟩⟩, ⟨.polynomial 4, [55, 45, 52, 47, 25], ⟨359, true, (254353/1000000)⟩⟩, ⟨.polynomial 5, [33, 46, 3, 1, 36], ⟨149, true, (2248/15625)⟩⟩, ⟨.polynomial 31, [7, 19, 34, 14, 29, 66, 41], ⟨37, true, (90619/500000)⟩⟩, ⟨.polynomial 13, [58, 27, 3, 52, 35, 21, 38], ⟨479, true, (18787/100000)⟩⟩, ⟨.polynomial 15, [5, 63, 58], ⟨234, true, (346813/1000000)⟩⟩]
def state21 : List Endpoint := [⟨234, true, (346813/1000000)⟩, ⟨479, true, (18787/100000)⟩, ⟨37, true, (90619/500000)⟩, ⟨149, true, (2248/15625)⟩, ⟨359, true, (254353/1000000)⟩, ⟨145, true, (12769/100000)⟩, ⟨236, true, (160813/1000000)⟩, ⟨139, true, (12043/40000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 17, [25, 42], ⟨357, true, (36733/200000)⟩⟩, ⟨.polynomial 18, [1], ⟨123, true, (346813/1000000)⟩⟩, ⟨.polynomial 19, [7], ⟨134, false, (87231/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [51, 2, 71, 5, 70, 10, 53], ⟨179, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [50, 19, 26, 73, 25, 68, 24], ⟨267, true, (140723/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [50, 64, 69, 11, 22, 7, 74], ⟨67, true, (109313/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [51, 65, 70, 12, 4, 3], ⟨136, false, (144401/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [52, 66, 71, 13, 70, 64, 12], ⟨156, true, (107893/500000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (107893/500000)⟩, ⟨136, false, (144401/250000)⟩, ⟨67, true, (109313/1000000)⟩, ⟨267, true, (140723/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨134, false, (87231/100000)⟩, ⟨123, true, (346813/1000000)⟩, ⟨357, true, (36733/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [53, 67, 72, 14, 17, 12, 60], ⟨569, true, (73601/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [52, 23, 25, 71, 9, 69, 46], ⟨347, true, (336533/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [53, 24, 26, 72, 16, 66, 18], ⟨367, true, (63851/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [50, 60, 6, 27, 20, 61, 2], ⟨579, true, (65259/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [50, 31, 73, 7, 82, 23, 79], ⟨17, true, (61117/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [55, 66, 69, 72, 84, 26, 25], ⟨26, true, (78409/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [56, 67, 70, 73, 12, 79, 77], ⟨126, true, (383393/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [57, 68, 71, 74, 69, 16, 3], ⟨679, true, (119533/1000000)⟩⟩]
def state23 : List Endpoint := [⟨679, true, (119533/1000000)⟩, ⟨126, true, (383393/1000000)⟩, ⟨26, true, (78409/500000)⟩, ⟨17, true, (61117/500000)⟩, ⟨579, true, (65259/500000)⟩, ⟨367, true, (63851/500000)⟩, ⟨347, true, (336533/1000000)⟩, ⟨569, true, (73601/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨679, true, (119533/1000000)⟩, ⟨126, true, (383393/1000000)⟩, ⟨26, true, (78409/500000)⟩, ⟨17, true, (61117/500000)⟩, ⟨579, true, (65259/500000)⟩, ⟨367, true, (63851/500000)⟩, ⟨347, true, (336533/1000000)⟩, ⟨156, true, (107893/500000)⟩, ⟨136, false, (144401/250000)⟩, ⟨67, true, (109313/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨134, false, (87231/100000)⟩, ⟨123, true, (346813/1000000)⟩, ⟨357, true, (36733/200000)⟩, ⟨234, true, (346813/1000000)⟩, ⟨149, true, (2248/15625)⟩, ⟨359, true, (254353/1000000)⟩, ⟨136, true, (313159/1000000)⟩, ⟨25, true, (38317/125000)⟩, ⟨157, true, (120939/1000000)⟩, ⟨146, true, (10903/62500)⟩, ⟨478, true, (144083/500000)⟩, ⟨134, true, (10969/15625)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨345, false, (464017/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 19, 20, 24, 28, 30, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [11, 20, 17, 43, 14, 12], ⟨236, true, (4037/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [26, 20, 40, 14, 56, 19, 55], ⟨27, true, (120543/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [10, 35, 7, 41, 14, 3], ⟨127, true, (11757/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [11, 36, 8, 42, 25, 23], ⟨147, true, (141119/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 37, 9, 43, 45, 11], ⟨157, true, (60521/500000)⟩⟩, ⟨.polynomial 21, [23, 37], ⟨24, true, (197913/1000000)⟩⟩, ⟨.polynomial 23, [4, 58, 52], ⟨25, true, (306543/1000000)⟩⟩, ⟨.polynomial 24, [10, 16, 40], ⟨16, true, (324547/1000000)⟩⟩]
def state24 : List Endpoint := [⟨16, true, (324547/1000000)⟩, ⟨25, true, (306543/1000000)⟩, ⟨24, true, (197913/1000000)⟩, ⟨157, true, (60521/500000)⟩, ⟨147, true, (141119/1000000)⟩, ⟨127, true, (11757/100000)⟩, ⟨27, true, (120543/1000000)⟩, ⟨236, true, (4037/25000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 25, [7, 56, 51], ⟨234, true, (8687/25000)⟩⟩, ⟨.polynomial 26, [55, 54, 13], ⟨259, true, (158259/500000)⟩⟩, ⟨.polynomial 27, [49, 15, 43], ⟨136, true, (156851/500000)⟩⟩, ⟨.polynomial 28, [50, 49, 21], ⟨139, true, (301077/1000000)⟩⟩, ⟨.polynomial 29, [3, 1, 24, 55, 23], ⟨236, true, (10121/62500)⟩⟩, ⟨.polynomial 32, [57, 28, 35, 49, 39], ⟨145, true, (63853/500000)⟩⟩, ⟨.polynomial 5, [36, 48, 2, 0, 39], ⟨149, true, (143879/1000000)⟩⟩, ⟨.polynomial 31, [6, 18, 37, 13, 27, 68, 44], ⟨37, true, (45451/250000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (45451/250000)⟩, ⟨149, true, (143879/1000000)⟩, ⟨145, true, (63853/500000)⟩, ⟨236, true, (10121/62500)⟩, ⟨139, true, (301077/1000000)⟩, ⟨136, true, (156851/500000)⟩, ⟨259, true, (158259/500000)⟩, ⟨234, true, (8687/25000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 13, [60, 26, 2, 54, 38, 20, 41], ⟨479, true, (47021/250000)⟩⟩, ⟨.polynomial 15, [4, 65, 60], ⟨234, true, (10873/31250)⟩⟩, ⟨.polynomial 17, [24, 45], ⟨357, true, (91943/500000)⟩⟩, ⟨.polynomial 18, [1], ⟨123, true, (10873/31250)⟩⟩, ⟨.polynomial 19, [6], ⟨134, false, (436147/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [52, 17, 24, 74, 23, 69, 22], ⟨267, true, (70413/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 65, 70, 9, 20, 6, 75], ⟨67, true, (54697/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [53, 66, 71, 10, 3, 2], ⟨136, false, (288717/500000)⟩⟩]
def state26 : List Endpoint := [⟨136, false, (288717/500000)⟩, ⟨67, true, (54697/500000)⟩, ⟨267, true, (70413/500000)⟩, ⟨134, false, (436147/500000)⟩, ⟨123, true, (10873/31250)⟩, ⟨357, true, (91943/500000)⟩, ⟨234, true, (10873/31250)⟩, ⟨479, true, (47021/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [54, 67, 72, 11, 71, 65, 10], ⟨156, true, (215797/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [55, 68, 73, 12, 15, 41, 61], ⟨569, true, (4601/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [54, 21, 23, 72, 13, 66, 15], ⟨367, true, (1999/15625)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [51, 60, 5, 24, 17, 61, 1], ⟨579, true, (130597/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [51, 28, 73, 6, 82, 20, 79], ⟨17, true, (61137/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [56, 66, 69, 72, 84, 23, 22], ⟨26, true, (78413/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [57, 67, 70, 73, 10, 79, 77], ⟨126, true, (191809/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [58, 68, 71, 74, 69, 14, 3], ⟨679, true, (14949/125000)⟩⟩]
def state27 : List Endpoint := [⟨679, true, (14949/125000)⟩, ⟨126, true, (191809/500000)⟩, ⟨26, true, (78413/500000)⟩, ⟨17, true, (61137/500000)⟩, ⟨579, true, (130597/1000000)⟩, ⟨367, true, (1999/15625)⟩, ⟨569, true, (4601/31250)⟩, ⟨156, true, (215797/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨679, true, (14949/125000)⟩, ⟨126, true, (191809/500000)⟩, ⟨26, true, (78413/500000)⟩, ⟨17, true, (61137/500000)⟩, ⟨579, true, (130597/1000000)⟩, ⟨367, true, (1999/15625)⟩, ⟨156, true, (215797/1000000)⟩, ⟨136, false, (288717/500000)⟩, ⟨67, true, (54697/500000)⟩, ⟨134, false, (436147/500000)⟩, ⟨123, true, (10873/31250)⟩, ⟨357, true, (91943/500000)⟩, ⟨234, true, (10873/31250)⟩, ⟨149, true, (143879/1000000)⟩, ⟨136, true, (156851/500000)⟩, ⟨25, true, (306543/1000000)⟩, ⟨157, true, (60521/500000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨359, true, (254353/1000000)⟩, ⟨146, true, (10903/62500)⟩, ⟨478, true, (144083/500000)⟩, ⟨134, true, (10969/15625)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨345, false, (464017/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 17, 21, 25, 27, 42, 48, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [9, 19, 14, 42, 12, 10], ⟨236, true, (162223/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [25, 17, 39, 12, 55, 16, 54], ⟨27, true, (3767/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 34, 7, 40, 12, 3], ⟨127, true, (58911/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 35, 8, 41, 24, 22], ⟨147, true, (3529/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 36, 9, 42, 44, 10], ⟨157, true, (121079/1000000)⟩⟩, ⟨.polynomial 21, [20, 36], ⟨24, true, (98959/500000)⟩⟩, ⟨.polynomial 23, [4, 57, 51], ⟨25, true, (19159/62500)⟩⟩, ⟨.polynomial 24, [10, 15, 39], ⟨16, true, (81167/250000)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (81167/250000)⟩, ⟨25, true, (19159/62500)⟩, ⟨24, true, (98959/500000)⟩, ⟨157, true, (121079/1000000)⟩, ⟨147, true, (3529/25000)⟩, ⟨127, true, (58911/500000)⟩, ⟨27, true, (3767/31250)⟩, ⟨236, true, (162223/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 25, [7, 55, 50], ⟨234, true, (348223/1000000)⟩⟩, ⟨.polynomial 26, [54, 53, 13], ⟨259, true, (316597/1000000)⟩⟩, ⟨.polynomial 27, [48, 15, 42], ⟨136, true, (19621/62500)⟩⟩, ⟨.polynomial 29, [2, 0, 21, 53, 20], ⟨236, true, (162419/1000000)⟩⟩, ⟨.polynomial 32, [55, 25, 33, 47, 37], ⟨145, true, (31927/250000)⟩⟩, ⟨.polynomial 31, [4, 16, 34, 11, 23, 65, 41], ⟨37, true, (45511/250000)⟩⟩, ⟨.polynomial 13, [57, 31, 1, 51, 35, 18, 38], ⟨479, true, (188161/1000000)⟩⟩, ⟨.polynomial 15, [3, 62, 57], ⟨234, true, (348419/1000000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (348419/1000000)⟩, ⟨479, true, (188161/1000000)⟩, ⟨37, true, (45511/250000)⟩, ⟨145, true, (31927/250000)⟩, ⟨236, true, (162419/1000000)⟩, ⟨136, true, (19621/62500)⟩, ⟨259, true, (316597/1000000)⟩, ⟨234, true, (348223/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 18, [0], ⟨123, true, (348419/1000000)⟩⟩, ⟨.polynomial 19, [4], ⟨134, false, (218073/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [48, 14, 21, 70, 20, 65, 19], ⟨267, true, (70429/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 61, 66, 7, 17, 5, 71], ⟨67, true, (27357/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [49, 62, 67, 8, 3, 2], ⟨136, false, (115473/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [50, 63, 68, 9, 67, 61, 8], ⟨156, true, (215799/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [51, 64, 69, 10, 12, 40, 57], ⟨569, true, (147243/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [50, 18, 20, 68, 11, 62, 12], ⟨367, true, (128037/1000000)⟩⟩]
def state30 : List Endpoint := [⟨367, true, (128037/1000000)⟩, ⟨569, true, (147243/1000000)⟩, ⟨156, true, (215799/1000000)⟩, ⟨136, false, (115473/200000)⟩, ⟨67, true, (27357/250000)⟩, ⟨267, true, (70429/500000)⟩, ⟨134, false, (218073/250000)⟩, ⟨123, true, (348419/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [47, 56, 5, 21, 14, 57, 1], ⟨579, true, (32657/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [47, 25, 69, 6, 78, 17, 75], ⟨17, true, (122289/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [52, 62, 65, 68, 80, 20, 19], ⟨26, true, (156827/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [53, 63, 66, 69, 10, 75, 73], ⟨126, true, (76743/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [54, 64, 67, 70, 65, 13, 3], ⟨679, true, (59807/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [11, 48, 18, 71, 13, 12], ⟨236, true, (81271/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 62, 6, 68, 13, 2], ⟨127, true, (117929/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 63, 7, 69, 52, 50], ⟨147, true, (141177/1000000)⟩⟩]
def state31 : List Endpoint := [⟨147, true, (141177/1000000)⟩, ⟨127, true, (117929/1000000)⟩, ⟨236, true, (81271/500000)⟩, ⟨679, true, (59807/500000)⟩, ⟨126, true, (76743/200000)⟩, ⟨26, true, (156827/1000000)⟩, ⟨17, true, (122289/1000000)⟩, ⟨579, true, (32657/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨147, true, (141177/1000000)⟩, ⟨127, true, (117929/1000000)⟩, ⟨236, true, (81271/500000)⟩, ⟨679, true, (59807/500000)⟩, ⟨126, true, (76743/200000)⟩, ⟨26, true, (156827/1000000)⟩, ⟨17, true, (122289/1000000)⟩, ⟨579, true, (32657/250000)⟩, ⟨367, true, (128037/1000000)⟩, ⟨156, true, (215799/1000000)⟩, ⟨136, false, (115473/200000)⟩, ⟨67, true, (27357/250000)⟩, ⟨134, false, (218073/250000)⟩, ⟨123, true, (348419/1000000)⟩, ⟨145, true, (31927/250000)⟩, ⟨27, true, (3767/31250)⟩, ⟨179, true, (115077/1000000)⟩, ⟨359, true, (254353/1000000)⟩, ⟨146, true, (10903/62500)⟩, ⟨478, true, (144083/500000)⟩, ⟨134, true, (10969/15625)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨345, false, (464017/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 19, 30, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 29, 8, 35, 37, 9], ⟨157, true, (60547/500000)⟩⟩, ⟨.polynomial 24, [7, 12, 30], ⟨16, true, (324717/1000000)⟩⟩, ⟨.polynomial 25, [4, 46, 41], ⟨234, true, (174271/500000)⟩⟩, ⟨.polynomial 26, [45, 44, 10], ⟨259, true, (79157/250000)⟩⟩, ⟨.polynomial 27, [39, 12, 33], ⟨136, true, (314037/1000000)⟩⟩, ⟨.polynomial 29, [2, 0, 18, 44, 17], ⟨236, true, (81313/500000)⟩⟩, ⟨.polynomial 31, [3, 12, 26, 21, 19, 54, 32], ⟨37, true, (36429/200000)⟩⟩, ⟨.polynomial 13, [47, 23, 21, 41, 27, 14, 30], ⟨479, true, (188191/1000000)⟩⟩]
def state32 : List Endpoint := [⟨479, true, (188191/1000000)⟩, ⟨37, true, (36429/200000)⟩, ⟨236, true, (81313/500000)⟩, ⟨136, true, (314037/1000000)⟩, ⟨259, true, (79157/250000)⟩, ⟨234, true, (174271/500000)⟩, ⟨16, true, (324717/1000000)⟩, ⟨157, true, (60547/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 15, [2, 52, 47], ⟨234, true, (174313/500000)⟩⟩, ⟨.polynomial 18, [0], ⟨123, true, (174313/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [38, 10, 16, 58, 15, 54, 14], ⟨267, true, (17609/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 50, 55, 5, 26, 4, 59], ⟨67, true, (54721/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [39, 51, 56, 6, 2, 24], ⟨136, false, (72167/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [40, 52, 57, 7, 9, 30, 45], ⟨569, true, (9203/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [39, 13, 15, 56, 8, 50, 9], ⟨367, true, (1601/12500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [37, 44, 4, 16, 11, 45, 1], ⟨579, true, (1633/12500)⟩⟩]
def state33 : List Endpoint := [⟨579, true, (1633/12500)⟩, ⟨367, true, (1601/12500)⟩, ⟨569, true, (9203/62500)⟩, ⟨136, false, (72167/125000)⟩, ⟨67, true, (54721/500000)⟩, ⟨267, true, (17609/125000)⟩, ⟨123, true, (174313/500000)⟩, ⟨234, true, (174313/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [37, 19, 57, 5, 65, 14, 63], ⟨17, true, (15287/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [41, 50, 53, 56, 7, 62, 60], ⟨126, true, (95939/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [42, 51, 54, 57, 52, 10, 2], ⟨679, true, (59811/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [31, 37, 14, 58, 10, 9], ⟨236, true, (162679/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 49, 5, 55, 10, 2], ⟨127, true, (4719/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 50, 6, 56, 41, 39], ⟨147, true, (2206/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 51, 7, 57, 59, 31], ⟨157, true, (1211/10000)⟩⟩, ⟨.polynomial 24, [6, 11, 52], ⟨16, true, (162369/500000)⟩⟩]
def state34 : List Endpoint := [⟨16, true, (162369/500000)⟩, ⟨157, true, (1211/10000)⟩, ⟨147, true, (2206/15625)⟩, ⟨127, true, (4719/40000)⟩, ⟨236, true, (162679/1000000)⟩, ⟨679, true, (59811/500000)⟩, ⟨126, true, (95939/250000)⟩, ⟨17, true, (15287/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 25, [4, 68, 63], ⟨234, true, (348679/1000000)⟩⟩, ⟨.polynomial 26, [67, 66, 9], ⟨259, true, (1979/6250)⟩⟩, ⟨.polynomial 27, [61, 11, 55], ⟨136, true, (1963/6250)⟩⟩, ⟨.polynomial 29, [2, 0, 17, 66, 39], ⟨236, true, (32543/200000)⟩⟩, ⟨.polynomial 31, [3, 11, 48, 43, 18, 76, 54], ⟨37, true, (182189/1000000)⟩⟩, ⟨.polynomial 15, [1, 73, 68], ⟨234, true, (69743/200000)⟩⟩, ⟨.polynomial 18, [0], ⟨123, true, (69743/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [59, 9, 14, 79, 36, 75, 13], ⟨267, true, (70439/500000)⟩⟩]
def state35 : List Endpoint := [⟨267, true, (70439/500000)⟩, ⟨123, true, (69743/200000)⟩, ⟨234, true, (69743/200000)⟩, ⟨37, true, (182189/1000000)⟩, ⟨236, true, (32543/200000)⟩, ⟨136, true, (1963/6250)⟩, ⟨259, true, (1979/6250)⟩, ⟨234, true, (348679/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨267, true, (70439/500000)⟩, ⟨123, true, (69743/200000)⟩, ⟨234, true, (69743/200000)⟩, ⟨37, true, (182189/1000000)⟩, ⟨236, true, (32543/200000)⟩, ⟨136, true, (1963/6250)⟩, ⟨259, true, (1979/6250)⟩, ⟨16, true, (162369/500000)⟩, ⟨157, true, (1211/10000)⟩, ⟨127, true, (4719/40000)⟩, ⟨679, true, (59811/500000)⟩, ⟨156, true, (215799/1000000)⟩, ⟨134, false, (218073/250000)⟩, ⟨27, true, (3767/31250)⟩, ⟨359, true, (254353/1000000)⟩, ⟨146, true, (10903/62500)⟩, ⟨478, true, (144083/500000)⟩, ⟨134, true, (10969/15625)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨345, false, (464017/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 41, 44, 47, 49, 50, 51, 52, 53, 54, 56, 57, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [22, 32, 37, 4, 13, 3, 41], ⟨67, true, (109449/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [23, 33, 38, 5, 2, 13], ⟨136, false, (577323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [24, 34, 39, 6, 8, 16, 28], ⟨569, true, (147249/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [24, 11, 12, 38, 7, 32, 8], ⟨367, true, (64049/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [23, 27, 4, 13, 10, 28, 1], ⟨579, true, (65323/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [23, 15, 39, 5, 47, 12, 45], ⟨17, true, (61149/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [26, 33, 35, 38, 7, 44, 42], ⟨126, true, (191887/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [19, 22, 12, 39, 9, 8], ⟨236, true, (162737/1000000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (162737/1000000)⟩, ⟨126, true, (191887/500000)⟩, ⟨17, true, (61149/500000)⟩, ⟨579, true, (65323/500000)⟩, ⟨367, true, (64049/500000)⟩, ⟨569, true, (147249/1000000)⟩, ⟨136, false, (577323/1000000)⟩, ⟨67, true, (109449/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [6, 31, 4, 36, 9, 1], ⟨127, true, (23599/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [7, 32, 5, 37, 39, 20], ⟨157, true, (121103/1000000)⟩⟩, ⟨.polynomial 24, [4, 9, 33], ⟨16, true, (324747/1000000)⟩⟩, ⟨.polynomial 25, [3, 48, 43], ⟨234, true, (348737/1000000)⟩⟩, ⟨.polynomial 26, [47, 46, 7], ⟨259, true, (158323/500000)⟩⟩, ⟨.polynomial 27, [41, 9, 36], ⟨136, true, (157049/500000)⟩⟩, ⟨.polynomial 29, [2, 0, 15, 46, 26], ⟨236, true, (2543/15625)⟩⟩, ⟨.polynomial 15, [0, 52, 47], ⟨234, true, (21797/62500)⟩⟩]
def state37 : List Endpoint := [⟨234, true, (21797/62500)⟩, ⟨236, true, (2543/15625)⟩, ⟨136, true, (157049/500000)⟩, ⟨259, true, (158323/500000)⟩, ⟨234, true, (348737/1000000)⟩, ⟨16, true, (324747/1000000)⟩, ⟨157, true, (121103/1000000)⟩, ⟨127, true, (23599/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨234, true, (21797/62500)⟩, ⟨136, true, (157049/500000)⟩, ⟨259, true, (158323/500000)⟩, ⟨16, true, (324747/1000000)⟩, ⟨157, true, (121103/1000000)⟩, ⟨127, true, (23599/200000)⟩, ⟨134, false, (218073/250000)⟩, ⟨146, true, (10903/62500)⟩, ⟨478, true, (144083/500000)⟩, ⟨134, true, (10969/15625)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 2, 3, 5, 6, 7, 28, 31, 32, 33, 37, 39, 40, 41, 45, 47, 48, 49, 50, 51, 53, 55, 56, 57, 58, 59] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 18, [0], ⟨123, true, (21797/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [11, 5, 6, 20, 1, 18, 10], ⟨347, true, (336831/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [8, 9, 3, 18, 2, 1], ⟨236, true, (81381/500000)⟩⟩]
def state38 : List Endpoint := [⟨236, true, (81381/500000)⟩, ⟨347, true, (336831/1000000)⟩, ⟨123, true, (21797/62500)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-158323/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-10969/15625),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-81381/500000),[])]
def factor5 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-324747/1000000),[])]
def factor6 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-144083/500000),[])]
def factor7 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-336831/1000000),[])]
def factor8 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5]),(-1,[3])]
def factor11 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation12
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation12
def factor12 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor13 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor19 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨259, true, (158323/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((158323/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (10969/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((10969/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (81381/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((81381/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (324747/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((324747/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (144083/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((144083/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (336831/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((336831/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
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
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation12.terms (by simpa [CoordinateRelation12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation12.terms) hs (by decide +kernel) hr
    unfold factor12
    norm_num [CoordinateRelation12.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨345, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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

def terminalBox : Box := [((124061/1000000),(499779/1000000)), ((15553/125000),(451853/1000000)), ((35441/62500),(873559/1000000)), ((35441/62500),(42387/50000)), ((35441/62500),(42387/50000)), ((35441/62500),(871501/1000000)), ((40801/62500),(873627/1000000)), ((217123/1000000),(157353/250000)), ((217/1000),(29319/50000)), ((156329/500000),(709383/1000000)), ((91417/125000),1), ((124061/1000000),(98357/200000)), ((15553/125000),(271467/500000)), ((146781/200000),1)]

def box0 : Box := [((31/251),(126497/250000)), ((31/251),(470329/1000000)), ((535983/1000000),(220/251)), ((137741/250000),(220/251)), ((535983/1000000),(220/251)), ((535983/1000000),(220/251)), ((628943/1000000),(220/251)), ((108077/500000),(161721/250000)), ((43301/200000),(148191/250000)), ((1529/5000),(713673/1000000)), ((707471/1000000),1), ((31/251),(508699/1000000)), ((31/251),(559849/1000000)), ((707471/1000000),1)]
def cutGroup0 : List Cut := [⟨0,12,false,(559849/1000000)⟩, ⟨1,10,true,(707471/1000000)⟩, ⟨2,3,true,(137741/250000)⟩, ⟨3,13,true,(707471/1000000)⟩, ⟨4,7,true,(108077/500000)⟩, ⟨5,0,false,(126497/250000)⟩, ⟨6,11,false,(508699/1000000)⟩, ⟨7,8,false,(148191/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(126497/250000)), ((31/251),(470329/1000000)), ((137741/250000),(220/251)), ((69977/125000),(220/251)), ((137741/250000),(42979/50000)), ((137741/250000),(220/251)), ((628983/1000000),(220/251)), ((108077/500000),(161721/250000)), ((43301/200000),(148191/250000)), ((77263/250000),(713673/1000000)), ((720341/1000000),1), ((31/251),(508699/1000000)), ((31/251),(559849/1000000)), ((707471/1000000),1)]
def cutGroup1 : List Cut := [⟨8,9,true,(77263/250000)⟩, ⟨9,6,true,(628983/1000000)⟩, ⟨10,5,true,(137741/250000)⟩, ⟨11,4,true,(137741/250000)⟩, ⟨12,2,true,(137741/250000)⟩, ⟨1,10,true,(720341/1000000)⟩, ⟨13,4,false,(42979/50000)⟩, ⟨2,3,true,(69977/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(503149/1000000)), ((31/251),(470329/1000000)), ((137741/250000),(220/251)), ((69977/125000),(174731/200000)), ((137741/250000),(42979/50000)), ((69977/125000),(174731/200000)), ((160991/250000),(220/251)), ((108077/500000),(161721/250000)), ((43301/200000),(148191/250000)), ((310969/1000000),(44471/62500)), ((720341/1000000),1), ((31/251),(508699/1000000)), ((31/251),(559849/1000000)), ((361837/500000),1)]
def cutGroup2 : List Cut := [⟨3,5,false,(174731/200000)⟩, ⟨3,13,true,(361837/500000)⟩, ⟨5,0,false,(503149/1000000)⟩, ⟨14,9,false,(44471/62500)⟩, ⟨8,9,true,(310969/1000000)⟩, ⟨9,6,true,(160991/250000)⟩, ⟨10,3,false,(174731/200000)⟩, ⟨10,5,true,(69977/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123661/1000000),(503149/1000000)), ((4959/40000),(459839/1000000)), ((69977/125000),(35041/40000)), ((69977/125000),(42979/50000)), ((69977/125000),(42979/50000)), ((69977/125000),(174731/200000)), ((160991/250000),(220/251)), ((108077/500000),(161721/250000)), ((43301/200000),(148191/250000)), ((310969/1000000),(44471/62500)), ((720341/1000000),1), ((31/251),(508699/1000000)), ((4959/40000),(559849/1000000)), ((361837/500000),1)]
def cutGroup3 : List Cut := [⟨15,2,false,(35041/40000)⟩, ⟨16,12,true,(4959/40000)⟩, ⟨17,1,true,(4959/40000)⟩, ⟨11,3,false,(42979/50000)⟩, ⟨11,4,true,(69977/125000)⟩, ⟨18,1,false,(459839/1000000)⟩, ⟨12,2,true,(69977/125000)⟩, ⟨19,0,true,(123661/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123661/1000000),(503149/1000000)), ((31/250),(459839/1000000)), ((69977/125000),(873627/1000000)), ((35441/62500),(42979/50000)), ((69977/125000),(42387/50000)), ((69977/125000),(174731/200000)), ((160991/250000),(220/251)), ((108077/500000),(161721/250000)), ((43301/200000),(148191/250000)), ((310969/1000000),(44471/62500)), ((91417/125000),1), ((61833/500000),(508699/1000000)), ((31/250),(271467/500000)), ((361837/500000),1)]
def cutGroup4 : List Cut := [⟨20,1,true,(31/250)⟩, ⟨21,12,true,(31/250)⟩, ⟨22,11,true,(61833/500000)⟩, ⟨0,12,false,(271467/500000)⟩, ⟨1,2,false,(873627/1000000)⟩, ⟨1,10,true,(91417/125000)⟩, ⟨13,4,false,(42387/50000)⟩, ⟨2,3,true,(35441/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123661/1000000),(499779/1000000)), ((31/250),(459839/1000000)), ((69977/125000),(873627/1000000)), ((35441/62500),(42979/50000)), ((69977/125000),(42387/50000)), ((69977/125000),(871501/1000000)), ((160991/250000),(873627/1000000)), ((217123/1000000),(161721/250000)), ((43301/200000),(29319/50000)), ((310969/1000000),(709383/1000000)), ((91417/125000),1), ((61833/500000),(98357/200000)), ((31/250),(271467/500000)), ((146781/200000),1)]
def cutGroup5 : List Cut := [⟨3,5,false,(871501/1000000)⟩, ⟨3,13,true,(146781/200000)⟩, ⟨4,7,true,(217123/1000000)⟩, ⟨23,6,false,(873627/1000000)⟩, ⟨5,0,false,(499779/1000000)⟩, ⟨6,11,false,(98357/200000)⟩, ⟨7,8,false,(29319/50000)⟩, ⟨14,9,false,(709383/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124061/1000000),(499779/1000000)), ((31/250),(459839/1000000)), ((69977/125000),(873559/1000000)), ((35441/62500),(42979/50000)), ((69977/125000),(42387/50000)), ((35441/62500),(871501/1000000)), ((40801/62500),(873627/1000000)), ((217123/1000000),(157353/250000)), ((217/1000),(29319/50000)), ((156329/500000),(709383/1000000)), ((91417/125000),1), ((124061/1000000),(98357/200000)), ((31/250),(271467/500000)), ((146781/200000),1)]
def cutGroup6 : List Cut := [⟨8,9,true,(156329/500000)⟩, ⟨24,7,false,(157353/250000)⟩, ⟨25,8,true,(217/1000)⟩, ⟨9,6,true,(40801/62500)⟩, ⟨10,5,true,(35441/62500)⟩, ⟨26,0,true,(124061/1000000)⟩, ⟨27,11,true,(124061/1000000)⟩, ⟨15,2,false,(873559/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨16,12,true,(15553/125000)⟩, ⟨17,1,true,(15553/125000)⟩, ⟨11,3,false,(42387/50000)⟩, ⟨11,4,true,(35441/62500)⟩, ⟨18,1,false,(451853/1000000)⟩, ⟨12,2,true,(35441/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS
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
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  exact coordinate_bounds p hbox hs hstate38


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) true, Bracket.fact (7,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false] ++ base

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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-991837937/12500000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((55009190639/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-41229517797/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((12053257111/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,5,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-212064953847/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((63399169079/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-90160276143/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((9356784841/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((4831/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((33512208379/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((13901505493/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-7703978881/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb17 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht12 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨458, false, (22138703851/62500000000)⟩, ⟨145, false, (27059/62500)⟩, ⟨136, false, (624088784143/1000000000000)⟩, ⟨135, false, (53682386321/62500000000)⟩, ⟨134, false, (53626698899/62500000000)⟩, ⟨345, false, (27059/62500)⟩, ⟨125, false, (796868916387/1000000000000)⟩, ⟨249, false, (109447/125000)⟩, ⟨124, false, (108568070167/125000000000)⟩, ⟨239, false, (149827/200000)⟩, ⟨123, false, (130574380327/200000000000)⟩, ⟨235, false, (149827/200000)⟩, ⟨234, false, (6350717049/10000000000)⟩, ⟨16, false, (8162297061/12500000000)⟩, ⟨58, false, (875939/1000000)⟩, ⟨48, false, (723679/1000000)⟩, ⟨14, false, (9343/12500)⟩, ⟨45, false, (7809200341/12500000000)⟩, ⟨39, false, (1332066131/1600000000)⟩, ⟨13, false, (8161661737/12500000000)⟩, ⟨35, false, (870355869041/1000000000000)⟩, ⟨34, false, (803743463199/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (3455690987/15625000000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (8873301101/62500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (35441/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (214539847081/1000000000000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (2932977589/7812500000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (35441/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (35441/62500)⟩, ⟨34, true, (4690799659/12500000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (4479505247/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (22138703851/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((22138703851/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (27059/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((27059/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (624088784143/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((624088784143/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (53682386321/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((53682386321/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (53626698899/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((53626698899/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (27059/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((27059/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (796868916387/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((796868916387/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (109447/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((109447/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (108568070167/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((108568070167/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (149827/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((149827/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (130574380327/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((130574380327/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (149827/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((149827/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (6350717049/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((6350717049/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (8162297061/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((8162297061/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (875939/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((875939/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (723679/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((723679/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (9343/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((9343/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (7809200341/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((7809200341/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (1332066131/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((1332066131/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (8161661737/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((8161661737/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (870355869041/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((870355869041/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (803743463199/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((803743463199/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (3455690987/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-3455690987/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (8873301101/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-8873301101/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (35441/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-35441/62500))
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
    floor_seed hs (2,1,8) false (214539847081/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-214539847081/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (2932977589/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-2932977589/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (35441/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-35441/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (35441/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-35441/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (4690799659/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-4690799659/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (4479505247/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-4479505247/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 2 3 4 5 6
def clause : Clause := [[(1,[345, 26]), (-1,[456, 23]), (-1,[356, 24]), (-1,[346, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 1 6 0 4 5 7
def clause : Clause := [[(-1,[45, 167]), (1,[457, 16]), (-1,[57, 146]), (-1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := earSupportTerms (0,2,3,4,5) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C20.terms (by simpa [C20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C21.terms (by
      have h := p.upper_area.1
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C22.terms (by
      have h := p.upper_area.2
      norm_num [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 2 3 4 5 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C24.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [67, 63, 66, 64, 17], ⟨37, true, (35069/250000)⟩⟩, ⟨.polynomial 1, [73, 46, 67, 58, 22], ⟨235, true, (114561/500000)⟩⟩, ⟨.polynomial 2, [69, 41, 68, 45, 7], ⟨36, true, (101209/500000)⟩⟩, ⟨.polynomial 3, [60, 42, 1, 46, 8], ⟨236, true, (27287/250000)⟩⟩, ⟨.polynomial 4, [59, 47, 58, 48, 16], ⟨146, true, (184669/1000000)⟩⟩, ⟨.polynomial 5, [50, 31, 45, 36, 6], ⟨359, true, (181739/1000000)⟩⟩, ⟨.polynomial 6, [50, 32, 42, 40, 9], ⟨149, true, (121259/1000000)⟩⟩, ⟨.polynomial 7, [51, 31, 44, 2, 9], ⟨147, true, (16367/125000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (16367/125000)⟩, ⟨149, true, (121259/1000000)⟩, ⟨359, true, (181739/1000000)⟩, ⟨146, true, (184669/1000000)⟩, ⟨236, true, (27287/250000)⟩, ⟨36, true, (101209/500000)⟩, ⟨235, true, (114561/500000)⟩, ⟨37, true, (35069/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [48, 32, 45, 35, 10], ⟨157, true, (58729/500000)⟩⟩, ⟨.polynomial 9, [42, 81, 48, 80, 52, 79, 14], ⟨26, true, (59199/500000)⟩⟩, ⟨.polynomial 10, [55, 57, 44, 66, 50, 63, 14], ⟨258, true, (53907/200000)⟩⟩, ⟨.polynomial 11, [83, 44, 77, 65, 81, 54, 22], ⟨46, true, (116577/1000000)⟩⟩, ⟨.polynomial 12, [82, 40, 1, 76, 80, 44, 26], ⟨247, true, (31839/250000)⟩⟩, ⟨.polynomial 13, [78, 37, 76, 8, 77, 40, 26], ⟨457, true, (1524/15625)⟩⟩, ⟨.polynomial 14, [59, 37, 48, 49, 58, 39, 17], ⟨479, true, (30181/250000)⟩⟩, ⟨.polynomial 15, [79, 78, 1], ⟨45, true, (17721/62500)⟩⟩]
def state1 : List Endpoint := [⟨45, true, (17721/62500)⟩, ⟨479, true, (30181/250000)⟩, ⟨457, true, (1524/15625)⟩, ⟨247, true, (31839/250000)⟩, ⟨46, true, (116577/1000000)⟩, ⟨258, true, (53907/200000)⟩, ⟨26, true, (59199/500000)⟩, ⟨157, true, (58729/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [80, 78, 8], ⟨14, true, (39617/125000)⟩⟩, ⟨.polynomial 17, [81, 75, 2], ⟨49, true, (76681/250000)⟩⟩, ⟨.polynomial 18, [14, 72, 61], ⟨234, true, (73787/250000)⟩⟩, ⟨.polynomial 19, [61, 24], ⟨357, true, (40231/250000)⟩⟩, ⟨.polynomial 20, [1], ⟨123, true, (73787/250000)⟩⟩, ⟨.polynomial 21, [65], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 22, [67], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, false⟩, [44, 66, 11, 20, 42, 39], ⟨16, false, (40453/62500)⟩⟩]
def state2 : List Endpoint := [⟨16, false, (40453/62500)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (73787/250000)⟩, ⟨357, true, (40231/250000)⟩, ⟨234, true, (73787/250000)⟩, ⟨49, true, (76681/250000)⟩, ⟨14, true, (39617/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [44, 4, 87, 23, 85, 60, 50], ⟨179, true, (56437/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [43, 60, 83, 24, 9, 70, 56], ⟨457, true, (135061/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 4,8, false⟩, [43, 0, 89, 90, 41, 26], ⟨478, false, (70119/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [43, 19, 89, 91, 17, 81, 76], ⟨267, true, (7537/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [43, 58, 87, 16, 100, 9, 84], ⟨236, true, (59489/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [5, 53, 89, 91, 11, 22, 58], ⟨479, true, (127769/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [42, 73, 84, 1, 40, 38], ⟨126, false, (177443/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,9, false⟩, [43, 74, 85, 2, 40, 38], ⟨269, false, (728841/1000000)⟩⟩]
def state3 : List Endpoint := [⟨269, false, (728841/1000000)⟩, ⟨126, false, (177443/250000)⟩, ⟨479, true, (127769/1000000)⟩, ⟨236, true, (59489/500000)⟩, ⟨267, true, (7537/62500)⟩, ⟨478, false, (70119/125000)⟩, ⟨457, true, (135061/1000000)⟩, ⟨179, true, (56437/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨269, false, (728841/1000000)⟩, ⟨126, false, (177443/250000)⟩, ⟨479, true, (127769/1000000)⟩, ⟨236, true, (59489/500000)⟩, ⟨267, true, (7537/62500)⟩, ⟨478, false, (70119/125000)⟩, ⟨457, true, (135061/1000000)⟩, ⟨179, true, (56437/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (73787/250000)⟩, ⟨357, true, (40231/250000)⟩, ⟨234, true, (73787/250000)⟩, ⟨14, true, (39617/125000)⟩, ⟨247, true, (31839/250000)⟩, ⟨157, true, (58729/500000)⟩, ⟨147, true, (16367/125000)⟩, ⟨359, true, (181739/1000000)⟩, ⟨146, true, (184669/1000000)⟩, ⟨134, false, (53626698899/62500000000)⟩, ⟨345, false, (27059/62500)⟩, ⟨125, false, (796868916387/1000000000000)⟩, ⟨249, false, (109447/125000)⟩, ⟨124, false, (108568070167/125000000000)⟩, ⟨234, false, (6350717049/10000000000)⟩, ⟨14, false, (9343/12500)⟩, ⟨45, false, (7809200341/12500000000)⟩, ⟨35, false, (870355869041/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (8873301101/62500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (35441/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (2932977589/7812500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (35441/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (4479505247/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 19, 23, 24, 26, 27, 36, 37, 38, 39, 40, 44, 48, 49, 52, 54, 56, 58, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 82, 83, 84, 86, 87, 88, 93, 95, 96, 101, 102, 103, 104] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [24, 41, 49, 3, 10, 19], ⟨136, false, (563507/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [25, 42, 50, 4, 49, 40, 35], ⟨156, true, (29801/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [26, 43, 51, 5, 48, 19, 34], ⟨569, true, (8327/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [25, 5, 47, 17, 58, 16, 55], ⟨17, true, (23357/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [25, 19, 49, 51, 16, 47, 46], ⟨347, true, (329813/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [26, 20, 50, 52, 8, 43, 42], ⟨367, true, (14817/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [27, 21, 51, 53, 55, 39, 24], ⟨467, true, (51849/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [8, 36, 11, 52, 53, 37, 4], ⟨579, true, (61321/500000)⟩⟩]
def state4 : List Endpoint := [⟨579, true, (61321/500000)⟩, ⟨467, true, (51849/500000)⟩, ⟨367, true, (14817/125000)⟩, ⟨347, true, (329813/1000000)⟩, ⟨17, true, (23357/200000)⟩, ⟨569, true, (8327/62500)⟩, ⟨156, true, (29801/125000)⟩, ⟨136, false, (563507/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [28, 41, 46, 49, 66, 65, 64], ⟨26, true, (75733/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [29, 42, 47, 50, 19, 59, 57], ⟨126, true, (370799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [29, 26, 46, 5, 22, 20], ⟨237, true, (145441/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 26, 47, 22, 69, 67, 66], ⟨27, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [11, 41, 6, 48, 54, 30], ⟨147, true, (145013/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 42, 7, 49, 52, 11], ⟨157, true, (33233/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [19, 42, 45, 7, 26, 3, 65], ⟨236, true, (16901/125000)⟩⟩, ⟨.polynomial 23, [71, 41], ⟨24, true, (92381/500000)⟩⟩]
def state5 : List Endpoint := [⟨24, true, (92381/500000)⟩, ⟨236, true, (16901/125000)⟩, ⟨157, true, (33233/250000)⟩, ⟨147, true, (145013/1000000)⟩, ⟨27, true, (116991/1000000)⟩, ⟨237, true, (145441/1000000)⟩, ⟨126, true, (370799/1000000)⟩, ⟨26, true, (75733/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 24, [9, 45], ⟨134, true, (175887/250000)⟩⟩, ⟨.polynomial 25, [5, 70, 64], ⟨25, true, (302991/1000000)⟩⟩, ⟨.polynomial 26, [3, 67, 59], ⟨234, true, (40151/125000)⟩⟩, ⟨.polynomial 27, [66, 63, 11], ⟨259, true, (154321/500000)⟩⟩, ⟨.polynomial 28, [56, 14, 49], ⟨136, true, (38067/125000)⟩⟩, ⟨.polynomial 29, [57, 56, 28], ⟨139, true, (149437/500000)⟩⟩, ⟨.polynomial 30, [3, 1, 32, 63, 41], ⟨236, true, (29199/200000)⟩⟩, ⟨.polynomial 31, [4, 57, 73, 66, 42], ⟨245, true, (118767/500000)⟩⟩]
def state6 : List Endpoint := [⟨245, true, (118767/500000)⟩, ⟨236, true, (29199/200000)⟩, ⟨139, true, (149437/500000)⟩, ⟨136, true, (38067/125000)⟩, ⟨259, true, (154321/500000)⟩, ⟨234, true, (40151/125000)⟩, ⟨25, true, (302991/1000000)⟩, ⟨134, true, (175887/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 4, [74, 65, 73, 7, 48], ⟨146, true, (186067/1000000)⟩⟩, ⟨.polynomial 5, [68, 55, 64, 57, 34], ⟨359, true, (128567/500000)⟩⟩, ⟨.polynomial 32, [36, 13, 76, 62, 45], ⟨127, true, (6959/62500)⟩⟩, ⟨.polynomial 7, [10, 56, 63, 2, 26], ⟨147, true, (7341/50000)⟩⟩, ⟨.polynomial 33, [9, 24, 11, 16, 38, 82, 51], ⟨37, true, (169559/1000000)⟩⟩, ⟨.polynomial 34, [5, 65, 35, 39, 76, 12, 37], ⟨247, true, (44169/250000)⟩⟩, ⟨.polynomial 14, [73, 37, 64, 65, 13, 22, 38], ⟨479, true, (5677/31250)⟩⟩, ⟨.polynomial 16, [85, 27, 3], ⟨14, true, (71321/200000)⟩⟩]
def state7 : List Endpoint := [⟨14, true, (71321/200000)⟩, ⟨479, true, (5677/31250)⟩, ⟨247, true, (44169/250000)⟩, ⟨37, true, (169559/1000000)⟩, ⟨147, true, (7341/50000)⟩, ⟨127, true, (6959/62500)⟩, ⟨359, true, (128567/500000)⟩, ⟨146, true, (186067/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨14, true, (71321/200000)⟩, ⟨479, true, (5677/31250)⟩, ⟨247, true, (44169/250000)⟩, ⟨37, true, (169559/1000000)⟩, ⟨147, true, (7341/50000)⟩, ⟨127, true, (6959/62500)⟩, ⟨359, true, (128567/500000)⟩, ⟨146, true, (186067/1000000)⟩, ⟨236, true, (29199/200000)⟩, ⟨139, true, (149437/500000)⟩, ⟨136, true, (38067/125000)⟩, ⟨259, true, (154321/500000)⟩, ⟨25, true, (302991/1000000)⟩, ⟨134, true, (175887/250000)⟩, ⟨24, true, (92381/500000)⟩, ⟨157, true, (33233/250000)⟩, ⟨27, true, (116991/1000000)⟩, ⟨126, true, (370799/1000000)⟩, ⟨26, true, (75733/500000)⟩, ⟨347, true, (329813/1000000)⟩, ⟨17, true, (23357/200000)⟩, ⟨156, true, (29801/125000)⟩, ⟨269, false, (728841/1000000)⟩, ⟨126, false, (177443/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (53626698899/62500000000)⟩, ⟨345, false, (27059/62500)⟩, ⟨125, false, (796868916387/1000000000000)⟩, ⟨249, false, (109447/125000)⟩, ⟨124, false, (108568070167/125000000000)⟩, ⟨234, false, (6350717049/10000000000)⟩, ⟨14, false, (9343/12500)⟩, ⟨45, false, (7809200341/12500000000)⟩, ⟨35, false, (870355869041/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (8873301101/62500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (35441/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (2932977589/7812500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (35441/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 18, 20, 22, 23, 27, 28, 30, 32, 33, 40, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 18, [8, 51, 46], ⟨234, true, (66399/200000)⟩⟩, ⟨.polynomial 19, [20, 27], ⟨357, true, (23779/125000)⟩⟩, ⟨.polynomial 20, [1], ⟨123, true, (66399/200000)⟩⟩, ⟨.polynomial 21, [16], ⟨145, false, (74113/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [37, 2, 59, 7, 58, 13, 40], ⟨179, true, (57499/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [36, 9, 25, 61, 23, 56, 22], ⟨267, true, (139049/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [36, 52, 57, 14, 22, 9, 62], ⟨67, true, (26931/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [37, 53, 58, 15, 4, 32], ⟨136, false, (558111/1000000)⟩⟩]
def state8 : List Endpoint := [⟨136, false, (558111/1000000)⟩, ⟨67, true, (26931/250000)⟩, ⟨267, true, (139049/1000000)⟩, ⟨179, true, (57499/500000)⟩, ⟨145, false, (74113/250000)⟩, ⟨123, true, (66399/200000)⟩, ⟨357, true, (23779/125000)⟩, ⟨234, true, (66399/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [38, 54, 59, 16, 19, 14, 46], ⟨569, true, (74307/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [37, 10, 57, 11, 66, 9, 63], ⟨17, true, (120999/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [37, 25, 15, 59, 9, 57, 23], ⟨347, true, (84347/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [38, 26, 16, 60, 19, 54, 21], ⟨367, true, (1977/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [39, 27, 17, 61, 63, 51, 19], ⟨467, true, (103861/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [36, 48, 7, 18, 24, 49, 4], ⟨579, true, (129979/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [40, 53, 57, 60, 72, 28, 26], ⟨26, true, (157819/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [41, 54, 58, 61, 12, 67, 65], ⟨126, true, (48977/125000)⟩⟩]
def state9 : List Endpoint := [⟨126, true, (48977/125000)⟩, ⟨26, true, (157819/1000000)⟩, ⟨579, true, (129979/1000000)⟩, ⟨467, true, (103861/1000000)⟩, ⟨367, true, (1977/15625)⟩, ⟨347, true, (84347/250000)⟩, ⟨17, true, (120999/1000000)⟩, ⟨569, true, (74307/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [42, 55, 59, 62, 57, 17, 2], ⟨679, true, (119989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [42, 24, 27, 63, 16, 14], ⟨236, true, (153817/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [42, 33, 60, 16, 76, 30, 75], ⟨27, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 54, 7, 61, 16, 3], ⟨127, true, (120611/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 55, 8, 62, 64, 41], ⟨157, true, (134217/1000000)⟩⟩, ⟨.polynomial 23, [33, 53], ⟨24, true, (4013/20000)⟩⟩, ⟨.polynomial 24, [9, 57], ⟨134, true, (703711/1000000)⟩⟩, ⟨.polynomial 25, [4, 78, 72], ⟨25, true, (153043/500000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (153043/500000)⟩, ⟨134, true, (703711/1000000)⟩, ⟨24, true, (4013/20000)⟩, ⟨157, true, (134217/1000000)⟩, ⟨127, true, (120611/1000000)⟩, ⟨27, true, (60043/500000)⟩, ⟨236, true, (153817/1000000)⟩, ⟨679, true, (119989/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 35, [14, 17, 59], ⟨16, true, (321723/1000000)⟩⟩, ⟨.polynomial 26, [7, 76, 71], ⟨234, true, (339817/1000000)⟩⟩, ⟨.polynomial 27, [75, 74, 12], ⟨259, true, (315979/1000000)⟩⟩, ⟨.polynomial 28, [69, 15, 62], ⟨136, true, (19533/62500)⟩⟩, ⟨.polynomial 29, [70, 69, 23], ⟨139, true, (150499/500000)⟩⟩, ⟨.polynomial 30, [3, 1, 26, 75, 54], ⟨236, true, (159759/1000000)⟩⟩, ⟨.polynomial 4, [82, 76, 81, 7, 60], ⟨146, true, (186091/1000000)⟩⟩, ⟨.polynomial 5, [78, 67, 75, 69, 27], ⟨359, true, (33177/125000)⟩⟩]
def state11 : List Endpoint := [⟨359, true, (33177/125000)⟩, ⟨146, true, (186091/1000000)⟩, ⟨236, true, (159759/1000000)⟩, ⟨139, true, (150499/500000)⟩, ⟨136, true, (19533/62500)⟩, ⟨259, true, (315979/1000000)⟩, ⟨234, true, (339817/1000000)⟩, ⟨16, true, (321723/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 7, [9, 67, 74, 1, 24], ⟨147, true, (14827/100000)⟩⟩, ⟨.polynomial 33, [7, 23, 10, 14, 30, 89, 62], ⟨37, true, (36037/200000)⟩⟩, ⟨.polynomial 14, [81, 29, 74, 75, 11, 20, 58], ⟨479, true, (94837/500000)⟩⟩, ⟨.polynomial 18, [5, 86, 81], ⟨234, true, (345759/1000000)⟩⟩, ⟨.polynomial 19, [25, 62], ⟨357, true, (194601/1000000)⟩⟩, ⟨.polynomial 20, [1], ⟨123, true, (345759/1000000)⟩⟩, ⟨.polynomial 21, [15], ⟨145, false, (296289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 2, 94, 5, 93, 10, 75], ⟨179, true, (4609/40000)⟩⟩]
def state12 : List Endpoint := [⟨179, true, (4609/40000)⟩, ⟨145, false, (296289/1000000)⟩, ⟨123, true, (345759/1000000)⟩, ⟨357, true, (194601/1000000)⟩, ⟨234, true, (345759/1000000)⟩, ⟨479, true, (94837/500000)⟩, ⟨37, true, (36037/200000)⟩, ⟨147, true, (14827/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨179, true, (4609/40000)⟩, ⟨145, false, (296289/1000000)⟩, ⟨123, true, (345759/1000000)⟩, ⟨357, true, (194601/1000000)⟩, ⟨234, true, (345759/1000000)⟩, ⟨479, true, (94837/500000)⟩, ⟨37, true, (36037/200000)⟩, ⟨147, true, (14827/100000)⟩, ⟨359, true, (33177/125000)⟩, ⟨146, true, (186091/1000000)⟩, ⟨236, true, (159759/1000000)⟩, ⟨136, true, (19533/62500)⟩, ⟨259, true, (315979/1000000)⟩, ⟨16, true, (321723/1000000)⟩, ⟨25, true, (153043/500000)⟩, ⟨134, true, (703711/1000000)⟩, ⟨24, true, (4013/20000)⟩, ⟨157, true, (134217/1000000)⟩, ⟨127, true, (120611/1000000)⟩, ⟨27, true, (60043/500000)⟩, ⟨679, true, (119989/1000000)⟩, ⟨126, true, (48977/125000)⟩, ⟨26, true, (157819/1000000)⟩, ⟨17, true, (120999/1000000)⟩, ⟨156, true, (29801/125000)⟩, ⟨269, false, (728841/1000000)⟩, ⟨126, false, (177443/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (53626698899/62500000000)⟩, ⟨345, false, (27059/62500)⟩, ⟨125, false, (796868916387/1000000000000)⟩, ⟨124, false, (108568070167/125000000000)⟩, ⟨234, false, (6350717049/10000000000)⟩, ⟨14, false, (9343/12500)⟩, ⟨45, false, (7809200341/12500000000)⟩, ⟨35, false, (870355869041/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (8873301101/62500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (35441/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (2932977589/7812500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (35441/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 30, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [33, 7, 23, 58, 22, 53, 21], ⟨267, true, (71519/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [33, 49, 54, 11, 20, 7, 59], ⟨67, true, (109733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [34, 50, 55, 12, 4, 30], ⟨136, false, (111219/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [35, 51, 56, 13, 15, 11, 43], ⟨569, true, (150901/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [34, 21, 22, 55, 8, 53, 19], ⟨347, true, (33981/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [35, 22, 23, 56, 15, 50, 16], ⟨367, true, (16233/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [36, 23, 24, 57, 59, 47, 15], ⟨467, true, (12983/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [33, 44, 6, 25, 19, 45, 3], ⟨579, true, (26411/200000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (26411/200000)⟩, ⟨467, true, (12983/125000)⟩, ⟨367, true, (16233/125000)⟩, ⟨347, true, (33981/100000)⟩, ⟨569, true, (150901/1000000)⟩, ⟨136, false, (111219/200000)⟩, ⟨67, true, (109733/1000000)⟩, ⟨267, true, (71519/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [33, 28, 58, 7, 67, 21, 64], ⟨17, true, (24437/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [38, 50, 54, 57, 69, 25, 23], ⟨26, true, (20237/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [39, 51, 55, 58, 12, 64, 62], ⟨126, true, (399667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [40, 52, 56, 59, 54, 16, 3], ⟨679, true, (24431/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [40, 21, 23, 60, 16, 14], ⟨236, true, (32683/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [40, 30, 57, 16, 73, 27, 72], ⟨27, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 51, 8, 58, 16, 3], ⟨127, true, (124663/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 52, 9, 59, 30, 24], ⟨147, true, (18601/125000)⟩⟩]
def state14 : List Endpoint := [⟨147, true, (18601/125000)⟩, ⟨127, true, (124663/1000000)⟩, ⟨27, true, (24097/200000)⟩, ⟨236, true, (32683/200000)⟩, ⟨679, true, (24431/200000)⟩, ⟨126, true, (399667/1000000)⟩, ⟨26, true, (20237/125000)⟩, ⟨17, true, (24437/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 53, 10, 60, 62, 40], ⟨157, true, (134703/1000000)⟩⟩, ⟨.polynomial 23, [31, 51], ⟨24, true, (202699/1000000)⟩⟩, ⟨.polynomial 24, [11, 55], ⟨134, true, (351857/500000)⟩⟩, ⟨.polynomial 25, [5, 76, 70], ⟨25, true, (61297/200000)⟩⟩, ⟨.polynomial 35, [11, 18, 57], ⟨16, true, (162459/500000)⟩⟩, ⟨.polynomial 26, [8, 74, 69], ⟨234, true, (69883/200000)⟩⟩, ⟨.polynomial 27, [73, 72, 14], ⟨259, true, (63611/200000)⟩⟩, ⟨.polynomial 28, [67, 17, 60], ⟨136, true, (39483/125000)⟩⟩]
def state15 : List Endpoint := [⟨136, true, (39483/125000)⟩, ⟨259, true, (63611/200000)⟩, ⟨234, true, (69883/200000)⟩, ⟨16, true, (162459/500000)⟩, ⟨25, true, (61297/200000)⟩, ⟨134, true, (351857/500000)⟩, ⟨24, true, (202699/1000000)⟩, ⟨157, true, (134703/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [68, 67, 24], ⟨139, true, (12049/40000)⟩⟩, ⟨.polynomial 36, [18, 64, 61], ⟨478, true, (36233/125000)⟩⟩, ⟨.polynomial 30, [4, 2, 28, 74, 54], ⟨236, true, (33221/200000)⟩⟩, ⟨.polynomial 5, [76, 65, 73, 67, 28], ⟨359, true, (132781/500000)⟩⟩, ⟨.polynomial 33, [6, 19, 9, 14, 30, 86, 59], ⟨37, true, (45949/250000)⟩⟩, ⟨.polynomial 14, [78, 29, 71, 72, 10, 21, 56], ⟨479, true, (191789/1000000)⟩⟩, ⟨.polynomial 18, [3, 83, 78], ⟨234, true, (70421/200000)⟩⟩, ⟨.polynomial 19, [26, 60], ⟨357, true, (97999/500000)⟩⟩]
def state16 : List Endpoint := [⟨357, true, (97999/500000)⟩, ⟨234, true, (70421/200000)⟩, ⟨479, true, (191789/1000000)⟩, ⟨37, true, (45949/250000)⟩, ⟨359, true, (132781/500000)⟩, ⟨236, true, (33221/200000)⟩, ⟨478, true, (36233/125000)⟩, ⟨139, true, (12049/40000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨357, true, (97999/500000)⟩, ⟨234, true, (70421/200000)⟩, ⟨479, true, (191789/1000000)⟩, ⟨37, true, (45949/250000)⟩, ⟨359, true, (132781/500000)⟩, ⟨236, true, (33221/200000)⟩, ⟨478, true, (36233/125000)⟩, ⟨139, true, (12049/40000)⟩, ⟨136, true, (39483/125000)⟩, ⟨259, true, (63611/200000)⟩, ⟨16, true, (162459/500000)⟩, ⟨25, true, (61297/200000)⟩, ⟨134, true, (351857/500000)⟩, ⟨24, true, (202699/1000000)⟩, ⟨157, true, (134703/1000000)⟩, ⟨147, true, (18601/125000)⟩, ⟨127, true, (124663/1000000)⟩, ⟨27, true, (24097/200000)⟩, ⟨679, true, (24431/200000)⟩, ⟨126, true, (399667/1000000)⟩, ⟨26, true, (20237/125000)⟩, ⟨17, true, (24437/200000)⟩, ⟨146, true, (186091/1000000)⟩, ⟨156, true, (29801/125000)⟩, ⟨269, false, (728841/1000000)⟩, ⟨126, false, (177443/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (53626698899/62500000000)⟩, ⟨345, false, (27059/62500)⟩, ⟨125, false, (796868916387/1000000000000)⟩, ⟨124, false, (108568070167/125000000000)⟩, ⟨234, false, (6350717049/10000000000)⟩, ⟨14, false, (9343/12500)⟩, ⟨45, false, (7809200341/12500000000)⟩, ⟨35, false, (870355869041/1000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (8873301101/62500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (35441/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (2932977589/7812500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (35441/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 41, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 20, [1], ⟨123, true, (70421/200000)⟩⟩, ⟨.polynomial 21, [13], ⟨145, false, (148143/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [36, 2, 57, 5, 56, 9, 38], ⟨179, true, (115249/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [35, 18, 24, 59, 23, 54, 22], ⟨267, true, (144873/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [35, 50, 55, 9, 21, 7, 60], ⟨67, true, (110321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [36, 51, 56, 10, 4, 32], ⟨136, false, (277583/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [37, 52, 57, 11, 15, 10, 44], ⟨569, true, (151227/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [36, 21, 23, 56, 8, 54, 19], ⟨347, true, (85231/250000)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (85231/250000)⟩, ⟨569, true, (151227/1000000)⟩, ⟨136, false, (277583/500000)⟩, ⟨67, true, (110321/1000000)⟩, ⟨267, true, (144873/1000000)⟩, ⟨179, true, (115249/1000000)⟩, ⟨145, false, (148143/500000)⟩, ⟨123, true, (70421/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [37, 22, 24, 57, 13, 51, 16], ⟨367, true, (131367/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [34, 44, 5, 25, 18, 45, 2], ⟨579, true, (26543/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [34, 28, 58, 6, 67, 20, 64], ⟨17, true, (3831/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [39, 50, 54, 57, 69, 24, 22], ⟨26, true, (81211/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [40, 51, 55, 58, 11, 64, 62], ⟨126, true, (201643/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [41, 52, 56, 59, 54, 15, 3], ⟨679, true, (122751/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [41, 36, 22, 60, 15, 13], ⟨236, true, (167783/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [41, 29, 57, 15, 73, 26, 72], ⟨27, true, (15067/125000)⟩⟩]
def state18 : List Endpoint := [⟨27, true, (15067/125000)⟩, ⟨236, true, (167783/1000000)⟩, ⟨679, true, (122751/1000000)⟩, ⟨126, true, (201643/500000)⟩, ⟨26, true, (81211/500000)⟩, ⟨17, true, (3831/31250)⟩, ⟨579, true, (26543/200000)⟩, ⟨367, true, (131367/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [10, 51, 7, 58, 15, 3], ⟨127, true, (126541/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [11, 52, 8, 59, 29, 39], ⟨147, true, (149057/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 53, 9, 60, 62, 41], ⟨157, true, (134929/1000000)⟩⟩, ⟨.polynomial 23, [30, 52], ⟨24, true, (50741/250000)⟩⟩, ⟨.polynomial 25, [4, 75, 69], ⟨25, true, (38317/125000)⟩⟩, ⟨.polynomial 35, [10, 16, 56], ⟨16, true, (325913/1000000)⟩⟩, ⟨.polynomial 26, [7, 73, 68], ⟨234, true, (353783/1000000)⟩⟩, ⟨.polynomial 27, [72, 71, 13], ⟨259, true, (63743/200000)⟩⟩]
def state19 : List Endpoint := [⟨259, true, (63743/200000)⟩, ⟨234, true, (353783/1000000)⟩, ⟨16, true, (325913/1000000)⟩, ⟨25, true, (38317/125000)⟩, ⟨24, true, (50741/250000)⟩, ⟨157, true, (134929/1000000)⟩, ⟨147, true, (149057/1000000)⟩, ⟨127, true, (126541/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 28, [66, 15, 59], ⟨136, true, (317367/1000000)⟩⟩, ⟨.polynomial 29, [67, 66, 22], ⟨139, true, (301249/1000000)⟩⟩, ⟨.polynomial 30, [3, 1, 25, 72, 53], ⟨236, true, (169021/1000000)⟩⟩, ⟨.polynomial 5, [74, 63, 71, 65, 25], ⟨359, true, (53113/200000)⟩⟩, ⟨.polynomial 33, [5, 17, 40, 12, 27, 84, 58], ⟨37, true, (92649/500000)⟩⟩, ⟨.polynomial 14, [76, 26, 69, 70, 41, 19, 55], ⟨479, true, (96221/500000)⟩⟩, ⟨.polynomial 18, [3, 81, 76], ⟨234, true, (355021/1000000)⟩⟩, ⟨.polynomial 19, [23, 59], ⟨357, true, (196641/1000000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (196641/1000000)⟩, ⟨234, true, (355021/1000000)⟩, ⟨479, true, (96221/500000)⟩, ⟨37, true, (92649/500000)⟩, ⟨359, true, (53113/200000)⟩, ⟨236, true, (169021/1000000)⟩, ⟨139, true, (301249/1000000)⟩, ⟨136, true, (317367/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨357, true, (196641/1000000)⟩, ⟨234, true, (355021/1000000)⟩, ⟨479, true, (96221/500000)⟩, ⟨37, true, (92649/500000)⟩, ⟨359, true, (53113/200000)⟩, ⟨236, true, (169021/1000000)⟩, ⟨139, true, (301249/1000000)⟩, ⟨136, true, (317367/1000000)⟩, ⟨259, true, (63743/200000)⟩, ⟨16, true, (325913/1000000)⟩, ⟨25, true, (38317/125000)⟩, ⟨24, true, (50741/250000)⟩, ⟨157, true, (134929/1000000)⟩, ⟨147, true, (149057/1000000)⟩, ⟨127, true, (126541/1000000)⟩, ⟨27, true, (15067/125000)⟩, ⟨679, true, (122751/1000000)⟩, ⟨126, true, (201643/500000)⟩, ⟨26, true, (81211/500000)⟩, ⟨17, true, (3831/31250)⟩, ⟨478, true, (36233/125000)⟩, ⟨134, true, (351857/500000)⟩, ⟨146, true, (186091/1000000)⟩, ⟨156, true, (29801/125000)⟩, ⟨269, false, (728841/1000000)⟩, ⟨126, false, (177443/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (53626698899/62500000000)⟩, ⟨345, false, (27059/62500)⟩, ⟨125, false, (796868916387/1000000000000)⟩, ⟨124, false, (108568070167/125000000000)⟩, ⟨234, false, (6350717049/10000000000)⟩, ⟨14, false, (9343/12500)⟩, ⟨45, false, (7809200341/12500000000)⟩, ⟨35, false, (870355869041/1000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (8873301101/62500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (35441/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (2932977589/7812500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (35441/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 38, 44, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 20, [1], ⟨123, true, (355021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [35, 1, 56, 4, 55, 7, 37], ⟨179, true, (115251/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [34, 15, 21, 58, 20, 53, 19], ⟨267, true, (145451/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [34, 49, 54, 8, 18, 6, 59], ⟨67, true, (27637/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [35, 50, 55, 9, 3, 31], ⟨136, false, (554739/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [36, 51, 56, 10, 13, 9, 43], ⟨569, true, (37831/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [35, 18, 20, 55, 7, 53, 27], ⟨347, true, (341439/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [36, 19, 21, 56, 12, 50, 14], ⟨367, true, (132057/1000000)⟩⟩]
def state21 : List Endpoint := [⟨367, true, (132057/1000000)⟩, ⟨347, true, (341439/1000000)⟩, ⟨569, true, (37831/250000)⟩, ⟨136, false, (554739/1000000)⟩, ⟨67, true, (27637/250000)⟩, ⟨267, true, (145451/1000000)⟩, ⟨179, true, (115251/1000000)⟩, ⟨123, true, (355021/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [33, 43, 5, 22, 16, 44, 2], ⟨579, true, (132973/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [33, 25, 57, 6, 66, 18, 63], ⟨17, true, (122719/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [38, 49, 53, 56, 68, 21, 20], ⟨26, true, (16249/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [39, 50, 54, 57, 10, 63, 61], ⟨126, true, (8099/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [40, 51, 55, 58, 53, 14, 3], ⟨679, true, (122947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [40, 35, 20, 59, 14, 12], ⟨236, true, (33959/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [40, 26, 56, 14, 72, 24, 71], ⟨27, true, (120543/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [10, 50, 7, 57, 14, 3], ⟨127, true, (63703/500000)⟩⟩]
def state22 : List Endpoint := [⟨127, true, (63703/500000)⟩, ⟨27, true, (120543/1000000)⟩, ⟨236, true, (33959/200000)⟩, ⟨679, true, (122947/1000000)⟩, ⟨126, true, (8099/20000)⟩, ⟨26, true, (16249/100000)⟩, ⟨17, true, (122719/1000000)⟩, ⟨579, true, (132973/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [11, 51, 8, 58, 37, 38], ⟨147, true, (37293/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 52, 9, 59, 61, 40], ⟨157, true, (135033/1000000)⟩⟩, ⟨.polynomial 23, [28, 51], ⟨24, true, (202997/1000000)⟩⟩, ⟨.polynomial 25, [4, 74, 68], ⟨25, true, (306543/1000000)⟩⟩, ⟨.polynomial 35, [10, 16, 55], ⟨16, true, (326267/1000000)⟩⟩, ⟨.polynomial 26, [7, 72, 67], ⟨234, true, (71159/200000)⟩⟩, ⟨.polynomial 27, [71, 70, 13], ⟨259, true, (318973/1000000)⟩⟩, ⟨.polynomial 28, [65, 15, 58], ⟨136, true, (318057/1000000)⟩⟩]
def state23 : List Endpoint := [⟨136, true, (318057/1000000)⟩, ⟨259, true, (318973/1000000)⟩, ⟨234, true, (71159/200000)⟩, ⟨16, true, (326267/1000000)⟩, ⟨25, true, (306543/1000000)⟩, ⟨24, true, (202997/1000000)⟩, ⟨157, true, (135033/1000000)⟩, ⟨147, true, (37293/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 29, [66, 65, 22], ⟨139, true, (301251/1000000)⟩⟩, ⟨.polynomial 30, [3, 1, 24, 71, 52], ⟨236, true, (170367/1000000)⟩⟩, ⟨.polynomial 33, [4, 16, 47, 11, 25, 82, 56], ⟨37, true, (185951/1000000)⟩⟩, ⟨.polynomial 14, [74, 25, 67, 68, 48, 18, 53], ⟨479, true, (38539/200000)⟩⟩, ⟨.polynomial 18, [2, 79, 74], ⟨234, true, (356367/1000000)⟩⟩, ⟨.polynomial 19, [22, 57], ⟨357, true, (98469/500000)⟩⟩, ⟨.polynomial 20, [1], ⟨123, true, (356367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 1, 86, 4, 85, 6, 67], ⟨179, true, (28813/250000)⟩⟩]
def state24 : List Endpoint := [⟨179, true, (28813/250000)⟩, ⟨123, true, (356367/1000000)⟩, ⟨357, true, (98469/500000)⟩, ⟨234, true, (356367/1000000)⟩, ⟨479, true, (38539/200000)⟩, ⟨37, true, (185951/1000000)⟩, ⟨236, true, (170367/1000000)⟩, ⟨139, true, (301251/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨179, true, (28813/250000)⟩, ⟨123, true, (356367/1000000)⟩, ⟨357, true, (98469/500000)⟩, ⟨234, true, (356367/1000000)⟩, ⟨479, true, (38539/200000)⟩, ⟨37, true, (185951/1000000)⟩, ⟨236, true, (170367/1000000)⟩, ⟨136, true, (318057/1000000)⟩, ⟨259, true, (318973/1000000)⟩, ⟨16, true, (326267/1000000)⟩, ⟨25, true, (306543/1000000)⟩, ⟨24, true, (202997/1000000)⟩, ⟨157, true, (135033/1000000)⟩, ⟨147, true, (37293/250000)⟩, ⟨127, true, (63703/500000)⟩, ⟨27, true, (120543/1000000)⟩, ⟨679, true, (122947/1000000)⟩, ⟨126, true, (8099/20000)⟩, ⟨26, true, (16249/100000)⟩, ⟨17, true, (122719/1000000)⟩, ⟨359, true, (53113/200000)⟩, ⟨478, true, (36233/125000)⟩, ⟨134, true, (351857/500000)⟩, ⟨146, true, (186091/1000000)⟩, ⟨156, true, (29801/125000)⟩, ⟨269, false, (728841/1000000)⟩, ⟨126, false, (177443/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (53626698899/62500000000)⟩, ⟨345, false, (27059/62500)⟩, ⟨125, false, (796868916387/1000000000000)⟩, ⟨124, false, (108568070167/125000000000)⟩, ⟨234, false, (6350717049/10000000000)⟩, ⟨14, false, (9343/12500)⟩, ⟨45, false, (7809200341/12500000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (8873301101/62500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (35441/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (2932977589/7812500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (35441/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 36, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [33, 13, 19, 56, 18, 51, 17], ⟨267, true, (72841/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [33, 47, 52, 7, 16, 6, 57], ⟨67, true, (22129/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [34, 48, 53, 8, 3, 30], ⟨136, false, (277271/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [35, 49, 54, 9, 11, 23, 41], ⟨569, true, (151361/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [34, 16, 18, 53, 10, 47, 11], ⟨367, true, (1059/8000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [31, 40, 4, 19, 13, 41, 1], ⟨579, true, (33271/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [31, 22, 54, 5, 63, 15, 60], ⟨17, true, (30691/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [36, 46, 50, 53, 65, 18, 17], ⟨26, true, (162499/1000000)⟩⟩]
def state25 : List Endpoint := [⟨26, true, (162499/1000000)⟩, ⟨17, true, (30691/250000)⟩, ⟨579, true, (33271/250000)⟩, ⟨367, true, (1059/8000)⟩, ⟨569, true, (151361/1000000)⟩, ⟨136, false, (277271/500000)⟩, ⟨67, true, (22129/200000)⟩, ⟨267, true, (72841/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [37, 47, 51, 54, 9, 60, 58], ⟨126, true, (405717/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [38, 48, 52, 55, 50, 13, 3], ⟨679, true, (4921/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [38, 33, 17, 56, 13, 11], ⟨236, true, (6829/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [38, 23, 53, 13, 69, 21, 68], ⟨27, true, (3767/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 47, 7, 54, 13, 3], ⟨127, true, (63903/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 48, 8, 55, 35, 36], ⟨147, true, (5969/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 49, 9, 56, 58, 38], ⟨157, true, (135081/1000000)⟩⟩, ⟨.polynomial 23, [25, 49], ⟨24, true, (101501/500000)⟩⟩]
def state26 : List Endpoint := [⟨24, true, (101501/500000)⟩, ⟨157, true, (135081/1000000)⟩, ⟨147, true, (5969/40000)⟩, ⟨127, true, (63903/500000)⟩, ⟨27, true, (3767/31250)⟩, ⟨236, true, (6829/40000)⟩, ⟨679, true, (4921/40000)⟩, ⟨126, true, (405717/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 25, [4, 71, 65], ⟨25, true, (19159/62500)⟩⟩, ⟨.polynomial 35, [10, 15, 52], ⟨16, true, (326409/1000000)⟩⟩, ⟨.polynomial 26, [7, 69, 64], ⟨234, true, (14269/40000)⟩⟩, ⟨.polynomial 27, [68, 67, 13], ⟨259, true, (79771/250000)⟩⟩, ⟨.polynomial 28, [62, 15, 55], ⟨136, true, (2547/8000)⟩⟩, ⟨.polynomial 30, [2, 0, 22, 67, 49], ⟨236, true, (17099/100000)⟩⟩, ⟨.polynomial 33, [3, 15, 44, 10, 23, 78, 53], ⟨37, true, (93123/500000)⟩⟩, ⟨.polynomial 14, [70, 23, 63, 64, 45, 17, 50], ⟨479, true, (48201/250000)⟩⟩]
def state27 : List Endpoint := [⟨479, true, (48201/250000)⟩, ⟨37, true, (93123/500000)⟩, ⟨236, true, (17099/100000)⟩, ⟨136, true, (2547/8000)⟩, ⟨259, true, (79771/250000)⟩, ⟨234, true, (14269/40000)⟩, ⟨16, true, (326409/1000000)⟩, ⟨25, true, (19159/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 18, [2, 75, 70], ⟨234, true, (35699/100000)⟩⟩, ⟨.polynomial 20, [0], ⟨123, true, (35699/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [59, 12, 19, 82, 18, 77, 17], ⟨267, true, (29157/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 73, 78, 5, 15, 4, 83], ⟨67, true, (3459/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [60, 74, 79, 6, 2, 56], ⟨136, false, (554451/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [61, 75, 80, 7, 9, 49, 67], ⟨569, true, (75689/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [60, 15, 17, 79, 8, 73, 9], ⟨367, true, (132523/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [57, 66, 4, 18, 11, 67, 1], ⟨579, true, (26627/200000)⟩⟩]
def state28 : List Endpoint := [⟨579, true, (26627/200000)⟩, ⟨367, true, (132523/1000000)⟩, ⟨569, true, (75689/500000)⟩, ⟨136, false, (554451/1000000)⟩, ⟨67, true, (3459/31250)⟩, ⟨267, true, (29157/200000)⟩, ⟨123, true, (35699/100000)⟩, ⟨234, true, (35699/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨579, true, (26627/200000)⟩, ⟨367, true, (132523/1000000)⟩, ⟨136, false, (554451/1000000)⟩, ⟨67, true, (3459/31250)⟩, ⟨267, true, (29157/200000)⟩, ⟨123, true, (35699/100000)⟩, ⟨234, true, (35699/100000)⟩, ⟨479, true, (48201/250000)⟩, ⟨136, true, (2547/8000)⟩, ⟨16, true, (326409/1000000)⟩, ⟨25, true, (19159/62500)⟩, ⟨24, true, (101501/500000)⟩, ⟨27, true, (3767/31250)⟩, ⟨679, true, (4921/40000)⟩, ⟨179, true, (28813/250000)⟩, ⟨359, true, (53113/200000)⟩, ⟨478, true, (36233/125000)⟩, ⟨134, true, (351857/500000)⟩, ⟨146, true, (186091/1000000)⟩, ⟨156, true, (29801/125000)⟩, ⟨269, false, (728841/1000000)⟩, ⟨126, false, (177443/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (53626698899/62500000000)⟩, ⟨345, false, (27059/62500)⟩, ⟨125, false, (796868916387/1000000000000)⟩, ⟨124, false, (108568070167/125000000000)⟩, ⟨234, false, (6350717049/10000000000)⟩, ⟨14, false, (9343/12500)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (8873301101/62500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (35441/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (2932977589/7812500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (35441/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 3, 4, 5, 6, 7, 8, 11, 14, 15, 16, 20, 22, 32, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [20, 13, 42, 4, 50, 9, 48], ⟨17, true, (61391/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [25, 34, 38, 41, 52, 12, 11], ⟨26, true, (13/80)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [26, 35, 39, 42, 7, 48, 46], ⟨126, true, (406073/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [27, 36, 40, 43, 38, 10, 3], ⟨679, true, (6153/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [27, 22, 12, 44, 10, 9], ⟨236, true, (42789/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 34, 6, 41, 10, 2], ⟨127, true, (127991/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 35, 7, 42, 23, 24], ⟨147, true, (597/4000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 36, 8, 43, 45, 26], ⟨157, true, (135103/1000000)⟩⟩]
def state29 : List Endpoint := [⟨157, true, (135103/1000000)⟩, ⟨147, true, (597/4000)⟩, ⟨127, true, (127991/1000000)⟩, ⟨236, true, (42789/250000)⟩, ⟨679, true, (6153/50000)⟩, ⟨126, true, (406073/1000000)⟩, ⟨26, true, (13/80)⟩, ⟨17, true, (61391/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 35, [7, 11, 37], ⟨16, true, (32647/100000)⟩⟩, ⟨.polynomial 26, [4, 54, 49], ⟨234, true, (89289/250000)⟩⟩, ⟨.polynomial 27, [53, 52, 10], ⟨259, true, (63827/200000)⟩⟩, ⟨.polynomial 28, [47, 12, 40], ⟨136, true, (318523/1000000)⟩⟩, ⟨.polynomial 30, [2, 0, 17, 52, 35], ⟨236, true, (171279/1000000)⟩⟩, ⟨.polynomial 33, [3, 12, 30, 25, 18, 62, 39], ⟨37, true, (186381/1000000)⟩⟩, ⟨.polynomial 14, [55, 28, 48, 49, 31, 14, 36], ⟨479, true, (96427/500000)⟩⟩, ⟨.polynomial 18, [2, 60, 55], ⟨234, true, (357279/1000000)⟩⟩]
def state30 : List Endpoint := [⟨234, true, (357279/1000000)⟩, ⟨479, true, (96427/500000)⟩, ⟨37, true, (186381/1000000)⟩, ⟨236, true, (171279/1000000)⟩, ⟨136, true, (318523/1000000)⟩, ⟨259, true, (63827/200000)⟩, ⟨234, true, (89289/250000)⟩, ⟨16, true, (32647/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 20, [0], ⟨123, true, (357279/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [45, 10, 16, 66, 15, 62, 14], ⟨267, true, (145831/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 58, 63, 5, 30, 4, 67], ⟨67, true, (27677/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [46, 59, 64, 6, 2, 42], ⟨136, false, (69301/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [47, 60, 65, 7, 9, 35, 52], ⟨569, true, (30277/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [46, 13, 15, 64, 8, 58, 9], ⟨367, true, (132591/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [43, 51, 4, 16, 11, 52, 1], ⟨579, true, (66579/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [43, 19, 65, 5, 73, 14, 71], ⟨17, true, (12279/100000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (12279/100000)⟩, ⟨579, true, (66579/500000)⟩, ⟨367, true, (132591/1000000)⟩, ⟨569, true, (30277/200000)⟩, ⟨136, false, (69301/125000)⟩, ⟨67, true, (27677/250000)⟩, ⟨267, true, (145831/1000000)⟩, ⟨123, true, (357279/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [48, 57, 61, 64, 7, 70, 68], ⟨126, true, (406237/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [49, 58, 62, 65, 60, 10, 2], ⟨679, true, (4923/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [49, 44, 14, 66, 10, 9], ⟨236, true, (42839/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 56, 5, 63, 10, 2], ⟨127, true, (128077/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 57, 6, 64, 45, 46], ⟨147, true, (149261/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 58, 7, 65, 67, 48], ⟨157, true, (135113/1000000)⟩⟩, ⟨.polynomial 35, [6, 11, 59], ⟨16, true, (163249/500000)⟩⟩, ⟨.polynomial 26, [4, 76, 71], ⟨234, true, (89339/250000)⟩⟩]
def state32 : List Endpoint := [⟨234, true, (89339/250000)⟩, ⟨16, true, (163249/500000)⟩, ⟨157, true, (135113/1000000)⟩, ⟨147, true, (149261/1000000)⟩, ⟨127, true, (128077/1000000)⟩, ⟨236, true, (42839/250000)⟩, ⟨679, true, (4923/40000)⟩, ⟨126, true, (406237/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨234, true, (89339/250000)⟩, ⟨16, true, (163249/500000)⟩, ⟨157, true, (135113/1000000)⟩, ⟨147, true, (149261/1000000)⟩, ⟨127, true, (128077/1000000)⟩, ⟨679, true, (4923/40000)⟩, ⟨126, true, (406237/1000000)⟩, ⟨17, true, (12279/100000)⟩, ⟨579, true, (66579/500000)⟩, ⟨367, true, (132591/1000000)⟩, ⟨123, true, (357279/1000000)⟩, ⟨26, true, (13/80)⟩, ⟨27, true, (3767/31250)⟩, ⟨359, true, (53113/200000)⟩, ⟨478, true, (36233/125000)⟩, ⟨134, true, (351857/500000)⟩, ⟨146, true, (186091/1000000)⟩, ⟨156, true, (29801/125000)⟩, ⟨269, false, (728841/1000000)⟩, ⟨126, false, (177443/250000)⟩, ⟨134, false, (53626698899/62500000000)⟩, ⟨345, false, (27059/62500)⟩, ⟨125, false, (796868916387/1000000000000)⟩, ⟨124, false, (108568070167/125000000000)⟩, ⟨234, false, (6350717049/10000000000)⟩, ⟨14, false, (9343/12500)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (35441/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (2932977589/7812500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (35441/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 15, 30, 44, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 27, [38, 37, 8], ⟨259, true, (159579/500000)⟩⟩, ⟨.polynomial 28, [32, 10, 27], ⟨136, true, (318591/1000000)⟩⟩, ⟨.polynomial 30, [2, 0, 12, 37, 22], ⟨236, true, (171413/1000000)⟩⟩, ⟨.polynomial 33, [3, 10, 18, 15, 13, 47, 26], ⟨37, true, (46611/250000)⟩⟩, ⟨.polynomial 18, [1, 44, 39], ⟨234, true, (357413/1000000)⟩⟩, ⟨.polynomial 20, [0], ⟨123, true, (357413/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [31, 9, 13, 50, 17, 46, 12], ⟨267, true, (145853/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [31, 42, 47, 4, 19, 3, 51], ⟨67, true, (110717/1000000)⟩⟩]
def state33 : List Endpoint := [⟨67, true, (110717/1000000)⟩, ⟨267, true, (145853/1000000)⟩, ⟨123, true, (357413/1000000)⟩, ⟨234, true, (357413/1000000)⟩, ⟨37, true, (46611/250000)⟩, ⟨236, true, (171413/1000000)⟩, ⟨136, true, (318591/1000000)⟩, ⟨259, true, (159579/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [32, 43, 48, 5, 2, 28], ⟨136, false, (554389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [33, 44, 49, 6, 8, 22, 38], ⟨569, true, (151389/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [32, 12, 14, 48, 7, 42, 8], ⟨367, true, (132623/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [30, 37, 4, 15, 10, 38, 1], ⟨579, true, (133169/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [30, 17, 49, 5, 57, 13, 55], ⟨17, true, (61397/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [34, 43, 45, 48, 7, 54, 52], ⟨126, true, (203157/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [34, 30, 12, 49, 9, 8], ⟨236, true, (171449/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [6, 41, 4, 46, 9, 1], ⟨127, true, (32029/250000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (32029/250000)⟩, ⟨236, true, (171449/1000000)⟩, ⟨126, true, (203157/500000)⟩, ⟨17, true, (61397/500000)⟩, ⟨579, true, (133169/1000000)⟩, ⟨367, true, (132623/1000000)⟩, ⟨569, true, (151389/1000000)⟩, ⟨136, false, (554389/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨127, true, (32029/250000)⟩, ⟨236, true, (171449/1000000)⟩, ⟨17, true, (61397/500000)⟩, ⟨579, true, (133169/1000000)⟩, ⟨367, true, (132623/1000000)⟩, ⟨136, false, (554389/1000000)⟩, ⟨67, true, (110717/1000000)⟩, ⟨123, true, (357413/1000000)⟩, ⟨478, true, (36233/125000)⟩, ⟨134, true, (351857/500000)⟩, ⟨146, true, (186091/1000000)⟩, ⟨156, true, (29801/125000)⟩, ⟨134, false, (53626698899/62500000000)⟩, ⟨125, false, (796868916387/1000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (35441/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 3, 4, 5, 7, 8, 10, 30, 31, 32, 33, 36, 38, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 56, 58, 59, 60, 61, 62] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [5, 14, 4, 17, 19, 11], ⟨157, true, (67559/500000)⟩⟩, ⟨.polynomial 35, [3, 7, 15], ⟨16, true, (326511/1000000)⟩⟩, ⟨.polynomial 26, [3, 27, 23], ⟨234, true, (357449/1000000)⟩⟩, ⟨.polynomial 27, [27, 26, 6], ⟨259, true, (319169/1000000)⟩⟩, ⟨.polynomial 28, [21, 8, 18], ⟨136, true, (318623/1000000)⟩⟩, ⟨.polynomial 30, [2, 0, 12, 26, 17], ⟨236, true, (6859/40000)⟩⟩, ⟨.polynomial 18, [0, 31, 27], ⟨234, true, (14299/40000)⟩⟩, ⟨.polynomial 20, [0], ⟨123, true, (14299/40000)⟩⟩]
def state35 : List Endpoint := [⟨123, true, (14299/40000)⟩, ⟨234, true, (14299/40000)⟩, ⟨236, true, (6859/40000)⟩, ⟨136, true, (318623/1000000)⟩, ⟨259, true, (319169/1000000)⟩, ⟨234, true, (357449/1000000)⟩, ⟨16, true, (326511/1000000)⟩, ⟨157, true, (67559/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [21, 7, 8, 32, 1, 30, 17], ⟨347, true, (341873/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [21, 19, 4, 30, 2, 1], ⟨236, true, (42873/250000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (42873/250000)⟩, ⟨347, true, (341873/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-319169/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor7 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-351857/500000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-42873/250000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-326511/1000000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-36233/125000),[])]
def factor13 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-341873/1000000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor28 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-14299/40000),[])]
def factor29 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (319169/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((319169/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (351857/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((351857/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (42873/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((42873/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (326511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((326511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (36233/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((36233/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (341873/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((341873/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨234, true, (14299/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((14299/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((3131/25000),(244749/500000)), ((125467/1000000),(433367/1000000)), ((585529/1000000),(433851/500000)), ((585529/1000000),(821641/1000000)), ((585529/1000000),(821641/1000000)), ((585529/1000000),(866467/1000000)), ((134857/200000),(854399/1000000)), ((115471/500000),(116809/200000)), ((218189/1000000),(8849/15625)), ((318233/1000000),(4317/6250)), ((756731/1000000),1), ((3131/25000),(457623/1000000)), ((125467/1000000),(509027/1000000)), ((75827/100000),1)]

def box0 : Box := [((124143/1000000),(499779/1000000)), ((62219/500000),(451853/1000000)), ((35441/62500),(217869/250000)), ((35441/62500),(42387/50000)), ((35441/62500),(104817/125000)), ((35441/62500),(871501/1000000)), ((40801/62500),(873627/1000000)), ((217123/1000000),(157353/250000)), ((217/1000),(29319/50000)), ((156329/500000),(709383/1000000)), ((2313/3125),1), ((24829/200000),(98357/200000)), ((62219/500000),(528571/1000000)), ((146781/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(124143/1000000)⟩, ⟨1,1,true,(62219/500000)⟩, ⟨2,12,true,(62219/500000)⟩, ⟨3,11,true,(24829/200000)⟩, ⟨4,12,false,(528571/1000000)⟩, ⟨5,2,false,(217869/250000)⟩, ⟨5,10,true,(2313/3125)⟩, ⟨6,4,false,(104817/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124143/1000000),(247551/500000)), ((62219/500000),(451853/1000000)), ((35441/62500),(217869/250000)), ((575609/1000000),(42387/50000)), ((35441/62500),(104817/125000)), ((35441/62500),(434883/500000)), ((40801/62500),(217869/250000)), ((114781/500000),(157353/250000)), ((217/1000),(575749/1000000)), ((156329/500000),(709383/1000000)), ((2313/3125),1), ((24829/200000),(59693/125000)), ((62219/500000),(528571/1000000)), ((185553/250000),1)]
def cutGroup1 : List Cut := [⟨7,3,true,(575609/1000000)⟩, ⟨8,5,false,(434883/500000)⟩, ⟨8,13,true,(185553/250000)⟩, ⟨9,7,true,(114781/500000)⟩, ⟨10,6,false,(217869/250000)⟩, ⟨11,0,false,(247551/500000)⟩, ⟨12,11,false,(59693/125000)⟩, ⟨13,8,false,(575749/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124491/1000000),(247551/500000)), ((62219/500000),(451853/1000000)), ((35441/62500),(217869/250000)), ((575609/1000000),(42387/50000)), ((35441/62500),(104817/125000)), ((575609/1000000),(434883/500000)), ((82507/125000),(217869/250000)), ((114781/500000),(617083/1000000)), ((108719/500000),(575749/1000000)), ((315111/1000000),(351601/500000)), ((2313/3125),1), ((124491/1000000),(59693/125000)), ((62219/500000),(528571/1000000)), ((185553/250000),1)]
def cutGroup2 : List Cut := [⟨14,9,false,(351601/500000)⟩, ⟨15,9,true,(315111/1000000)⟩, ⟨16,7,false,(617083/1000000)⟩, ⟨17,8,true,(108719/500000)⟩, ⟨18,6,true,(82507/125000)⟩, ⟨19,5,true,(575609/1000000)⟩, ⟨20,0,true,(124491/1000000)⟩, ⟨21,11,true,(124491/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((1557/12500),(247551/500000)), ((62393/500000),(445453/1000000)), ((575609/1000000),(435707/500000)), ((575609/1000000),(104817/125000)), ((575609/1000000),(104817/125000)), ((575609/1000000),(434883/500000)), ((82507/125000),(217869/250000)), ((114781/500000),(617083/1000000)), ((108719/500000),(575749/1000000)), ((315111/1000000),(351601/500000)), ((2313/3125),1), ((124491/1000000),(59693/125000)), ((62393/500000),(528571/1000000)), ((185553/250000),1)]
def cutGroup3 : List Cut := [⟨22,2,false,(435707/500000)⟩, ⟨23,12,true,(62393/500000)⟩, ⟨24,1,true,(62393/500000)⟩, ⟨25,3,false,(104817/125000)⟩, ⟨25,4,true,(575609/1000000)⟩, ⟨26,1,false,(445453/1000000)⟩, ⟨27,2,true,(575609/1000000)⟩, ⟨0,0,true,(1557/12500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((1557/12500),(247551/500000)), ((124797/1000000),(222553/500000)), ((575609/1000000),(54359/62500)), ((575609/1000000),(104817/125000)), ((575609/1000000),(207049/250000)), ((575609/1000000),(434883/500000)), ((82507/125000),(217869/250000)), ((114781/500000),(617083/1000000)), ((108719/500000),(575749/1000000)), ((315111/1000000),(351601/500000)), ((374779/500000),1), ((124561/1000000),(59693/125000)), ((124797/1000000),(519367/1000000)), ((185553/250000),1)]
def cutGroup4 : List Cut := [⟨1,1,true,(124797/1000000)⟩, ⟨2,12,true,(124797/1000000)⟩, ⟨3,11,true,(124561/1000000)⟩, ⟨28,1,false,(222553/500000)⟩, ⟨4,12,false,(519367/1000000)⟩, ⟨5,2,false,(54359/62500)⟩, ⟨5,10,true,(374779/500000)⟩, ⟨6,4,false,(207049/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((1557/12500),(3939/8000)), ((124797/1000000),(222553/500000)), ((575609/1000000),(54359/62500)), ((116257/200000),(104817/125000)), ((575609/1000000),(207049/250000)), ((575609/1000000),(173557/200000)), ((82507/125000),(433073/500000)), ((115103/500000),(617083/1000000)), ((108719/500000),(575749/1000000)), ((315111/1000000),(351601/500000)), ((374779/500000),1), ((124561/1000000),(468133/1000000)), ((124797/1000000),(519367/1000000)), ((15037/20000),1)]
def cutGroup5 : List Cut := [⟨7,3,true,(116257/200000)⟩, ⟨8,5,false,(173557/200000)⟩, ⟨8,13,true,(15037/20000)⟩, ⟨9,7,true,(115103/500000)⟩, ⟨10,6,false,(54359/62500)⟩, ⟨11,0,false,(3939/8000)⟩, ⟨29,6,false,(433073/500000)⟩, ⟨12,11,false,(468133/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124841/1000000),(3939/8000)), ((124797/1000000),(222553/500000)), ((575609/1000000),(54359/62500)), ((116257/200000),(104817/125000)), ((575609/1000000),(207049/250000)), ((116257/200000),(173557/200000)), ((668609/1000000),(433073/500000)), ((115103/500000),(604029/1000000)), ((217797/1000000),(142819/250000)), ((316869/1000000),(697477/1000000)), ((374779/500000),1), ((124561/1000000),(468133/1000000)), ((124797/1000000),(519367/1000000)), ((15037/20000),1)]
def cutGroup6 : List Cut := [⟨13,8,false,(142819/250000)⟩, ⟨14,9,false,(697477/1000000)⟩, ⟨15,9,true,(316869/1000000)⟩, ⟨16,7,false,(604029/1000000)⟩, ⟨17,8,true,(217797/1000000)⟩, ⟨18,6,true,(668609/1000000)⟩, ⟨19,5,true,(116257/200000)⟩, ⟨20,0,true,(124841/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124841/1000000),(3939/8000)), ((125177/1000000),(54777/125000)), ((116257/200000),(869693/1000000)), ((116257/200000),(207049/250000)), ((116257/200000),(207049/250000)), ((116257/200000),(173557/200000)), ((668609/1000000),(433073/500000)), ((115103/500000),(604029/1000000)), ((217797/1000000),(142819/250000)), ((316869/1000000),(697477/1000000)), ((374779/500000),1), ((124841/1000000),(468133/1000000)), ((125177/1000000),(519367/1000000)), ((15037/20000),1)]
def cutGroup7 : List Cut := [⟨21,11,true,(124841/1000000)⟩, ⟨22,2,false,(869693/1000000)⟩, ⟨23,12,true,(125177/1000000)⟩, ⟨24,1,true,(125177/1000000)⟩, ⟨25,3,false,(207049/250000)⟩, ⟨25,4,true,(116257/200000)⟩, ⟨26,1,false,(54777/125000)⟩, ⟨27,2,true,(116257/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124913/1000000),(3939/8000)), ((125189/1000000),(438063/1000000)), ((116257/200000),(867763/1000000)), ((116257/200000),(207049/250000)), ((116257/200000),(207049/250000)), ((116257/200000),(173557/200000)), ((668609/1000000),(433073/500000)), ((115103/500000),(604029/1000000)), ((217797/1000000),(142819/250000)), ((316869/1000000),(697477/1000000)), ((756731/1000000),1), ((24983/200000),(468133/1000000)), ((125189/1000000),(509027/1000000)), ((15037/20000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(124913/1000000)⟩, ⟨1,1,true,(125189/1000000)⟩, ⟨2,12,true,(125189/1000000)⟩, ⟨3,11,true,(24983/200000)⟩, ⟨28,1,false,(438063/1000000)⟩, ⟨4,12,false,(509027/1000000)⟩, ⟨5,2,false,(867763/1000000)⟩, ⟨5,10,true,(756731/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((124913/1000000),(244749/500000)), ((125189/1000000),(438063/1000000)), ((116257/200000),(867763/1000000)), ((585529/1000000),(207049/250000)), ((116257/200000),(821641/1000000)), ((116257/200000),(866467/1000000)), ((668609/1000000),(854399/1000000)), ((115471/500000),(604029/1000000)), ((217797/1000000),(142819/250000)), ((316869/1000000),(697477/1000000)), ((756731/1000000),1), ((24983/200000),(457623/1000000)), ((125189/1000000),(509027/1000000)), ((75827/100000),1)]
def cutGroup9 : List Cut := [⟨6,4,false,(821641/1000000)⟩, ⟨7,3,true,(585529/1000000)⟩, ⟨8,5,false,(866467/1000000)⟩, ⟨8,13,true,(75827/100000)⟩, ⟨9,7,true,(115471/500000)⟩, ⟨11,0,false,(244749/500000)⟩, ⟨29,6,false,(854399/1000000)⟩, ⟨12,11,false,(457623/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((3131/25000),(244749/500000)), ((125189/1000000),(438063/1000000)), ((116257/200000),(867763/1000000)), ((585529/1000000),(207049/250000)), ((116257/200000),(821641/1000000)), ((585529/1000000),(866467/1000000)), ((134857/200000),(854399/1000000)), ((115471/500000),(116809/200000)), ((218189/1000000),(8849/15625)), ((318233/1000000),(4317/6250)), ((756731/1000000),1), ((24983/200000),(457623/1000000)), ((125189/1000000),(509027/1000000)), ((75827/100000),1)]
def cutGroup10 : List Cut := [⟨13,8,false,(8849/15625)⟩, ⟨14,9,false,(4317/6250)⟩, ⟨15,9,true,(318233/1000000)⟩, ⟨16,7,false,(116809/200000)⟩, ⟨17,8,true,(218189/1000000)⟩, ⟨18,6,true,(134857/200000)⟩, ⟨19,5,true,(585529/1000000)⟩, ⟨20,0,true,(3131/25000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨21,11,true,(3131/25000)⟩, ⟨22,2,false,(433851/500000)⟩, ⟨23,12,true,(125467/1000000)⟩, ⟨24,1,true,(125467/1000000)⟩, ⟨25,3,false,(821641/1000000)⟩, ⟨25,4,true,(585529/1000000)⟩, ⟨26,1,false,(433367/1000000)⟩, ⟨27,2,true,(585529/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  exact coordinate_bounds p hbox hs hstate36


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmpmppm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmpmppmm
